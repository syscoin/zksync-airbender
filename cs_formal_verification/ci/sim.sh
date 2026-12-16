#!/usr/bin/env bash
# Reproduce the Lean CI job locally in Docker (ubuntu:24.04, native arch), with CPU/memory limits.
#
#   ci/sim.sh image                                  build the image fvci:local (Dockerfile next to this script)
#   ci/sim.sh run <store> <cpus> <mem> <threads> <rev> <from> <to> [log]
#       run the job on commit <rev> of this repo, with --cpus <cpus> --memory <mem> (no swap) and
#       LEAN_NUM_THREADS=<threads>. <store> is the named volume holding the simulated actions/cache entries
#       (a fresh name = cold caches; an absolute host path keeps the store and the work tree on the host disk).
#       The build cache is restored from entry <from> and saved as <to> ("-" = none).
#   ci/sim.sh clean <store>...                       remove the given store volumes
#
# Example (cold, then warm no-op on the same commit):
#   ci/sim.sh run fvci-small 4 16g 4 HEAD - head  cold.log
#   ci/sim.sh run fvci-small 4 16g 4 HEAD head - warm.log
# FVCI_STOP=sail stops after the Sail model step (to seed or time the sail cache alone). VERIFY_AUDITS (fresh|replay)
# is passed to verify.sh; FVCI_KERNEL=1 adds the kernel replay (the kernel_replay job's check) after verify.sh;
# FVCI_JOB=kernel_replay runs the kernel_replay job instead (build, then the kernel replay; backup-check.sh).
# KERNEL_CHECKER (lake|leanchecker; paranoid is a legacy alias for lake) is passed to kernel-check; FVCI_DOCKER_OPTS adds `docker run`
# options (`lake check`'s bwrap sandbox needs user and mount namespaces, which Docker's default profiles deny).
# Each run is a build: on the shared machine run it under the build lock (rvlock/lb.sh ci/sim.sh run ...).
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO="$(git -C "$HERE" rev-parse --show-toplevel)"
IMAGE=${FVCI_IMAGE:-fvci:local}

src_tar() { # rev out.tar: what actions/checkout gives the job (only the paths the Lean build reads)
  local jsons  # the circuit JSONs the Lean sources and the lakefile name (the tests also read a cached layout)
  jsons=$(git -C "$REPO" grep -ohE '(cs/compiled_circuits/[A-Za-z0-9_.-]+|circuit_defs/([A-Za-z0-9_-]+/)+generated/layout)\.json' "$1" -- cs_formal_verification/lean |
    sort -u)
  python3 - "$REPO" "$1" "$2" "$jsons" <<'PY'
import json, posixpath, re, subprocess, sys
repo, rev = sys.argv[1], sys.argv[2]
git = lambda *a: subprocess.run(["git", "-C", repo, *a], capture_output=True, text=True).stdout
out = set(sys.argv[4].splitlines())
# SYSCOIN: The supplemental checks read verifier sources and layouts even
# when the upstream Lean sources and their guides do not reference them.
prefix = 'cs_formal_verification/syscoin/'
if git("cat-file", "-t", f"{rev}:{prefix}check.py").strip():
    out.update(json.loads(git("show", f"{rev}:{prefix}source_hashes.json")))
    layouts = json.loads(git("show", f"{rev}:{prefix}layouts.json"))
    for family, (path, _) in layouts["sources"].items():
        if family not in {"sha256_group4", "unified_reduced_machine"}:
            out.add(path)
for f in git("ls-tree", "-r", "--name-only", rev, "cs_formal_verification").split():
    if f.endswith(".md"):
        for t in re.findall(r"\]\(([^)\s#]+)", git("show", f"{rev}:{f}")):
            p = posixpath.normpath(posixpath.join(posixpath.dirname(f), t))
            if "://" not in t and not p.startswith(("cs_formal_verification", "..")) and git("cat-file", "-t", f"{rev}:{p}").strip():
                out.add(p)
subprocess.run(["git", "-C", repo, "--literal-pathspecs", "archive", "--format=tar", "-o", sys.argv[3],
                rev, "--", "cs_formal_verification", *sorted(out)], check=True)
PY
}

case "${1:-}" in
  image)
    docker build -t "$IMAGE" "$HERE" ;;
  run)
    store=$2 cpus=$3 mem=$4 threads=$5 from=$7 to=$8 log=${9:-/dev/stdout}
    # SYSCOIN: Resolve a moving branch once for the inputs, archive and result.
    rev=$(git -C "$REPO" rev-parse --verify --end-of-options "$6^{commit}")
    tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
    src_tar "$rev" "$tmp/src.tar"
    if [[ "$store" == /* ]]; then
      # a host directory instead of a named volume: the store and the work tree live on the host disk (for a Docker VM
      # whose disk is too small; file I/O through the VM share is slower, so the times are not comparable)
      mkdir -p "$store/store"; [[ -d "$store/w" ]] && rm -rf "${store:?}/w"; mkdir -p "$store/w"
      mounts=(-v "$store/store:/store" -v "$store/w:/w")
    else
      docker volume create "$store" >/dev/null
      mounts=(-v "$store:/store")
    fi
    t0=$(date +%s)
    set +e
    docker run --name "fvci-run-$$" --cpus "$cpus" --memory "$mem" --memory-swap "$mem" \
      -e LEAN_NUM_THREADS="$threads" -e MODULE_BUDGET_JOBS="${MODULE_BUDGET_JOBS:-4}" -e FVCI_STOP="${FVCI_STOP:-}" \
      -e VERIFY_AUDITS="${VERIFY_AUDITS:-fresh}" -e FVCI_KERNEL="${FVCI_KERNEL:-0}" -e FVCI_JOB="${FVCI_JOB:-verify}" \
      -e KERNEL_CHECKER="${KERNEL_CHECKER:-leanchecker}" ${FVCI_DOCKER_OPTS:-} \
      -e KERNEL_CHECK_THREADS="${KERNEL_CHECK_THREADS:-2}" \
      "${mounts[@]}" -v "$tmp:/in:ro" -v "$HERE:/opt/fvci:ro" \
      "$IMAGE" bash /opt/fvci/sim-job.sh "$from" "$to" > "$log" 2>&1
    rc=$?
    oom=$(docker inspect -f '{{.State.OOMKilled}}' "fvci-run-$$" 2>/dev/null || echo "?")
    docker rm "fvci-run-$$" >/dev/null 2>&1
    set -e
    echo "SIM rev=$(git -C "$REPO" rev-parse --short "$rev") cpus=$cpus mem=$mem threads=$threads from=$from to=$to" \
      "rc=$rc oom_killed=$oom wall=$(( $(date +%s) - t0 ))s" | tee -a "$log"
    exit "$rc" ;;
  clean)
    shift; docker volume rm "$@" ;;
  *)
    sed -n 2,20p "$0"; exit 2 ;;
esac
