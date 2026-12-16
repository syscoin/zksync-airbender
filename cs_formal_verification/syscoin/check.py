#!/usr/bin/env python3
"""Check the supplemental proofs against the built Airbender Lean workspace."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
PROOFS = ROOT / "proofs"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(args, *, cwd=ROOT, env=None):
    result = subprocess.run(args, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    if result.returncode:
        sys.exit(f"{' '.join(map(str, args))} returned {result.returncode}\n{result.stdout[-2400:]}")
    return result.stdout


# SYSCOIN: The decoder covers only the text prefix. Pin both it and
# the loaded ROM so unrelated byte changes cannot reuse a site inventory.
GUEST = {
    "app.bin": "42b99d0cfe51688ad200d0d9d804810b959f8af153892e7a9dda2b437a26ab7c",
    "app.text": "eeef798d4bccd6aa639fed7f3fd52911ee4be79bda1411e75cf5153ef177e82f",
}


def read_guest(directory):
    blobs = {}
    for name, expected in GUEST.items():
        raw = (directory / name).read_bytes()
        if hashlib.sha256(raw).hexdigest() != expected:
            sys.exit(f"Wrong fe795895 guest input: {name}")
        blobs[name] = raw
    return blobs


def check_guest(blobs, temp, workspace, env):
    for name, data in blobs.items():
        (temp / name).write_bytes(data)
    print(run(["lean", "-j1", "-DwarningAsError=true", "--run", ROOT / "inspect_guest.lean",
               temp / "app.bin", temp / "app.text"], cwd=workspace, env=env), end="", flush=True)


def check_sha4_sample(workspace, env):
    # SYSCOIN: Rust re-encodes the abc trace in the proof test. Pair those
    # bytes with the pinned local witness sample for the same 16 rows.
    tests = ROOT.parents[1] / "circuit_defs/sha256_group4/tests"
    rows = tests / "abc.rows"
    for driver, args in [("inspect_sha4_rows.lean", [rows]),
                         ("inspect_sha4_fields.lean", [rows, tests / "abc.fields.le32"])]:
        print(run(["lean", "-j1", "-DwarningAsError=true", "--run", ROOT / driver, *args],
                  cwd=workspace, env=env), end="", flush=True)


def modules():
    paths = {f.stem: f for f in sorted(PROOFS.glob('*.lean'))}
    remaining = set(paths)
    while remaining:
        ready = [n for n in sorted(remaining)
                 if not remaining.intersection(re.findall(r"^import (\w+)$", paths[n].read_text(), re.M))]
        if not ready:
            sys.exit("Cyclic imports in supplemental modules")
        for name in ready:
            yield name, paths[name]
            remaining.remove(name)


def check_report(source, report):
    expected = re.findall(r"^#print axioms (.+)$", source.read_text(), re.M)
    roots = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", report)
    if not expected and source.stem not in {"BudgetInputs", "Routing"}:
        sys.exit(f"{source.name}: missing audit roots")
    if len(roots) != len(expected):
        sys.exit(f"{source.name}: {len(roots)}/{len(expected)} roots\n{report[:500]}")
    for (name, axioms), root in zip(roots, expected):
        if root != name and not name.endswith("." + root.strip()):
            sys.exit(f"{source.name}: expected {root}, found {name}")
        extras = {a.strip() for a in axioms.split(",") if a.strip()} - ALLOWED
        if extras:
            sys.exit(f"{name}: unexpected axioms {extras}")
    return len(roots)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("lean", type=Path, help="the built cs_formal_verification/lean directory")
    p.add_argument("--kernel", action="store_true", help="also run leanchecker on each module")
    p.add_argument("--guest", type=Path, help="check the fe795895 app.bin and app.text directory")
    args = p.parse_args()
    blobs = read_guest(args.guest) if args.guest is not None else None
    workspace = args.lean.resolve(strict=True)
    inventory = json.loads((ROOT / "roots.json").read_text())
    files = list(modules())
    roots = {m: re.findall(r"^#print axioms (.+)$", src.read_text(), re.M) for m, src in files}
    if not roots or roots != inventory:
        sys.exit("Module or theorem inventory differs from roots.json")
    routes = run([sys.executable, "-IB", "profile.py"])
    if routes != (PROOFS / "Routing.lean").read_text():
        sys.exit("Generated routing differs from the counted native profile")
    print(run([sys.executable, "-IB", "main_slots.py"]), end="", flush=True)
    data = run([sys.executable, "-IB", "input_table.py"])
    if data != (PROOFS / "BudgetInputs.lean").read_text():
        sys.exit("Mismatch between the charge inputs and Lean constants")
    layouts = run([sys.executable, "-IB", "lookup_inputs.py"])
    if layouts != (PROOFS / "LookupInputs.lean").read_text():
        sys.exit("The lookup degree table differs from its inputs")
    print(run([sys.executable, "-IB", "whir_terms.py"]), end="", flush=True)
    if run([sys.executable, "-IB", "sensitivity.py"]) != (ROOT / "LOOKUP_BUDGET.md").read_text():
        sys.exit("The published error table differs from the computed ledger")
    version = run(["lean", "--version"], cwd=workspace).strip()
    print(version, flush=True)
    if "version 4.35.0," not in version:
        sys.exit("Use the pinned Lean version")
    deps = run(["lake", "env", "printenv", "LEAN_PATH"], cwd=workspace).strip().splitlines()[-1]
    with TemporaryDirectory(prefix="syscoin-lean-") as temp:
        env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=temp + os.pathsep + deps)
        total = 0
        checked = []
        for name, src in files:
            output = Path(temp) / (name + ".olean")
            text = run(["lean", "-j1", "-DwarningAsError=true", f"--root={PROOFS}", "-o", output, src],
                       cwd=workspace, env=env)
            n = check_report(src, text)
            print(text, end="")
            total += n
            if args.kernel:
                run(["leanchecker", name], cwd=workspace, env=env)
            checked.append(name)
            print(f"PASS {name} {n} roots"+(" and kernel replay" if args.kernel else ""), flush=True)
        print(f"PASS {len(checked)} modules, {total} explicit audit roots", flush=True)
        check_sha4_sample(workspace, env)
        if blobs is not None:
            check_guest(blobs, Path(temp), workspace, env)
        else:
            print("SKIP compiled guest inventory (supply --guest DIRECTORY)")


if __name__ == "__main__":
    main()
