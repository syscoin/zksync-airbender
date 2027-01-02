#!/usr/bin/env python3
"""Check the supplemental proofs against the built Airbender Lean workspace."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import runpy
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


def check_guest(blobs, temp, workspace, env, tapes):
    for name, data in blobs.items():
        (temp / name).write_bytes(data)
    print(run(["lean", "-j1", "-DwarningAsError=true", "--run", ROOT / "inspect_guest.lean",
               temp / "app.bin", temp / "app.text"], cwd=workspace, env=env), end="", flush=True)
    print(run(["lean", "-j1", "-DwarningAsError=true", "--run", ROOT / "inspect_guest_output.lean",
               temp / "app.bin", temp], cwd=workspace, env=env), end="", flush=True)
    print(run(["lean", "-j1", "-s393216", "-DwarningAsError=true", "--run", ROOT / "inspect_guest_boot.lean",
               temp / "app.bin", *tapes], cwd=workspace, env=env), end="", flush=True)
    # SYSCOIN: SHA256 of complete lines, including LF, from the two pinned source files.
    # syscoin/zksync-os fe795895f441db4df8fa77307a090a09e8cb2951
    # basic_bootloader/src/bootloader/block_flow/zk/post_tx_op/public_input.rs:86-98
    # syscoin/era-contracts 03ddca0860f8f40ffb3d527ec829ecce1b23354f
    # l1-contracts/contracts/state-transition/chain-deps/facets/Committer.sol:498-508
    for name, expected in [
        ("guest.rust", "3d1a943cf17a9794c67887d9e6ea351bf4078032870c3d1c94e69c2ee27252c4"),
        ("guest.era", "606e8cb49b22b84246adf899a1a6aa97004028839914fa240b4ace18b29a889a"),
    ]:
        if hashlib.sha256((temp / name).read_bytes()).hexdigest() != expected:
            sys.exit(f"Output grammar differs from the pinned source: {name}")
    print("PASS Rust and Era output field order", flush=True)


# SYSCOIN: These three ELF layouts are pinned by complete file digest.
# The bridge's read-only data starts 96 bytes after the text section in ROM.
# Inserting it at the end of that section would change the registered program.
# Each row gives the filename stem, text size, .rodata file offset, physical
# address and byte length. Both ROMs are padded independently, unlike the app.
ROM_LAYOUTS = {
    "Unrolled": ("unrolled_base", 3859696, 3866624, 3859696, 215884),
    "Bridge": ("unrolled_recursion", 1812384, 1818624, 1812480, 70552),
    "Unified": ("unified_recursion", 1383352, 1388544, 1383352, 63064),
}


def check_programs(temp, workspace, env):
    pins = json.loads((ROOT / "source_hashes.json").read_text())
    roles = runpy.run_path(str(ROOT / "trusted_programs.py"))["ROLES"]
    for role, (identity, _, pc, _) in roles.items():
        if role != "App":
            stem, text_size, offset, address, size = ROM_LAYOUTS[role]
            rel = ("tools/gkr_verifier/full_statement_verifiers/ethproofs_soundcalc/"
                   f"fsv_{stem}_layer_sec_152_blake2_with_compression.elf")
            elf = (ROOT.parent.parent / rel).read_bytes()
            if hashlib.sha256(elf).hexdigest() != pins[rel]:
                sys.exit(f"Changed verifier ELF for {role}")
            rom = bytearray(4 * 1024 * 1024)
            rom[:text_size] = elf[4096:4096 + text_size]
            (temp / f"{role.lower()}.text").write_bytes(rom)
            rom[address:address + size] = elf[offset:offset + size]
            (temp / f"{role.lower()}.bin").write_bytes(rom)
        args = [temp / f"{role.lower()}.bin", temp / f"{role.lower()}.text", str(pc), identity, role]
        print(role, run(["lean", "-j1", "-DwarningAsError=true", "--run",
                         ROOT / "inspect_program.lean", *args], cwd=workspace, env=env),
              end="", flush=True)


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
    # SYSCOIN: the step certificates are emitted after NativeProgramTrace.
    # Model their dependency in the same sort used for source modules.
    paths = {f.stem: f for f in sorted(PROOFS.glob('*.lean'))}
    dependencies = {name: set(re.findall(r"^import (\w+)$", src.read_text(), re.M))
                    for name, src in paths.items()}
    for imports in dependencies.values():
        if any(name.startswith("CapSteps") for name in imports):
            imports.add("NativeProgramTrace")
    remaining = set(paths)
    while remaining:
        ready = [n for n in sorted(remaining)
                 if not remaining.intersection(dependencies[n])]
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


def verify_module(src, temp, workspace, env, kernel):
    name = src.stem
    output = Path(temp) / (name + ".olean")
    unit = Path(temp) / src.name
    if unit != src:
        unit.write_bytes(src.read_bytes())
    text = run(["lean", "-j1", "-DwarningAsError=true", f"--root={temp}", "-o", output, unit],
               cwd=workspace, env=env)
    n = check_report(src, text)
    print(text, end="")
    if kernel:
        # SYSCOIN: use LeanChecker's own replayFromImports on this fresh
        # object. A CLI prefix search rescans all of Mathlib per module.
        report = run(["lean", "-j1", "-DwarningAsError=true", ROOT / "replay_kernel.lean"],
                     cwd=workspace, env=dict(env, SYSCOIN_REPLAY_MODULE=str(output)))
        if report.strip() != f"replayed {name}":
            sys.exit(f"Missing kernel replay for {name}: {report[:300]}")
    print(f"PASS {name} {n} roots"+(" and kernel replay" if kernel else ""), flush=True)
    return n


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("lean", type=Path, help="the built cs_formal_verification/lean directory")
    p.add_argument("--kernel", action="store_true", help="replay each fresh module through LeanChecker")
    p.add_argument("--guest", type=Path, help="check the fe795895 app.bin and app.text directory")
    p.add_argument("--trusted", type=Path, help="also require this copy of the release registry to match byte-for-byte")
    p.add_argument("--input", type=Path, action="append", default=[],
                   help="repeat to exercise the proved loader on decoded 5757 prover input bytes")
    for option, profile in (("--sidecar", "release"), ("--archive-sidecar", "archive")):
        p.add_argument(option, dest=profile, type=Path, action="append", nargs=3,
                       metavar=("NC4", "REGISTERS", "CARRIER"), default=[],
                       help=f"compare {profile} NC4 bytes with 16 return words and the typed carrier")
        p.add_argument(option + "-stream", dest=profile + "_stream", type=Path, action="append",
                       nargs=5, metavar=("LE32", "NC4", "REGISTERS", "COUNTS", "CARRIER"), default=[],
                       help=f"compare the full {profile} LE32 and NC4 returns including tagged counts")
        p.add_argument(option + "-transcript", dest=profile + "_transcript", type=Path,
                       action="append", nargs=6, default=[],
                       metavar=("LE32", "NC4", "REGISTERS", "COUNTS", "CARRIER", "READER"),
                       help=f"compare {profile} return files and the two-slot verifier work log")
        p.add_argument(option + "-steps", dest=profile + "_steps", type=Path,
                       action="append", nargs=7, default=[],
                       metavar=("LE32", "NC4", "REGISTERS", "COUNTS", "CARRIER", "READER", "STEPS"),
                       help=f"check the same {profile} return against both verifier logs")
        p.add_argument(option + "-recording", dest=profile + "_recording", type=Path,
                       action="append", nargs=9, default=[],
                       metavar=("LE32", "NC4", "REGISTERS", "COUNTS", "CARRIER", "READER", "STEPS",
                                "STARTS", "SUFFIX"),
                       help=f"compare {profile} return files with the CPU and verifier cursors")
    p.add_argument("--guest-sample", type=Path, action="append", default=[],
                   help="one-block statement directory, requires --guest")
    p.add_argument("--guest-cycle-limit", type=int,
                   help="run each guest sample through the first stationary PC within this many cycles")
    p.add_argument("--archive-probes", action="append", nargs=3, default=[],
                   metavar=("ROLE", "PREFIXES", "PACKETS"),
                   help="check a fresh terminal search by role, comma-separated counts and raw file")
    p.add_argument("--archive-events", action="append", nargs=3, default=[],
                   metavar=("ROLE", "PACKETS", "DIRECTORY"),
                   help="check worker interleaving, verification record and host draw")
    p.add_argument("--archive-reader", type=Path,
                   help="compare the native and NC4 read log for the historical 320-transfer shape")
    p.add_argument("--work-history", type=Path,
                   help="check the FF09 audit work.json pipeline and launch frame projection")
    args = p.parse_args()
    traces = []
    for role, packets_file, directory in args.archive_events:
        if role not in ("memory", "unified", "blake"):
            p.error("Expected memory, unified or blake")
        traces.append((role, Path(packets_file).resolve(strict=True), Path(directory).resolve(strict=True)))
    packets = []
    for role, counts, path in args.archive_probes:
        items = counts.split(",")
        if (role not in ("memory", "unified", "blake") or len(items) > 192 or
                (role != "memory" and len(items) != 1) or
                any(not re.fullmatch("[0-9]{1,20}", item) for item in items)):
            p.error("Expected a terminal role and one prefix length per active worker")
        total = sum(map(int, items))
        raw = Path(path).resolve(strict=True)
        if total == 0 or raw.stat().st_size != 20 * total:
            p.error("Expected one 20-byte packet per candidate")
        packets.append((role, counts, raw, len(items)))
    streams = []
    transcripts = []
    for mode in ("release", "archive"):
        for files in (getattr(args, mode + "_stream") + getattr(args, mode + "_transcript") +
                      getattr(args, mode + "_steps") + getattr(args, mode + "_recording")):
            full, wire, registers, counts, carrier = (f.stat().st_size for f in files[:5])
            if not (4 <= full <= 2**21 and full % 4 == 0 and 9 <= wire <= 2**21 and
                    (registers, counts, carrier) == (64, 16, 33)):
                p.error("Expected full LE32, NC4 and 64, 16 and 33 bytes of return data")
            group = [mode, *(f.resolve() for f in files)]
            if len(files) >= 6:
                if not 0 < files[5].stat().st_size <= 2**21:
                    p.error("Expected bounded verifier read records")
                if len(files) >= 7 and files[6].stat().st_size != 214792:
                    p.error("Expected the two-slot verifier action log")
                if len(files) == 9:
                    starts = files[7].stat().st_size
                    if not 0 < starts <= 1890 * 52 or starts % 52 or files[8].stat().st_size != 5732:
                        p.error("Expected complete start rows and a two-slot CPU suffix")
                transcripts.append(group)
            else:
                streams.extend(group)
    replays = []
    for mode in ("release", "archive"):
        for wire, registers, carrier in getattr(args, mode):
            if not (9 <= wire.stat().st_size <= 2**21 and
                    registers.stat().st_size == 64 and carrier.stat().st_size == 33):
                p.error("Expected a 9..2097152 byte NC4 file, 64 bytes of return words and a 33-byte carrier")
            replays.extend([mode, wire.resolve(), registers.resolve(), carrier.resolve()])
    if args.input and args.guest is None:
        p.error("--input requires --guest")
    if args.guest_sample and args.guest is None:
        p.error("--guest-sample requires --guest")
    bounds = []
    if args.guest_cycle_limit is not None:
        if not args.guest_sample or args.guest_cycle_limit < 1:
            p.error("--guest-cycle-limit requires --guest-sample and a positive cycle count")
        bounds = [str(args.guest_cycle_limit)]
    samples = [d.resolve(strict=True) for d in args.guest_sample]
    tapes = [f.resolve(strict=True) for f in args.input]
    for d in samples:
        for name, size in [("preimage.bin", 128), ("packed.bin", 304),
                           ("public-input.bin", 32), ("registers.bin", 32)]:
            if (d / name).stat().st_size != size:
                p.error(f"Expected {size} bytes in {name}")
        tapes.append((d / "words.le32").resolve(strict=True))
    blobs = read_guest(args.guest) if args.guest is not None else None
    workspace = args.lean.resolve(strict=True)
    inventory = json.loads((ROOT / "roots.json").read_text())
    files = list(modules())
    if "NativeProgramTrace" not in inventory:
        sys.exit("Missing program trace module")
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
    print(run([sys.executable, "-IB", "check_reduced_continuation.py",
               str(ROOT.parents[1]), "--require-schedules"]), end="", flush=True)
    if run([sys.executable, "-IB", "sensitivity.py"]) != (ROOT / "LOOKUP_BUDGET.md").read_text():
        sys.exit("The published error table differs from the computed ledger")
    version = run(["lean", "--version"], cwd=workspace).strip()
    print(version, flush=True)
    if "version 4.35.0," not in version:
        sys.exit("Use the pinned Lean version")
    deps = run(["lake", "env", "printenv", "LEAN_PATH"], cwd=workspace).strip().splitlines()[-1]
    with TemporaryDirectory(prefix="syscoin-lean-") as temp:
        env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=temp + os.pathsep + deps)
        # Render against the checkout so an exported tarball can be checked without Git.
        print(run([sys.executable, "-IB", "native_spans.py", temp]), end="", flush=True)
        total = 0
        count = len(files)
        for name, source in files:
            total += verify_module(source, temp, workspace, env, args.kernel)
            if name != "NativeProgramTrace":
                continue
            # Re-create the original file encoding before checking the pinned SHA-256.
            registry = Path(temp) / "trusted.json"
            registry.write_bytes(json.dumps(json.loads((ROOT / "v33-programs.json").read_text()),
                                            indent=2).encode())
            if args.trusted is not None and args.trusted.read_bytes() != registry.read_bytes():
                sys.exit("Provided trusted.json does not match the release registry")
            print(run([sys.executable, "-IB", ROOT / "trusted_programs.py", registry, temp],
                      cwd=workspace, env=env), end="", flush=True)
            for role in ("App", "Unrolled", "Bridge", "Unified"):
                source = Path(temp) / f"CapSteps{role}.lean"
                if re.findall(r"^#print axioms (.+)$", source.read_text(), re.M) != [f"V33.Pinned.{role}.endpoint"]:
                    sys.exit(f"Missing certificate root for {role}")
                total += verify_module(source, temp, workspace, env, args.kernel)
                count += 1
        # Disjoint import trees can independently pass with conflicting declarations.
        bundle = Path(temp) / "SyscoinTogether.lean"
        names = sorted(p.stem for p in Path(temp).glob("*.olean"))
        if len(names) != count or not set(inventory).issubset(names):
            sys.exit("Incomplete set of built modules")
        bundle.write_text("".join(f"import {name}\n" for name in names))
        run(["lean", "-j1", "-DwarningAsError=true", bundle], cwd=workspace, env=env)
        print(f"PASS combined import of all {count} modules", flush=True)
        print(f"PASS {count} modules, {total} explicit audit roots", flush=True)
        check_sha4_sample(workspace, env)
        print(run(["lean", "-j1", "-DwarningAsError=true", "--run", ROOT / "inspect_anchors.lean",
                   ROOT.parent.parent / "full_statement_verifier/src/native_sidecar"],
                  cwd=workspace, env=env), end="", flush=True)
        for role, counts, path, workers in packets:
            print(run([sys.executable, "-IB", ROOT / "check_probes.py", role, str(workers), path]),
                  end="", flush=True)
            print(run(["lean", "-j1", "-s65536", "-DwarningAsError=true", "--run",
                       ROOT / "inspect_probes.lean", ROOT.parent.parent / "fixtures/native/erc20_320.le32",
                       path, role, counts], cwd=workspace, env=env), end="", flush=True)
        for role, path, directory in traces:
            print(run([sys.executable, "-IB", ROOT / "check_events.py", role, path, directory]),
                  end="", flush=True)
            print(run(["lean", "-j1", "-s1048576", "-DwarningAsError=true", "--run",
                       ROOT / "inspect_events.lean", ROOT.parent.parent / "fixtures/native/erc20_320.le32",
                       role, path, directory, *([args.archive_reader.resolve()] if args.archive_reader else [])],
                      cwd=workspace, env=env), end="", flush=True)
        if args.archive_reader is not None:
            print(run(["lean", "-j1", "-s262144", "-DwarningAsError=true", "--run",
                       ROOT / "inspect_reader.lean", ROOT.parent.parent / "fixtures/native/erc20_320.le32",
                       args.archive_reader.resolve()], cwd=workspace, env=env), end="", flush=True)
        if args.work_history is not None:
            print(run(["lean", "-j1", "-DwarningAsError=true", "--run", ROOT / "inspect_history.lean",
                       "work", args.work_history.resolve()], cwd=workspace, env=env), end="", flush=True)
        for group in transcripts:
            print(run(["lean", "-j1", "-s1048576", "-DwarningAsError=true", "--run",
                       ROOT / "inspect_stream.lean", *group], cwd=workspace, env=env),
                  end="", flush=True)
        if streams:
            print(run(["lean", "-j1", "-s1048576", "-DwarningAsError=true", "--run",
                       ROOT / "inspect_stream.lean", *streams], cwd=workspace, env=env),
                  end="", flush=True)
        if replays:
            print(run(["lean", "-j1", "-s524288", "-DwarningAsError=true", "--run",
                       ROOT / "inspect_nc4.lean", *replays], cwd=workspace, env=env),
                  end="", flush=True)
        if blobs is not None:
            check_guest(blobs, Path(temp), workspace, env, tapes)
            for d in samples:
                print(run(["lean", "-j1", "-s524288", "-DwarningAsError=true", "--run",
                           ROOT / "inspect_sample.lean", Path(temp) / "app.bin",
                           Path(temp) / "app.text", d, *bounds], cwd=workspace, env=env), end="", flush=True)
            check_programs(Path(temp), workspace, env)
        else:
            print("SKIP compiled guest inventory (supply --guest DIRECTORY)")


if __name__ == "__main__":
    main()
