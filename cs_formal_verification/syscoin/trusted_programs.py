"""Render kernel-checkable program digests for a release trusted.json file."""
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys

EXPECTED = "19ffd4b1e5f1fcd9b54ab7c097eee76169b30c68103b19c579e6f2f7dd6aa57d"

# SYSCOIN: The bridge (unrolled verifier on the unified machine) and the
# repeated unified verifier have the same machine and circuit tags. Select
# by program identity, never by the order in which the worker stored them.
ROLES = {
    "App": ("27da76c7ffb210b4b59c268d8f31efaf4dc3070cab3f7d491adc0457b5a8a535",
            "UnrolledFullUnsigned", 1165380, [1, 2, 3, 4, 16, 17]),
    "Unrolled": ("5a10a331f452b7d0cf07ebd4a40a5fb3054c8c976e1ed74841abdf51013fdf1b",
                 "UnrolledReduced", 3858172, [1, 2, 3, 16]),
    "Bridge": ("c4364c4d53a176d1ce7cc86fe6ac8ec7566d501595a98dcf6cc80c058b0b6355",
               "Unified", 1811428, [128]),
    "Unified": ("fd50e70bc9bd3436e2ec1105bb90ae567bd24ea4712eb4f23e6f106a2904cd1e",
                "Unified", 1382396, [128]),
}


def require(ok, message):
    if not ok:
        sys.exit(message)


def words(values, n):
    return (isinstance(values, list) and len(values) == n and
            all(type(x) is int and 0 <= x < 2**32 for x in values))


def little(values):
    return struct.pack(f"<{len(values)}I", *values)


def decode(data):
    require((data["schema_version"], data["inner_blake2s_rounds"], data["soundness_mode"]) ==
            (2, 10, "EthproofsSoundnessCalc"), "Unexpected trusted profile")
    require(bytes(data["program_hash"]).hex() == ROLES["App"][0], "Wrong application")
    programs = {bytes(p["program_hash"]).hex(): p for p in data["programs"]}
    require(len(data["programs"]) == len(ROLES) and
            set(programs) == {r[0] for r in ROLES.values()}, "Unexpected verifier set")
    result = {}
    for role, (identity, machine, pc, tags) in ROLES.items():
        p = programs[identity]
        setups = p["setups"]
        require(p["machine"] == machine and p["exit_pc"] == pc and
                set(setups) == set(map(str, tags)), f"{role}: wrong PC, machine or circuit tags")
        blocks = [[pc] + [0] * 15]
        for tag in tags:
            cap = setups[str(tag)]["setup_caps"]["cap"]
            require(len(cap) == 16 and all(words(row, 8) for row in cap), f"{role}: bad cap")
            blocks.extend(cap[j] + cap[j+1] for j in range(0, 16, 2))
        expected = hashlib.blake2s(b"".join(map(little, blocks))).digest()
        require(words(p["end_params"], 8) and little(p["end_params"]) == expected,
                f"{role}: BLAKE2s differs from end_params")
        result[role] = blocks
    return result


def array(values):
    return "#[" + ", ".join(hex(v) for v in values) + "]"


def render(folder, role, blocks):
    # SYSCOIN: The evaluator only proposes intermediate states. Each step is
    # rechecked in the kernel. Block data, lengths and flags come from the
    # pinned input, never from the evaluator. Avoid one huge reduction of
    # the entire compression chain in a single kernel invocation.
    head = f"""import NativeProgramTrace

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4200000
namespace V33.Pinned.{role}
"""
    declarations = [
        f"def b{i} : Block := ⟨{array(b)}, {64*(i+1)}, {str(i+1 == len(blocks)).lower()}⟩"
        for i, b in enumerate(blocks)]
    schedule = "def schedule : List Block := [" + ", ".join(f"b{i}" for i in range(len(blocks))) + "]"
    proposal = folder / f"Propose{role}.lean"
    proposal.write_text(head + "\n".join(declarations) + "\n" + schedule + """
#eval show IO Unit from do
  let mut h := initial
  for block in schedule do
    h := forward h block
    IO.println s!"{h.toList.map UInt32.toNat}"
""")
    rows = subprocess.check_output(["lean", "-j1", "-DwarningAsError=true", proposal],
                                   text=True).splitlines()
    require(len(rows) == len(blocks), f"{role}: wrong number of intermediate states")
    lines = [head, *declarations, schedule]
    previous = "initial"
    for i, row in enumerate(rows):
        state = json.loads(row)
        require(words(state, 8), f"{role}: malformed intermediate state")
        lines.append(f"def st{i} : Array UInt32 := {array(state)}")
        lines.append(f"theorem step{i} : forward {previous} b{i} = st{i} := by decide +kernel")
        previous = f"st{i}"
    trace = "".join(f"(.step step{i} " for i in range(len(rows))) + "(.done _)" + ")" * len(rows)
    lines.append(f"""
def words := input schedule
theorem fields : chunks words = schedule := chunks_input (by decide +kernel) (by decide +kernel)
theorem chain : Trace initial schedule {previous} :=
  {trace}
theorem endpoint : digest words = {role.lower()} :=
  bound fields chain (by decide +kernel)
#print axioms V33.Pinned.{role}.endpoint
end V33.Pinned.{role}
""")
    (folder / f"CapSteps{role}.lean").write_text("\n".join(lines))


if __name__ == "__main__":
    raw = Path(sys.argv[1]).read_bytes()
    require(hashlib.sha256(raw).hexdigest() == EXPECTED, "Wrong trusted.json digest")
    for name, parts in decode(json.loads(raw)).items():
        render(Path(sys.argv[2]), name, parts)
        print(f"Rendered {name} from {len(parts)} pinned blocks")
