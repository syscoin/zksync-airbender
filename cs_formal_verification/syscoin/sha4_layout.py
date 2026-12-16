"""Check the decoded SHA4Columns gates and ports against the Rust export."""
import hashlib
import json
import sys
from pathlib import Path

P = 2013265921
R = 2**32 % P


def require(tag, actual, expected):
    if actual != expected:
        raise ValueError(f"unexpected SHA group4 {tag}: {actual} != {expected}")


def ports(layout):
    """Reconstruct accesses in their physical order, before reversing for RVHistory."""
    m = layout["memory_layout"]
    require("memory width", m["total_width"], 159)
    require("witness width", layout["witness_layout"]["total_width"], 651)
    require("invocation", m["delegation_state"], {"execute": 156, "invocation_timestamp": [157, 158]})
    expected = []
    for reg, j, count in [(10, 2, 8), (11, 54, 16), (12, 154, 0)]:
        expected.append({"Readonly": {
            "in_cycle_write_index": 2, "address": {"ConstantRegister": reg},
            "read_timestamp": [j-2, j-1], "read_value": {"U16Limbs": [j, j+1]}}})
        for i in range(count):
            b = j + 2 + 6*i
            expected.append({"Write": {
                "in_cycle_write_index": 2,
                "address": {"IndirectRam": {
                    "base_register_value": [j, j+1], "base_register_index": reg,
                    "constant_offset": 4*i, "indirect_access_idx_for_register": i, "variable_offset": None}},
                "read_timestamp": [b, b+1], "read_value": {"U16Limbs": [b+2, b+3]},
                "write_value": {"U16Limbs": [b+4, b+5]}}})
    actual = m["ram_access_sets"]
    require("port count", len(actual), len(expected))
    for i, (a, e) in enumerate(zip(actual, expected)):
        require(f"port {i}", a, e)


def gates(layout):
    def column(v):
        (kind, pos), = layout["placement_data"][str(v)].items()
        return {"BaseLayerMemory": "M", "BaseLayerWitness": "W"}[kind] + str(pos)

    # Coefficients are serialized in Montgomery form. Preserve multiplicity
    # and the sign of each monomial when resolving virtual variable IDs.
    def gate(degree, index, expected):
        row = layout[f"degree_{degree}_constraints"][index]
        terms = row.get("quadratic_terms", []) + row["linear_terms"]
        if row["constant_term"]:
            terms.append([row["constant_term"]])
        actual = sorted((c, tuple(map(column, vs))) for c, *vs in terms)
        want = sorted((c * R % P, tuple(vs)) for c, *vs in expected)
        require(f"degree {degree} gate {index}", actual, want)

    def lookup(kind, index, lane, divisor=1):
        key = {"M": "BaseLayerMemory", "W": "BaseLayerWitness"}[lane[0]]
        coeff = pow(divisor, -1, P) * R % P
        require(f"{kind} {index}", layout[kind + "_lookup_expressions"][index], {
            "input": {"linear_terms": [[coeff, {key: int(lane[1:])}]], "constant": 0},
            "lookup_set_index": index})

    gate(1, 0, [(1, "M155")])
    gate(1, 1, [(1, f"W{i}") for i in range(16)] + [(-1,)])
    gate(1, 2, [(i, f"W{i}") for i in range(1, 16)] + [(-1, "M154")])
    for i in range(16):
        gate(2, 54+i, [(1, f"W{i}", f"W{i}"), (-1, f"W{i}")])

    # x10 has 8 words and x11 has 16. The block comparison is in units of
    # 64 bytes for both. The two 19-bit checks use different divisors.
    delta = [(-1, "W50")]
    for i, (low, high, first, divisor) in enumerate([("M2", "M3", 18, 32), ("M54", "M55", 34, 64)]):
        sign = 2*i - 1
        diff = f"W{16+i}"
        gate(2, 1+i, [(1, "M156", high), (-64, "M156"), (-1, diff)])
        lookup("range_check_16", i, diff)
        lookup("timestamp_range_check", 55+i, low, divisor)
        pack = [(-1, low)]
        delta.append((sign * 1024, high))
        for bit in range(16):
            lane = f"W{first+bit}"
            gate(2, 70+16*i+bit, [(1, lane, lane), (-1, lane)])
            pack.append((1 << bit, lane))
            if bit >= 6:
                delta.append((sign * (1 << (bit-6)), lane))
        gate(1, 3+i, pack)
    gate(1, 5, delta)
    gate(2, 4, [(1, "W50", "W51"), (1, "W52"), (-1,)])
    gate(2, 5, [(1, "M156", "W52")])


if __name__ == "__main__":
    raw = Path(sys.argv[1]).read_bytes()
    _, digest = json.loads(Path(__file__).with_name("layouts.json").read_bytes())["sources"]["sha256_group4"]
    require("layout digest", hashlib.sha256(raw).hexdigest(), digest)
    circuit = json.loads(raw)
    ports(circuit)
    gates(circuit)
    print("PASS SHA group4 projection: 27 ports, 58 polynomial constraints and 4 range checks")
