#!/usr/bin/env python3
"""SYSCOIN. Extract native140 Rust spans for Lean and check pinned Rust and CUDA sites."""
from hashlib import sha256
from pathlib import Path
import json
import re
import runpy
import sys

ROOT = Path(__file__).resolve().parent
TREE = ROOT.parent.parent
GEN = "verifier/src/generated/unified_reduced_machine/native140/"
DGEN = "verifier/src/generated/blake2_with_extended_control/native140/"
DGKR = DGEN + "gkr.rs"
SPARSE = "full_statement_verifier/src/native_sidecar/sparse.rs"
GKR = GEN + "gkr.rs"
WHIR = GEN + "whir.rs"
CONFIG = GEN + "constants.rs"
COMMON = "verifier/src/generated/common_native140/mod.rs"


def pick(path, rows):
    return [(path, i, i) for i in rows]


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def spans():
    # Inclusive line numbers in the frozen source. Compare the whole source
    # digest before slicing, even if a change is outside a rendered span.
    return {
        "gate_poly.rs": [(DGKR, 230, 12228)],
        "gate_vector_columns.rs": [(DGKR, 12231, 12238)],
        "gate_vector_terms.rs": [(DGKR, 12239, 12245)],
        "gate_simple.rs": [(DGKR, a, b) for a, b in [
            (12256, 12998), (13309, 13617), (13883, 14041), (14282, 14364),
            (14594, 14638), (14863, 14887), (15106, 15127), (15346, 15355),
        ]],
        "gate_scalar.rs": [(DGKR, 17535, 17625)],
        "gate_scalar_terms.rs": [(DGKR, 17626, 17889)],
        "gate_multi.rs": [(DGKR, 17914, 18106)],
        "gate_multi_columns.rs": [(DGKR, 18108, 19255)],
        "gate_multi_terms.rs": [(DGKR, 19257, 20781)],
        "gate_special.rs": [(DGKR, 20818, 20818)],
        "gate_special_terms.rs": [(DGKR, 20819, 20820)],
        "app_permutation.rs": [
            (f"verifier/src/generated/{kind}/native140/gkr.rs", start, stop)
            for kind, start, stop in [
                ("add_sub_lui_auipc_mop", 4200, 4576),
                ("jump_branch_slt", 4100, 4476),
                ("shift_binop", 4969, 5393),
                ("unsigned_mul_div", 4760, 5136),
                ("mem_word_only", 4471, 4887),
                ("mem_subword_only", 5453, 5869),
                ("keccak_theta_rho", 7183, 9275),
                ("keccak_column_parity", 4275, 6103),
                ("keccak_chi5", 4149, 5713),
            ]
        ],
        "gate_permutation.rs": [(DGKR, 20842, 25987)],
        "gate_timestamp.rs": [(DGKR, 15668, 15696)],
        "blake_setup.rs": [
            ("common_constants/src/lib.rs", 32, 32),
            ("common_constants/src/delegation_types/blake2s_with_control.rs", 5, 5),
            ("circuit_defs/setups/generated/delegation_parameters_ethproofs_soundcalc.rs", 4, 171),
        ],
        "blake_widths.rs": [
            (DGEN + "constants.rs", 15, 24), (DGEN + "constants.rs", 82, 83),
            ("blake2s_u32/src/lib.rs", 24, 24), ("blake2s_u32/src/lib.rs", 26, 26),
            ("field/src/baby_bear/ext6.rs", 647, 648), ("verifier_common/src/lib.rs", 49, 49),
        ],
        "blake_lookup.rs": [("verifier_common/src/whir/mod.rs", 167, 170), (DGKR, 15706, 15722)],
        "blake_reductions.rs": pick(DGKR, [i for i in range(15832, 16831)
                                           if (i - 15832) % 66 in (0, 4, 8)]),
        "blake_stages.rs": pick(DGKR, [i for i in range(16883, 17212)
                                      if (i - 16883) % 45 in (0, 1, 5, 9, 13)]
                             + [17234, 26010, 26011]),
        "blake_descriptors.rs": [(DGKR, a, b) for a, b in [
            (25, 214), (13193, 13292), (13812, 13866), (14236, 14265),
            (14559, 14577), (14833, 14846), (15082, 15089), (15322, 15329),
        ]],
        "blake_layout.rs": [(DGKR, 17261, 17520)],
        "blake_initial.rs": (
            pick(DGEN + "constants.rs", (70, 71, 72, 74, 77, 78, 89, *range(91, 98)))
            + pick(DGEN + "whir.rs", (194, 195, *range(201, 207), 312, 316, 317, 321, 322, 326,
                                      327, 329, 334, 338, 339, 343, 344, 348, 349, 351, 356,
                                      360, 361, 365, 366, 370, 371, 373))
            + pick("field/src/baby_bear/base.rs", (485,))
        ),
        "classify.rs": [(SPARSE, 3, 22)],
        "group.rs": [(SPARSE, 79, 110)],
        "widths.rs": [
            (GEN + "constants.rs", 15, 24), (GEN + "constants.rs", 82, 83),
            ("blake2s_u32/src/lib.rs", 24, 24), ("blake2s_u32/src/lib.rs", 26, 26),
            ("field/src/baby_bear/ext6.rs", 647, 648), ("verifier_common/src/lib.rs", 49, 49),
        ],
        "initial.rs": [("verifier_common/src/gkr/mod.rs", 224, 238)],
        "lookup.rs": [("verifier_common/src/whir/mod.rs", 167, 170), (GKR, 6849, 6865)],
        "dimension_calls.rs": [(GKR, i, i) for layer in range(20)
                               for i in (7034 + 66 * layer, 7038 + 66 * layer, 7042 + 66 * layer)],
        "main_calls.rs": [(GKR, i, i) for x in (8349, 8394, 8439, 8707)
                          for i in (x, x + 1, x + 5, x + 9, x + 13) + ((x + 36,) if x >= 8439 else ())]
                         + [(GKR, 9399, 9400)],
        "whir_profile.rs": (
            pick(CONFIG, (70, 71, 72, 74, 77, 78, 89, 91, 92, 94, 95))
            + pick(WHIR, (97, 98, *range(104, 110)))
            + pick(COMMON, (580, 584))
            + pick("field/src/baby_bear/base.rs", (485,))
        ),
        "whir_openings.rs": pick(WHIR, [
            i + offset for offset in (0, 17, 34) for i in (239, 242, 243, 247, 248, 250)
        ]),
    }


CONSTANTS = """CLAIM_POINT_CAPACITY WHIR_FOLD_STEPS WHIR_QUERIES WHIR_POW_BITS WHIR_FOLDING_POW_BITS
WHIR_NUM_OOD_SAMPLES WHIR_OOD_POW_BITS MAX_POW_ENTRIES FINAL_MONOMIALS_LEN WHIR_ORACLE_DEPTHS
WHIR_CAP_SIZE WHIR_CAP_WORDS""".split()
PROGRAM = """NUM_INTERNAL_ROUNDS INTERNAL_QUERY_INDEX_BITS INTERNAL_NUM_COSETS INTERNAL_NUM_COSETS_LOG2
INTERNAL_COSET_TREE_SIZE INTERNAL_RS_DOMAIN_LOG2 INTERNAL_DRAW_WORDS MAX_INTERNAL_NUM_QUERIES
MAX_INTERNAL_DRAW_WORDS FINAL_FOLD_STEPS FINAL_NUM_QUERIES FINAL_VALUES_PER_LEAF FINAL_QUERY_INDEX_BITS
FINAL_RS_DOMAIN_LOG2 FINAL_NUM_COSETS FINAL_NUM_COSETS_LOG2 FINAL_COSET_TREE_SIZE FINAL_DRAW_WORDS
FINAL_POW_BITS FINAL_FOLDING_POW_BITS FINAL_ORACLE_DEPTH_IDX""".split()

def later(dest, data):
    # Only the selected constants and buffer size differ in the shared tail.
    starts = [417, 434, 447, 450, 451, 531, 552, 560, 616, 628, 655, 661, 718, 739, 747, 898, 915, 929, 975]
    masked = []
    for label, folder, offset in [("unified", GEN, 0), ("blake", DGEN, 75)]:
        body = data[folder + "whir.rs"]
        marker = b"pub fn verify_internal_whir_round"
        require(body.count(marker) == 1, "internal phase count " + label)
        sites = [1 + body[:m.start()].count(b"\n")
                 for m in re.finditer(rb"\bnd_source\b", body) if m.start() >= body.index(marker)]
        require(sites == [i + offset for i in starts], "later WHIR reader drift " + label)
        tail = body.split(b"pub const NUM_INTERNAL_ROUNDS:", 1)[1]
        parts = []
        for name, keys in [("constants.rs", CONSTANTS), ("whir.rs", PROGRAM)]:
            for key in keys:
                grammar = rb"^(?:pub )?const " + key.encode() + rb": [^=]+?=\s*[^;]+;\n"
                rows = re.findall(grammar, data[folder + name], flags=re.M)
                require(len(rows) == 1, "ambiguous WHIR constant " + key)
                parts.append(rows[0])
                if name == "whir.rs":
                    tail = tail.replace(rows[0], b"<" + key.encode() + b">\n")
        masked.append(re.sub(rb"pub const WHIR_HASH_BUF_SIZE: usize = \d+usize;", b"WHIR_HASH_BUF_SIZE", tail))
        (dest / f"later_{label}.rs").write_bytes(b"".join(parts))
    require(masked[0] == masked[1], "different later-round code")
    print("PASS both later WHIR schedules and 19 ordered access sites per generated tail")


def gates(dest, data):
    # Compare the repeated dispatch bodies independently from their numeric
    # inputs. The latter are decoded from the two source files in Lean.
    (dest / "gate_unified.rs").write_bytes(data[GKR])
    kinds = {key: set() for key in ("simple", "sc", "vs", "vl")}
    for name, simple_count, vl_count in ((GKR, 5, 2), (DGKR, 8, 1)):
        src = data[name].decode()
        simple = re.findall(r"while _sg > 0(.*?^    \})$", src, re.M | re.S)
        require(len(simple) == simple_count, "number of simple gate sites")
        kinds["simple"].update(simple)
        for tag in ("sc", "vs", "vl"):
            loops = re.findall(r"let mut _" + tag + r" = 0;.*?_" + tag + r" \+= 1;\s*\}", src, re.S)
            require(len(loops) == (vl_count if tag == "vl" else 1), "gate loop count " + tag)
            for loop in loops:
                line = re.sub(r"\s+", " ", loop).strip()
                kinds[tag].add(re.sub(r"\b\d+(usize|u32|u64)?\b", "?", line))
    for key, bodies in kinds.items():
        require(len(bodies) == 1, "different dispatch body " + key)
    print("PASS four shared gate dispatch families")


def app_folders():
    slots = ["unrolled_circuits/" + name for name in (
        "add_sub_lui_auipc_mop", "jump_branch_slt", "shift_binary", "mul_div_unsigned",
        "load_store_word_only", "load_store_subword_only", "inits_and_teardowns")]
    slots += ["blake2_with_compression", "keccak_theta_rho", "keccak_column_parity", "keccak_chi5"]
    return slots


def app_rows(pinned):
    """Translate the physical memory layouts independently of generated GKR code."""
    modulus = 2013265921

    def col(n=0, *terms):
        def mont(x):
            return (x << 32) % modulus

        return [mont(n), len(terms)] + [v for k, i in terms for v in (mont(k), i)]

    def direct(i):
        return col(0, (1, i))

    def word(data):
        if "U16Limbs" in data:
            a, b = data["U16Limbs"]
            return [direct(a), direct(b)]
        a, b, c, d = data["U8Limbs"]
        return [col(0, (1, a), (256, b)), col(0, (1, c), (256, d))]

    def address(data):
        if "RegisterOnly" in data:
            return [col(), direct(data["RegisterOnly"]["register_index"]), None]
        if "ConstantRegister" in data:
            return [col(), col(data["ConstantRegister"]), None]
        if "RegisterOrRam" in data:
            ref = data["RegisterOrRam"]
            [(name, flag)] = ref["address_space"].items()
            require(name in ("RegisterAddressSpace", "RamAddressSpace"), "mixed address flag")
            space = col(1, (-1, flag)) if name == "RegisterAddressSpace" else direct(flag)
            a, b = ref["address"]
            return [space, direct(a), direct(b)]
        x = data["IndirectRam"]
        a, b = x["base_register_value"]
        terms = [(1, a)]
        if x["variable_offset"] is not None:
            k, i = x["variable_offset"]
            terms.append((k, i))
        return [col(1), col(x["constant_offset"], *terms), direct(b)]

    def stamp(ts, delta=0):
        lo, hi = ts
        return [col(delta, (1, lo)), direct(hi)]

    def accesses(m, tag):
        machine = m["machine_state"]
        worker = m["delegation_state"]
        if machine:
            current = machine["initial_state"]["timestamp"]
        elif worker:
            current = worker["invocation_timestamp"]
        else:
            require(tag == 255 and not m["ram_access_sets"], "unexpected unmasked slot")
            return
        for query in m["ram_access_sets"]:
            [(mode, data)] = query.items()
            require(mode in ("Readonly", "Write"), "unknown RAM query")
            addr = address(data["address"])
            prior = word(data["read_value"])
            after = prior if mode == "Readonly" else word(data["write_value"])
            yield (addr + stamp(data["read_timestamp"]) + prior,
                   addr + stamp(current, data["in_cycle_write_index"]) + after)
        if machine:
            def pc(s):
                a, b = s["pc"]
                return [col(2), col(), None] + stamp(s["timestamp"]) + [direct(a), direct(b)]

            yield pc(machine["initial_state"]), pc(machine["final_state"])
        else:
            yield [col(), col(tag), None] + stamp(current), [col(), col(tag)]

    slots = app_folders()
    tags = [1, 2, 3, 4, 16, 17, 255, 1991, 1996, 1997, 1998]
    for folder, tag in zip(slots, tags, strict=True):
        m = json.loads(pinned(f"circuit_defs/{folder}/generated/layout.json"))["memory_layout"]
        for lane, pair in enumerate(accesses(m, tag)):
            for side, (space, *parts) in enumerate(pair):
                row = [tag, lane, side] + space
                for k, term in enumerate(parts):
                    if term is not None:
                        row.extend([k] + term)
                yield row


def app_layout(pinned, dest):
    rows = list(app_rows(pinned))
    require(len(rows) == 226, "ordinary read and write count")
    (dest / "app_layout.txt").write_text("".join(" ".join(map(str, row)) + "\n" for row in rows))


def window_gate(block, j):
    """Family 255 puts writes before reads within each pair."""
    def term(c, v, k):
        if c == 1:
            field = "addr_hi"
            extra = f"""
                let set_bits = inits_and_teardowns_top_bits[{k}usize] << address_high_bits_shift;
                if set_bits != 0 {{
                    let set_field = BabyBearField::from_u32_with_reduction(set_bits);
                    field_ops::add_assign_base(&mut addr_hi, &set_field);
                }}"""
        else:
            field, extra = "base", ""
        lhs = "mut addr_hi" if c == 1 else "base"
        return f"""{{
            let mut t = linearization_challenges[{c}usize];
            let {lhs} = evals.get_unchecked({v}usize)[j];
            {extra}
            field_ops::mul_assign_by_base(&mut t, &{field});
            field_ops::add_assign(&mut result, &t);
        }}"""

    def limb(k):
        cols = [32, 33] + ([4*k+i for i in (2, 3, 0, 1)] if j % 2 else [])
        body = " ".join(term(c, v, k) for c, v in enumerate(cols))
        return f"""{{
            let mut result = permutation_argument_additive_part;
            let ram_constant_el = BabyBearField::from_reduced_raw_repr(268435454u32);
            field_ops::add_assign_base(&mut result, &ram_constant_el);
            {body}
            result
        }}"""

    k = j - j % 2
    expected = f"""{{
        for j in 0..1 {{
            let mut lhs = {limb(k)};
            let mut rhs = {limb(k+1)};
            field_ops::mul_assign(&mut lhs, &rhs);
            let val = lhs;
            {{
                let mut h = val;
                field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
                acc[j] = h;
            }}
        }}
    }}"""
    require(block.split() == expected.split(), "standalone window " + str(j))
    return (4, k, 1 - j % 2)


def check_forward(pinned):
    """Bind the Ext6 CPU selection and the scalar adjacent-pair model."""
    job = "cpu_execution_prover/src/jobs/baby_bear/"
    base = "prover/src/gkr/prover/"
    config = "prover/src/gkr/prover_config/"

    def check(file, *parts):
        body = " ".join(pinned(file).decode().split())
        for snippet in parts:
            require(body.count(" ".join(snippet.split())) == 1, "memory reduction source " + file)

    check("cpu_execution_prover/src/upstream.rs", "ext6::BabyBearExt6 as EF;",
          "NaiveGKRBackend as DefaultBabyBearGKRBackend,")
    check(job + "mod.rs", "gkr_backend: DefaultBabyBearGKRBackend,")
    check(job + "proof.rs", "prove_configured_with_gkr_with_storage_and_backend::< BF, EF,",
          "precomputations.trace_len, &jobs.backend, &jobs.gkr_backend, worker,")
    check(config + "native140.rs", "let mut config = example_configs::standard_config(")
    check(config + "example_configs/mod.rs",
          "sumcheck_explicit_output_size_log_2: DEFAULT_PLAIN_TEXT_POLY_SIZE_LOG2,")
    check("prover/src/definitions/mod.rs", "pub const DEFAULT_PLAIN_TEXT_POLY_SIZE_LOG2: usize = 4;")
    check(base + "mod.rs", "let final_trace_size_log_2 = prover_config.sumcheck_explicit_output_size_log_2;",
          """gkr_backend .dimension_reduction_forward( &mut gkr_storage, compiled_circuit,
             trace_len.trailing_zeros() as usize, final_trace_size_log_2, pool, worker, );""",
          """for (i, addr) in v.output.iter().enumerate() {
             let poly = gkr_storage.get_ext_poly(*addr);
             assert_eq!(poly.len(), 1 << final_trace_size_log_2);
             evals_flattened.extend_from_slice(poly);
             final_evals[i] = poly.to_vec(); }""")
    check(base + "gkr_backend/naive.rs",
          """super::super::dimension_reduction::forward::evaluate_dimension_reduction_forward_with(
             storage, compiled_circuit, initial_trace_log_2, final_trace_log_2, pool, worker,
             super::super::dimension_reduction::forward::forward_pairwise_specialized,""")
    check(base + "dimension_reduction/forward.rs",
          "for input_size_log_2 in ((final_trace_log_2 + 1)..=initial_trace_log_2).rev() {",
          "let [read_set, write_set] = inputs;",
          "for (i, set) in [read_set, write_set].into_iter().enumerate() {",
          "pairwise( gkr_storage, set, output, current_layer_idx + 1, input_trace_len, pool, worker, );",
          """for i in chunk_start..(chunk_start + chunk_size) {
             let mut v = *sp.add(2 * i);
             v.mul_assign(&*sp.add(2 * i + 1));
             *dp.add(i) = v; }""")
    check("field/src/baby_bear/ext6.rs",
          "impl FieldExtension<BabyBearField> for BabyBearExt6 { const DEGREE: usize = 6;")
    check(COMMON, "pub const EXT_DEGREE: usize = <BabyBearExt6 as FieldExtension<BabyBearField>>::DEGREE;",
          """let value = unsafe { *values.get_unchecked(i) };
             let weight = unsafe { *eq.get_unchecked(i) };
             field_ops::add_assign_product(&mut result, &value, &weight);""",
          """let mut right = prev; field_ops::mul_assign(&mut right, &c);
             let mut left = prev; field_ops::sub_assign(&mut left, &right);
             unsafe { buf.set_unchecked(i, left); buf.set_unchecked(i + half, right); }""")
    print("PASS CPU Ext6 scalar dispatch, adjacent pairs, explicit output ordering and LSB weights")


def check_frame(src, size):
    n = 16 * size
    body = "".join(src.split())
    words = f"""let evals_data_words = {n}usize * EXT_DEGREE;
        {{
            let mut i = 0;
            while i < evals_data_words {{
                evals_commit_buf.data_write(i, read_reduced_field_el::<I>(nd_source).as_u32_raw_repr());
                i += 1;
            }}
        }}
        ts.commit(&mut evals_commit_buf, evals_data_words);
        let evals_slice: &[BabyBearExt6] = unsafe {{ evals_commit_buf.data_as({n}usize) }};
        let mut all_challenges = LazyVec::<BabyBearExt6, {{ CLAIM_POINT_CAPACITY + 1 }}>::new();
        draw_field_els_into_uninit::<DRAW_BUF_CAPACITY>(
            ts, &mut all_challenges.spare_capacity_mut()[..5usize],
        );
        unsafe {{ all_challenges.set_len(5usize); }}
        let batching_challenge = *all_challenges.get(5usize - 1);
        let mut eq_buf = LazyVec::<BabyBearExt6, 16usize>::new();
        let eq_challenges: &[BabyBearExt6; 4usize] = all_challenges.as_slice()[..4usize]
            .try_into().unwrap_unchecked();
        make_eq_poly(eq_challenges, &mut eq_buf);
        let prev_claims = base_layer_claims;
        prev_claims.clear();"""
    require(body.count("".join(words.split())) == 1, "memory frame extent or first challenge")



def product_ports(src, size):
    """Read the two reduction indices in claim order, checking both consumers of the 16-tuples."""
    def norm(s):
        return "".join(s.split())

    body = norm(src)
    require(body.count(f"letevals_slice:&[BabyBearExt6]=unsafe{{evals_commit_buf.data_as({16*size}usize)}};") == 1,
            "initial buffer")
    claims, outputs, reduction = "", "", ""
    for side, label in enumerate(("read", "write")):
        claims += norm(f"""{{
            let vals: &[BabyBearExt6; 16usize] =
                evals_slice[{16*side}usize..{16*(side+1)}usize].try_into().unwrap_unchecked();
            let eq_arr: &[BabyBearExt6; 16usize] = eq_buf.as_slice().try_into().unwrap_unchecked();
            let claim = dot_eq(vals, eq_arr);
            prev_claims.push(claim);
        }}""")
        idx = "16usize + i" if side else "i"
        outputs += norm(f"""
            let mut {label}_product = BabyBearExt6::ONE;
            for i in 0..16usize {{
                let eval = *evals_slice.get_unchecked({idx});
                field_ops::mul_assign(&mut {label}_product, &eval);
            }}
        """)
        acc = "acc = v01;" if size == 2 and side else """{
            let mut h = v01;
            field_ops::add_assign_product(&mut h, &acc, &batch_base);
            acc = h;
        }"""
        reduction = norm(f"""{{
            let si = unsafe {{ *indices.get_unchecked({side}usize) }};
            let es = unsafe {{ evals.get_unchecked(si) }};
            let e0 = unsafe {{ *es.get_unchecked(0) }};
            let e1 = unsafe {{ *es.get_unchecked(1) }};
            let mut v01 = e0;
            field_ops::mul_assign(&mut v01, &e1);
            {acc}
        }}""") + reduction
    outputs += "permutation_read_product=read_product;permutation_write_product=write_product;"
    require(body.count(claims) == body.count(outputs) == body.count(reduction + "acc}") == 1,
            "initial and reduced product order")
    require("prev_claims.push(" not in body.split(claims)[0], "earlier initial claims")
    ports = re.findall(r"const DIM_REDUCE_INDICES_\d+:\s*\[usize; \d+usize\] =\s*\[([^\]]+)\];", src)
    require(ports, "missing dimension reductions")
    return [list(map(int, re.findall(r"(\d+)usize", row)))[:2] for row in reversed(ports)]


def check_compiled(circuit, stages, ports, slot, rows):
    """Independently descend from the two outputs in the prover artifact."""
    layers = circuit["layers"]
    require(len(layers) == len(stages), "compiled product depth")
    outputs = circuit["global_output_map"]["PermutationProduct"]
    require(len(outputs) == 2, "compiled memory ports")
    slots = {}
    order = {}
    by_level = [{} for _ in layers]
    for step, layer in enumerate(layers):
        require(layer["layer"] == step, "compiled layer index")
        order[step+1] = []
        for gate in layer["gates"] + layer["gates_with_external_connections"]:
            [(op, body)] = gate["enforced_relation"].items()
            if op == "EnforceSingleMaxQuadraticConstraint":
                continue
            dest = body["output"]
            for output in dest if isinstance(dest, list) else [dest]:
                loc = output["InnerLayer"]
                require(loc["layer"] == step+1, "compiled destination")
                order[step+1].append(loc["offset"])
            if op not in ("CopyInBaseField", "CopyInExtensionField", "InitialGrandProductFromCaches",
                          "TrivialProduct", "MaskIntoIdentityProduct", "InitsOrTeardownsInitialPair"):
                continue
            out = body["output"]["InnerLayer"]
            key = step + 1, out["offset"]
            require(out["layer"] == gate["output_layer"] == step + 1 and key not in slots,
                    "compiled output address")
            slots[key] = op, body

        # InnerLayer offsets can have gaps. Only the emitted destinations
        # receive claim coordinates, in their original order.
        require(order[step+1] == sorted(set(order[step+1])) and
                len(order[step+1]) == len(stages[-1-step][2]), f"compiled output order {slot} {step}")

    def operand(addr):
        if "BaseLayerMemory" in addr:
            return addr["BaseLayerMemory"]
        if "Cached" in addr:
            return stages[-1][0] + addr["Cached"]["offset"]
        return addr["InnerLayer"]["offset"]

    def descend(addr, level, label):
        if not level:
            if "BaseLayerMemory" in addr:
                require(addr == {"BaseLayerMemory": label} and label < circuit["memory_layout"]["total_width"],
                        "compiled mask column")
            else:
                idx = label - stages[-1][0]
                require(idx >= 0 and addr == {"Cached": {"layer": 0, "offset": idx}},
                        "compiled memory cache")
                key, rel = layers[0]["cached_relations"][idx]
                require(key == addr and list(rel) == ["MemoryTuple"], "compiled memory input")
            return 0
        require(addr == {"InnerLayer": {"layer": level, "offset": order[level][label]}}, "compiled output placement")
        loc = addr["InnerLayer"]["offset"]
        op, body = slots[level, loc]
        active = by_level[level-1]
        _, route, gates = stages[-level]
        tag, a, b = gates[label]
        if tag == 4:
            require(slot == 6 and level == 1 and op == "InitsOrTeardownsInitialPair"
                    and body["set_idxes"] == [a, a+1]
                    and body["setup"] == [{"VirtualSetup": "InitsAndTeardowns" + s}
                                         for s in ("Low", "High")], "compiled window address")
            v = 4*a
            data = {"Teardown": {"lhs_timestamp": [v+2, v+3], "lhs_value": [v, v+1],
                                 "rhs_timestamp": [v+6, v+7], "rhs_value": [v+4, v+5]}}
            require(body["timestamp_and_value"] == ("Init" if b else data), "compiled window side")
            active[loc] = (4, body["set_idxes"][0], int(body["timestamp_and_value"] == "Init"))
            return 1
        if tag == 1:
            require(op in ("CopyInBaseField", "CopyInExtensionField"), "compiled copy")
            active[loc] = (1, operand(body["input"]), 0)
            return 1 + descend(body["input"], level-1, route[a])
        if tag == 2:
            require(op in ("InitialGrandProductFromCaches", "TrivialProduct"), "compiled product")
            left, right = body["input"]
        else:
            require(tag == 3 and op == "MaskIntoIdentityProduct", "compiled mask")
            left, right = body["input"], body["mask"]
        active[loc] = (2 if op != "MaskIntoIdentityProduct" else 3, operand(left), operand(right))
        return 1 + descend(left, level-1, route[a]) + descend(right, level-1, route[b])

    count = sum(descend(addr, len(layers), pos) for addr, pos in zip(outputs, ports[-1], strict=True))


    rows.append([slot, *(a["InnerLayer"]["offset"] for a in outputs), len(layers)])
    for level in reversed(range(len(layers))):
        active = by_level[level]
        n = max(active) + 1
        d = max((max(a, b) + 1 for op, a, b in active.values() if op != 4), default=0)
        rows.append([level, d, n, *range(d),
                     *(v for j in range(n) for v in active.get(j, (0, 0, 0)))])
    return count



def app_products(pinned, dest):
    slots = runpy.run_path(str(ROOT / "main_slots.py"))
    profile = slots["profile"]
    families = (
        "add_sub_lui_auipc_mop", "jump_branch_slt", "shift_binop", "unsigned_mul_div",
        "mem_word_only", "mem_subword_only", "inits_and_teardowns", "blake2_with_extended_control",
        "keccak_theta_rho", "keccak_column_parity", "keccak_chi5",
    )
    rows, dispatch, compiled = [], [], []
    visits = 0
    for i, name in enumerate(families):
        folder = "verifier/src/generated/" + name + "/native140"
        src = pinned(folder + "/gkr.rs").decode()
        pinned(folder + "/constants.rs")
        root = TREE / folder
        _, _, _, stages = slots["family"](root, name)
        size = stages[0][1]
        details = []
        profile.main_schedule(root, size, details=details)
        check_frame(src, size)
        ports = product_ports(src, size)
        ordered = []
        rows.append([i, len(ports), *(n for row in ports for n in row), len(stages)])
        for step, part in zip(stages, details, strict=True):
            level, _, n, d, x, u, route, _, _, raw, _ = step
            gates = []
            for block in part[2]:
                if "const SIMPLE_GATES:" in block:
                    dispatch.append(profile.only(r"while _sg > 0(.*?^    \})$", block))
                    args = re.findall(r"SimpleGateType::(\w+),\s*\[([^\]]+)\]", block)
                    for (op, vs), (tag, terms) in zip(args, slots["gates"](block, d), strict=True):
                        a, b, _, _ = profile.vector(vs)
                        require(tag == op, "different simple gate")
                        code = {"Copy": 1, "Product": 2, "MaskToIdentity": 3}.get(op, 0)
                        gates.append((code, a, b))
                        gates.extend([(0, 0, 0)] * (len(terms)-1))
                elif "let mut lhs" in block:
                    require(i == 6 and level == 0 and d == 34 and x == 0 and route == list(range(d))
                            and src.count("let address_high_bits_shift: u32 = 10u32;") == 1,
                            "standalone placement")
                    gates.append(window_gate(block, len(gates)))
                else:
                    gates.append((0, 0, 0))
            require(len(gates) == len(raw) and n <= len(raw), "active slots")
            ordered.append((u, route[:d], gates[:n]))
            rows.append([level, d, n, *route[:d], *(v for gate in gates[:n] for v in gate)])
        folder = app_folders()[i]
        circuit = json.loads(pinned(f"circuit_defs/{folder}/generated/layout.json"))
        visits += check_compiled(circuit, ordered, ports, i, compiled)
    require(visits == 334, "compiled memory path length")
    (dest / "app_compiled.txt").write_text("".join(" ".join(map(str, row)) + "\n" for row in compiled))
    print("PASS 22 compiled product paths and 334 ordered gate visits")
    require(len(dispatch) == 60 and len(set(dispatch)) == 1, "application gate dispatch")
    (dest / "app_products.txt").write_text("".join(" ".join(map(str, row)) + "\n" for row in rows))
    print("PASS application gate routing", len(rows)-len(families), "layers", len(dispatch), "dispatch sites")


def extract(dest):
    pins = json.loads((ROOT / "source_hashes.json").read_text())

    def pinned(name):
        raw = (TREE / name).read_bytes()
        require(sha256(raw).hexdigest() == pins[name], "Source drift in " + name)
        return raw

    check_draws(pinned)
    app_layout(pinned, dest)
    check_forward(pinned)
    app_products(pinned, dest)
    ranges = spans()
    names = {p for groups in ranges.values() for p, _, _ in groups}
    names.add("prover/src/definitions/mod.rs")
    anchors = {key: "full_statement_verifier/src/native_sidecar/" + key + ".anchor"
               for key in ("unified", "blake")}
    names.update(anchors.values())
    data = {p: pinned(p) for p in names}
    for key, src in anchors.items():
        require(len(data[src]) == 65536 * 32, "incorrect anchor length " + key)
        (dest / (key + ".hex")).write_bytes(data[src].hex().encode("ascii"))
    lines = {name: raw.splitlines(keepends=True) for name, raw in data.items()
             if name not in anchors.values()}
    for name, parts in ranges.items():
        (dest / name).write_bytes(b"".join(
            line for path, start, end in parts for line in lines[path][start - 1:end]))
    later(dest, data)
    gates(dest, data)
    check_layout(data)


def check_standalone_tail(source, ordered):
    """Check the gate indices, two virtual columns and all six query geometries."""
    base = "verifier/src/generated/inits_and_teardowns/native140/"
    gkr = source(base + "gkr.rs")
    low = gkr.partition("unsafe fn layer_0_final_step_accumulator")[2].partition(
        "unsafe fn layer_1_compute_claim")[0]
    halves = re.split(r"let mut (?:lhs|rhs) = \{", low)[1:]
    require(len(halves) == 16, "standalone factor count")
    for j, half in enumerate(halves):
        bank = 6 - 2*(j//4) + j % 2
        mem = [4*bank + n for n in (2, 3, 0, 1)] if j % 4 < 2 else []
        indices = [int(x) for x in re.findall(r"evals.get_unchecked\((\d+)usize\)", half)]
        coeffs = [int(x) for x in re.findall(r"linearization_challenges\[(\d+)usize\]", half)]
        require(indices == [32, 33] + mem and coeffs == list(range(2 + len(mem))),
                f"standalone linearization {j}")
        ordered(half, f"standalone window {j}", "permutation_argument_additive_part",
                "from_reduced_raw_repr(268435454u32)",
                f"inits_and_teardowns_top_bits[{bank}usize] << address_high_bits_shift")
    pairs = re.findall(r"SimpleGateType::Product, \[(\d+)usize, (\d+)usize, 0usize, 0usize\]", gkr)
    require([(int(a), int(b)) for a, b in pairs] ==
            [(1, 3), (5, 7), (0, 2), (4, 6), (0, 1), (2, 3)], "standalone products")
    ordered(gkr, "virtual setup", "fn check_virtual_setup_inits_and_teardowns",
            "while wb < 2usize", "while k < 14usize", "pt.get_unchecked(k)",
            "while k < 24usize - 14usize", "pt.get_unchecked(14usize + k)",
            "low_eval != *state.prev_claims.get_unchecked(32usize)",
            "high_eval != *state.prev_claims.get_unchecked(33usize)",
            "let address_high_bits_shift: u32 = 10u32;")
    constants = source(base + "constants.rs")
    whir = source(base + "whir.rs")

    def array(text, key):
        rows = re.findall(r"const " + key + r": \[[^=]+\] = \[([^\]]+)\];", text)
        require(len(rows) == 1, "standalone array " + key)
        return [int(x) for x in re.findall(r"(\d+)(?:usize|u32)", rows[0])]

    def size(key):
        rows = re.findall(r"const " + key + r": usize = (\d+)usize;", whir)
        require(len(rows) == 1, "standalone size " + key)
        return int(rows[0])

    def all_rounds(key):
        return [size("INITIAL_"+key), *array(whir, "INTERNAL_"+key), size("FINAL_"+key)]

    bits = all_rounds("QUERY_INDEX_BITS")
    domains = all_rounds("RS_DOMAIN_LOG2")
    draws = all_rounds("DRAW_WORDS")
    cosets = [size("NUM_COSETS_LOG2"), *array(whir, "INTERNAL_NUM_COSETS_LOG2"),
              size("FINAL_NUM_COSETS_LOG2")]
    counts = array(constants, "WHIR_QUERIES")
    require(bits == [24, 20, 21, 18, 16, 14] and cosets == [1, 2, 8, 10, 12, 13] and
            domains == [25, 25, 26, 23, 20, 17] and counts == [328, 150, 38, 30, 25, 23],
            "standalone query shapes")
    require(array(constants, "WHIR_FOLD_STEPS") == [d-b for d, b in zip(domains, bits)] and
            array(constants, "WHIR_ORACLE_DEPTHS") == [b-4 for b in bits[1:]] and
            array(constants, "WHIR_NUM_OOD_SAMPLES") == [1]*5 and
            draws == [8*((32+b*n+255)//256) for b, n in zip(bits, counts)],
            "standalone folds, depth or query draws")
    ordered(whir, "standalone WHIR tail", "fn verify_initial_whir_round",
            "let mut multiproof_stack_0 = MerkleMultiproofStack::<20usize>::new();",
            "initial_transcript.memory_caps_slice()", "fn verify_internal_whir_round",
            "precompute_monomial_tensor(", "verify_merkle_multiproof_leaf::<I,",
            "verify_merkle_path::<I>(", "fn verify_final_whir_round",
            "ts.commit(&mut monomials_buf, FINAL_MONOMIALS_DATA_WORDS);",
            "read_and_verify_pow::<I>(ts, FINAL_POW_BITS, nd_source);",
            "if eval != *folded_values.get(q)", "if expected != claim")
    print("PASS standalone RAM factors, virtual columns and all six WHIR query shapes")


def check_standalone(source, ordered):
    """Pin the two-bank path separately from the larger unified verifier."""
    directory = "verifier/src/generated/inits_and_teardowns/native140/"
    entry = source("full_statement_verifier/src/imports/ethproofs_soundcalc/inits_and_teardowns.rs")
    ordered(entry, "standalone import", directory + 'mod.rs"', "pub use generated_gkr::verify;")
    ordered(source(directory + "mod.rs"), "standalone dispatch",
            "pub fn verify<", "verifier_common::verify_impl::<", "gkr::VerifierImplementation")
    ordered(source(directory + "constants.rs"), "standalone geometry",
            "GKR_ROUNDS: usize = 24usize;", "GKR_ADDRS: usize = 34usize;", "GKR_EVALS: usize = 32usize;",
            "INIT_AND_TEARDOWN_SETS: usize = 8usize;",
            "EXTERNAL_CHALLENGES_FLATTENED_SIZE: usize = EXT_DEGREE * (6usize + 1);",
            "CAP_SIZE: usize = 16usize;", "NUM_MEMORY_COMMITS: usize = 1usize;",
            "NUM_WITNESS_COMMITS: usize = 0usize;", "NUM_SETUP_COMMITS: usize = 0usize;",
            "LOOKUP_CHALLENGES_POW_BITS: u32 = 0u32;")
    body = source(directory + "gkr.rs").partition("pub(crate) fn verify_gkr<")[2]
    ordered(body, "standalone initialization",
            "read_and_verify_pow::<I>(ts, LOOKUP_CHALLENGES_POW_BITS, nd_source);",
            "draw_field_els_into_after_pow::<DRAW_BUF_CAPACITY>(ts, &mut init_challenges);",
            "let evals_data_words = 32usize * EXT_DEGREE;",
            "ts.commit(&mut evals_commit_buf, evals_data_words);",
            "all_challenges.set_len(5usize);", "evals_slice[0usize..16usize]",
            "evals_slice[16usize..32usize]")
    require(re.findall(r"const DIM_REDUCE_INDICES_(\d+): \[usize; 2usize\] = \[0usize, 1usize\];", body)
            == [str(i) for i in range(3, 23)], "standalone read and write order")
    pieces = body.split("let (final_claim, final_eq_prefactor) = ")
    require(len(pieces) == 24, "standalone sumcheck schedule")
    for i, block in zip(range(22, -1, -1), pieces[1:]):
        n = min(26 - i, 24)
        label = f"standalone layer {i}"
        first = (f"verify_sumcheck_rounds::<I, E, {n}usize, GKR_COMMIT_BUF>(",
                 f"state.prev_point.as_mut_slice(), {i}usize,")
        commit = "ts.commit(&mut eval_buf, data_words);"
        if i >= 3:
            ordered(block, label, *first, f"let mut fc_len = {n}usize;",
                    "let data_words = 2usize * 2 * EXT_DEGREE;",
                    "dim_reducing_final_step_accumulator(", f"&DIM_REDUCE_INDICES_{i},",
                    f"verify_final_step_check::<E>(f, final_eq_prefactor, final_claim, {i}usize)?;",
                    commit, "let r_last = *draw_buf.get(0);", "let next_batching = *draw_buf.get(1);",
                    "state.prev_point.set_unchecked(0, r_last);",
                    "state.prev_claims.push(dot_eq(e, eq2_arr));")
        else:
            outputs = [34, 8, 4][i]
            ordered(block, label, *first, f"const NUM_AT_POINT_EVALS: usize = {outputs}usize;",
                    f"layer_{i}_final_step_accumulator(",
                    f"verify_final_step_check::<E>(f[0], final_eq_prefactor, final_claim, {i}usize)?;",
                    commit, "let next_batching = draw_single_field_el(ts);")
    ordered(pieces[-1], "standalone handoff", "check_virtual_setup_inits_and_teardowns::<E>(&state)?;",
            "read_and_verify_pow::<I>(ts, BATCHED_PROXIMITY_POW_BITS, nd_source);")
    print("PASS standalone ordered two-bank schedule and proximity boundary")


def check_reduced_prefix(source, ordered):
    """The reduced machine reader has no caller-chosen commitment count."""
    names = ("add_sub_lui_auipc_mop", "jump_branch_slt", "shift_binop", "mem_word_only")
    ordered(source("full_statement_verifier/src/unrolled_circuit_params.rs"), "reduced order",
            "NUM_RECURSION_LAYER_CIRCUITS: usize = 4;",
            "pub fn unrolled_circuit_verifiers_for_recursion_layer",
            *(f"imports::{name}::verify::<I, E>" for name in names))
    ordered(source("verifier_common/src/lib.rs"), "reduced dispatch",
            "let (initial_transcript_values, mut ts) = make_initial_transcript::<",
            "let gkr_output = V::verify_gkr::<I, E>(", "V::verify_whir::<I, E>(")
    ordered(source("verifier_common/src/gkr/mod.rs"), "cap reads",
            "let initial_transcript_state = InitialGKRTranscript {",
            "setup_caps:", "nd_source.read_word()", "memory_caps:", "nd_source.read_word()",
            "witness_caps:", "nd_source.read_word()")
    for name in names:
        directory = f"verifier/src/generated/{name}/native140/"
        ordered(source(directory + "mod.rs"), name + " dispatch", "BabyBearExt6,",
                "{ constants::CAP_SIZE },", "{ constants::NUM_MEMORY_COMMITS },",
                "{ constants::NUM_WITNESS_COMMITS },", "{ constants::NUM_SETUP_COMMITS },",
                "gkr::VerifierImplementation,")
        ordered(source(directory + "constants.rs"), name + " prefix",
                "GKR_EVALS: usize = 128usize;", "INIT_AND_TEARDOWN_SETS: usize = 0usize;",
                "CAP_SIZE: usize = 16usize;", "NUM_MEMORY_COMMITS: usize = 1usize;",
                "NUM_WITNESS_COMMITS: usize = 1usize;", "NUM_SETUP_COMMITS: usize = 1usize;")
        ordered(source(directory + "gkr.rs"), name + " evaluation read",
                "read_and_verify_pow::<I>(ts, LOOKUP_CHALLENGES_POW_BITS, nd_source);",
                "let evals_data_words = 128usize * EXT_DEGREE;", "while i < evals_data_words",
                "read_reduced_field_el::<I>(nd_source)", "ts.commit(&mut evals_commit_buf, evals_data_words);")
    lean = " ".join((ROOT / "proofs/NativeWorkReducedRead.lean").read_text().split())
    ordered(lean, "reduced machine prefix", "def machine (v : Code)",
            "readN 128 fun setup", "readN 128 fun mem", "readN 128 fun witness", "readN 2 fun nonce",
            "readFields 768 fun xs", "v.continuation k", "theorem machine_offsets",
            "(stream enc es).take 1154 = b.reads", "(stream enc es).drop 1154 = stream enc tail",
            "def step (v : Code)", *(f".{name} (cap g {i})" for i, name in enumerate(names)))
    print("PASS four ordered reduced machines and their 1154-word input prefixes")


def check_draws(pinned):
    """Ordered source sites for DrawLayout. This checks syntax, not Rust execution or randomness."""
    def source(name):
        return " ".join(re.sub(r"//[^\n]*", "", pinned(name).decode()).split())

    def ordered(text, label, *sites):
        for site in sites:
            _, found, text = text.partition(site)
            require(found, f"{label} missing or reordered {site}")

    check_reduced_prefix(source, ordered)
    check_standalone(source, ordered)
    check_standalone_tail(source, ordered)
    check_cpu_pipeline(source, ordered)
    check_registrations(source, ordered)
    check_deliveries(source, ordered)
    check_search(source, ordered)
    ordered(source("transcript/src/pow/audit/packets.rs"), "physical verifier window",
            "pub fn verifier_suffix", "self.check_verifier_work(reads)?;",
            "Finish(_)", "Verified(_, _)", "end.checked_sub(*first) != Some(68)",
            "narrow(self.log.events.len())?", "narrow(*first)?", "narrow(*end)?",
            "in &self.log.events[*first..]", "out.extend(seed.0);",
            "out.extend([*nonce as u32, (*nonce >> 32) as u32, *bits]);",
            ".checked_sub(136)", "self.observations[offset..].as_chunks::<2>().0",
            "narrow(*id)?, narrow(*event)?", "out.extend_from_slice(words);",
            "pub fn start_rows", ".starts .iter() .enumerate()", "row[0] = narrow(i)?;",
            "row[1..9].copy_from_slice(&s.seed.0);", "row[9] = s.bits;",
            "row[10] = narrow(s.workers)?;", "s.verification.ok_or(InvalidChain)?",
            "s.report.ok_or(InvalidChain)?")
    ordered(source("cpu_execution_prover/src/jobs/baby_bear/memory.rs"), "memory origin",
            "let _origin =", "UnrolledCircuitType::Unified) => Some(Family::Unified)",
            "DelegationCircuitType::Blake2WithCompression)", "Some(Family::Blake2WithCompression)",
            "bind(family.map(|family| Job {", "batch: batch_id,", "sequence: sequence_id,",
            "let flat_cap = match circuit_type", "commit_memory_tree_for_unified_circuits::<",
            "DelegationCircuitType::Blake2WithCompression", "commit_delegation::<Blake2sRoundFunctionAbiDescription",
            "fn commit_delegation<", "commit_memory_tree_for_delegation_circuit::<")
    memory = source("circuit_defs/trace_and_split/src/lib.rs")
    for scope, family in [("unified_circuits", "Unified"), ("delegation_circuit", "Blake2WithCompression")]:
        body = memory.split("pub fn commit_memory_tree_for_" + scope + "<", 1)[1].partition("pub fn ")[0]
        ordered(body, family + " memory columns", "let mem_inputs: Vec<_> = memory_trace",
                ".column_major_trace", "let pending = memory_export::columns(",
                "memory_export::Family::" + family, "witness_chunk.len(), trace_len, &mem_inputs,",
                "let mem = commit_trace_part_for_config", "backend, &mem_inputs,",
                "let cap = mem.get_cap();", "log.finish(&cap.cap);")
    ordered(source("circuit_defs/trace_and_split/src/memory_export.rs"), "memory frame",
            "pub fn write_record(", "Family::Unified => (128, 38)",
            "Family::Blake2WithCompression => (1991, 225)", "self.active_rows > self.rows",
            "data.len() == 4 * CHUNK_ROWS * width", "cap.len() == 16",
            "self.job.batch as u32", "narrow(self.job.sequence)?", "narrow(self.occurrence)?",
            "narrow(self.active_rows)?", "narrow(self.rows)?", "narrow(width)?",
            "narrow(start)?", "out.write_all(data)", "for word in cap.iter().flatten()")
    ordered(source("transcript/src/pow/audit/packets.rs"), "CPU worker records",
            "pub fn write_records(", "for event in &self.log.events",
            "put(events, &[0])?", "put(events, &seed.0)?", "events.write_all(&nonce.to_le_bytes())?",
            "put(events, &[*bits])?", "put(events, &[1])?", "report.winner.to_le_bytes()",
            "report.prefixes.iter().zip(&report.passing_nonces)", "u32::from(pass.is_some())",
            "for obs in &self.observations", "&[0, narrow(start)?]", "&[1, narrow(start)?, narrow(worker)?]",
            "&[2, narrow(start)?, narrow(worker)?]", "&[3, narrow(start)?]", "put(observations, &packet)",
            "Observation::Complete(ticket)", "u64::try_from(ticket)", "&[5, narrow(event)?]",
            "&[6, narrow(event)?]", "put(observations, &words)")
    ordered(source("circuit_defs/trace_and_split/src/memory_export.rs"), "memory retention",
            "pub const CHUNK_ROWS: usize = 4096;", "let result = run();", "Arc::try_unwrap(log)",
            "state.completed.into_inner() != count", "if count == 0", "JOB.replace(self.previous.take())",
            "fn bind(", "Dispatch::Pending(j, state)", "fn finish(", "Part::Cap(cap)", "fn columns<",
            "Dispatch::Issued(state)", "state.failed.store(true, Relaxed);", "let occurrence =",
            "job.family != family", "c.len() != rows", "for start in (0..rows).step_by(CHUNK_ROWS)",
            "for col in columns", "word.as_u32_raw_repr().to_le_bytes()", "Part::Cells")

    # The lookup path also consumes the nonce and skips word zero for zero work bits.
    shapes = json.loads((ROOT / "inputs.json").read_text())["component_shapes"]
    require(len(shapes) == 16, "FF09 family count")
    check_geometry(pinned, source, ordered, shapes)
    for name in shapes:
        folder = f"verifier/src/generated/{name}/native140/"
        gkr = source(folder + "gkr.rs")
        require(gkr.count("LOOKUP_CHALLENGES_POW_BITS") == 1 and
                "let mut init_challenges = [BabyBearExt6::ZERO; 2]; "
                "read_and_verify_pow::<I>(ts, LOOKUP_CHALLENGES_POW_BITS, nd_source); "
                "draw_field_els_into_after_pow::<DRAW_BUF_CAPACITY>(ts, &mut init_challenges); "
                "let [lookup_alpha, lookup_additive_challenge] = init_challenges;" in gkr,
                "lookup draw order " + name)
    ordered(source("verifier_common/src/whir/mod.rs"), "lookup nonce", "fn read_and_verify_pow",
            "let lo = nd_source.read_word(); let hi = nd_source.read_word(); "
            "let nonce = (lo as u64) | ((hi as u64) << 32); "
            "Blake2sTranscript::verify_pow_using_hasher(&mut ts.hasher, &mut ts.seed, nonce, pow_bits);")
    ordered(source(COMMON), "lookup lanes",
            "EXT_DEGREE: usize = <BabyBearExt6 as FieldExtension<BabyBearField>>::DEGREE;",
            "fn draw_field_els_into_after_pow", "draw_field_els_into_uninit_after_pow::<BUF_CAP>(ts, dst);",
            "fn draw_field_els_into_uninit_after_pow", "let n = dst.len();",
            "let padded = (n * EXT_DEGREE + 1).next_multiple_of(BLAKE2S_DIGEST_SIZE_U32_WORDS);",
            "ts.draw_raw_into_uninit(&mut words.spare_capacity_mut()[..padded]);",
            "while i < n { let base = 1 + i * EXT_DEGREE;", "words.as_slice().as_ptr().add(base)",
            "dst.get_unchecked_mut(i).write(ext_from_raw_words::< BabyBearField, BabyBearExt6, EXT_DEGREE, >(raw))")

    # The two statement readers use the same memory draw. Only the positive-work branch skips a word.
    ordered(source("verifier_common/src/lib.rs"), "memory work and hash mode",
            "if matches!(level, ::prover::definitions::SecurityLevel::Sec152) { return 19; }",
            "MEMORY_DELEGATION_POW_BITS: usize = "
            "memory_delegation_pow_bits(::prover::definitions::SecurityLevel::Sec152);",
            "pub use ::prover::definitions::{BlakeMode, GKRExternalChallenges, USE_REDUCED_BLAKE2_ROUNDS};")
    ordered(source("full_statement_verifier/src/lib.rs"), "statement work",
            "pub use verifier_common::MEMORY_DELEGATION_POW_BITS;")
    for file, ts, nd, expected in (("unified_circuit_statement", "$transcript", "$nd", "$challenges"),
                                  ("unrolled_proof_statement", "transcript", "nd_source", "external_challenges")):
        statement = source(f"full_statement_verifier/src/{file}.rs")
        ordered(statement, file, f"read_external_challenges::<BabyBearField, BabyBearExt6, I>({nd})",
                f"let memory_seed = {ts}.finalize_reset(); let pow_challenge_low = {nd}.read_word(); "
                f"let pow_challenge_high = {nd}.read_word(); "
                "let pow_challenge = (pow_challenge_high as u64) << 32 | (pow_challenge_low as u64); "
                "let expected_challenges = GKRExternalChallenges::draw_from_blake_transcript_seed( "
                "memory_seed, MEMORY_DELEGATION_POW_BITS, pow_challenge, ); "
                f"assert_eq!(expected_challenges, {expected});")
    ordered(source("common_constants/src/timestamps.rs"), "memory timestamps",
            "NUM_TIMESTAMP_COLUMNS_FOR_RAM: usize = 2;")
    fields = [f"{key}_{half}" for key in ("ADDRESS", "TIMESTAMP", "VALUE") for half in ("LOW", "HIGH")]
    ordered(source("cs/src/definitions/constants.rs"), "memory width and order", "REGISTER_SIZE: usize = 2;",
            "NUM_PERMUTATION_ARGUMENT_KEY_PARTS: usize = "
            "1 + REGISTER_SIZE + NUM_TIMESTAMP_COLUMNS_FOR_RAM + REGISTER_SIZE;",
            "NUM_PERMUTATION_ARGUMENT_LINEARIZATION_CHALLENGES: usize = NUM_PERMUTATION_ARGUMENT_KEY_PARTS - 1;",
            *(f"PERMUTATION_ARGUMENT_CHALLENGE_POWERS_{key}_IDX: usize = {i};" for i, key in enumerate(fields)))
    lane = ('for i in 0..E::DEGREE { placeholder[i] = '
            'F::from_raw_repr_with_reduction(it.next().expect("transcript word")); }')
    ordered(source("prover/src/definitions/mod.rs"), "memory lanes", "fn draw_from_blake_transcript_seed",
            "if pow_bits > 0 { Blake2sTranscript::<USE_REDUCED_BLAKE2_ROUNDS>::verify_pow_using_hasher(",
            "&mut hasher, &mut seed, pow_challenge, pow_bits as u32, );",
            "TranscriptState::<USE_REDUCED_BLAKE2_ROUNDS>::from_hasher_and_seed( hasher, seed, );",
            'let mut it = transcript_state.iterator(); if pow_bits > 0 { let _ = it.next().expect("PoW word"); }',
            "NUM_PERMUTATION_ARGUMENT_LINEARIZATION_CHALLENGES] = core::array::from_fn(|_| {",
            lane, "E::from_coeffs_ref(&placeholder)", "let permutation_argument_additive_part: E = {",
            lane, "E::from_coeffs(placeholder)")

    # Both consumers take seed[0..8] first, then hash the preceding eight words.
    ordered(source("blake2s_u32/src/lib.rs"), "digest width", "BLAKE2S_DIGEST_SIZE_U32_WORDS: usize = 8;")
    transcript = source("transcript/src/blake2s.rs")
    ordered(transcript, "full-round draw interval", "unsafe fn draw_randomness_inner(",
            '#[cfg(feature = "pow_audit")] crate::pow::audit::advances::begin::<REDUCED_ROUNDS>(*seed);',
            "hasher.reset();", "seed.0.as_ptr()", "hasher.spec_run_single_round_into_destination",
            "hasher.run_round_function::<REDUCED_ROUNDS>(BLAKE2S_DIGEST_SIZE_U32_WORDS, true);",
            "seed.0 = hasher.read_state_for_output();",
            '#[cfg(feature = "pow_audit")] crate::pow::audit::advances::end::<REDUCED_ROUNDS>(*seed);')
    ordered(source("transcript/src/pow/audit/advances.rs"), "worker offsets at both endpoints",
            "fn begin<const REDUCED: bool>", "if REDUCED", "ACTIVE.lock()",
            "u32::try_from(rec.observations.len())", "draws.owner != std::thread::current().id()",
            "draws.rows.len() >= draws.limit", "draws.pending.is_some()", "log.truncated = true;",
            "draws.pending = Some((tick, seed));",
            "fn end<const REDUCED: bool>", "if REDUCED", "ACTIVE.lock()", "draws.pending.take()",
            "draws.owner != std::thread::current().id()", "tick as usize != rec.observations.len()",
            "log.truncated = true;", "row[0] = tick;", "row[1..9].copy_from_slice(&key.0);",
            "row[9..].copy_from_slice(&seed.0);", "draws.rows.push(row);",
            "pub fn capture_advances", "capture_probes(max_events, max_probes, || {",
            "owner: std::thread::current().id()", "let result = run();",
            "log.truncated |= draws.pending.is_some();")
    ordered(source("cpu_execution_prover/src/jobs/baby_bear/standalone_replay.rs"),
            "registered prover advances precede separate verifier replay",
            "audit::capture_advances(256, 1 << 25, 1 << 16, || {",
            "prove_configured_with_gkr_with_storage_and_backend::<",
            'save(dir.join("advances.le32"), advances.as_flattened());',
            "probes.write_records(", "let replay = check(&v, &tape, Some(&probes));")
    ordered(transcript, "work digest", "POW_NONCE_SIZE_U32_WORDS: usize = 2;",
            "POW_PREIMAGE_SIZE_U32_WORDS: usize = BLAKE2S_DIGEST_SIZE_U32_WORDS + POW_NONCE_SIZE_U32_WORDS;",
            "fn pow_threshold", "u32::MAX.checked_shr(pow_bits).unwrap_or(0)", "fn verify_pow(",
            "Self::verify_pow_using_hasher(&mut hasher, seed, nonce, pow_bits);",
            "fn verify_pow_using_hasher", "assert!(pow_bits <= 32);",
            "seed.0.as_ptr().cast::<u32>(),", "BLAKE2S_DIGEST_SIZE_U32_WORDS, );",
            "hasher.input_buffer[8] = nonce as u32; hasher.input_buffer[9] = (nonce >> 32) as u32;",
            '#[cfg(feature = "pow_audit")] { event = crate::pow::audit::verification::<REDUCED_ROUNDS>(pow_bits, seed, nonce); }',
            "hasher.run_round_function::<REDUCED_ROUNDS>(POW_PREIMAGE_SIZE_U32_WORDS, true);",
            '#[cfg(feature = "pow_audit")] if let Some(index) = event { '
            'crate::pow::audit::digest(index, hasher.read_state_for_output()); }',
            '#[cfg(feature = "pow_audit")] observe::<REDUCED_ROUNDS>(|| Read::Verify { '
            'seed: seed.0, nonce, bits: pow_bits, digest: hasher.read_state_for_output(), });',
            "hasher.state[0] <= Self::pow_threshold(pow_bits)", "*seed = Seed(hasher.read_state_for_output());")
    copy = "seed.0.as_ptr().cast::<u32>(), dst_ptr, BLAKE2S_DIGEST_SIZE_U32_WORDS, );"
    ordered(transcript, "digest chain", "fn draw_randomness_into_uninit_using_hasher",
            "let num_rounds = dst.len() / BLAKE2S_DIGEST_SIZE_U32_WORDS;",
            '#[cfg(feature = "pow_audit")] observe::<REDUCED_ROUNDS>(|| Read::Raw { '
            'block: 0, count: num_rounds, words: seed.0, });', copy,
            "for _block in 1..(num_rounds as u32) { Self::draw_randomness_inner(hasher, seed);",
            '#[cfg(feature = "pow_audit")] observe::<REDUCED_ROUNDS>(|| Read::Raw { '
            'block: _block as usize, count: num_rounds, words: seed.0, });', copy,
            "fn draw_randomness_inner", "seed.0.as_ptr().cast::<u32>(), buffer_ptr, BLAKE2S_DIGEST_SIZE_U32_WORDS, );",
            "spec_run_single_round_into_destination::<REDUCED_ROUNDS>( BLAKE2S_DIGEST_SIZE_U32_WORDS, &mut seed.0",
            "run_round_function::<REDUCED_ROUNDS>(BLAKE2S_DIGEST_SIZE_U32_WORDS, true);",
            "seed.0 = hasher.read_state_for_output();", "fn draw_raw_into_uninit",
            "draw_randomness_into_uninit_using_hasher( &mut self.hasher, &mut self.seed, dst, );",
            "fn iterator", "buffer_offset: 0,", "fn next(",
            "if self.buffer_offset == BLAKE2S_DIGEST_SIZE_U32_WORDS { self.buffer_offset = 0;",
            "draw_randomness_inner( &mut self.state.hasher, &mut self.state.seed, );",
            "let word = *self.state.seed.0.get_unchecked(self.buffer_offset);",
            '#[cfg(feature = "pow_audit")] observe::<REDUCED_ROUNDS>(|| Read::Next { '
            'offset: self.buffer_offset, words: self.state.seed.0, });',
            "self.buffer_offset += 1; Some(word)")
    ordered(source("transcript/src/blake2s.rs"), "same-call seed and commitment steps",
            "pub fn advance(&mut self)", "let old = self.seed;",
            "advance_seed_using_hasher(", "step::<REDUCED_ROUNDS>(2, &old.0, &self.seed.0);",
            "pub fn draw_digest(&self)", "step::<REDUCED_ROUNDS>(1, &self.seed.0, &[]);",
            "&self.seed.0", "let written = unsafe { self.inner.assume_init_prefix(padded) };",
            "step::<REDUCED_ROUNDS>(0, &seed.0, &initialized[..total]);",
            "commit_with_seed_using_hasher_and_aligned_buffer(")
    ordered(source("transcript/src/pow/audit/reader.rs"), "ordered step recording",
            "fn step<const REDUCED: bool>", "if REDUCED { return; }",
            "if *reader.owner.get_or_insert(id) != id", "Some(CaptureError::Busy)",
            "u32::try_from(reader.data.len())", "u32::try_from(data.len())",
            "limit.saturating_sub(out.len())", "Some(CaptureError::Truncated)",
            "out.extend([tag, prior, len]);", "out.extend_from_slice(seed);",
            "out.extend_from_slice(data);", "pub fn capture_transcript",
            "record(limit, Some(max_words), run)")
    ordered(source("transcript/src/pow/audit/reader.rs"), "native verifier recorder",
            "fn observe<const REDUCED: bool>", "if REDUCED { return; }",
            "if *reader.owner.get_or_insert(id) != id", "Some(CaptureError::Busy)",
            "reader.data.len() >= reader.limit", "Some(CaptureError::Truncated)",
            "reader.data.push(make());", "pub fn capture_reader", "let _reset = Reset;",
            "let result = run();", "if let Some(error) = reader.error", "return Err(error);")
    ordered(source("transcript/src/pow/audit/reader.rs"), "native read stream",
            "pub fn encode_reader(",
            "put(&[0]);", "put(&seed);", "put(&[nonce as u32, (nonce >> 32) as u32, bits]);",
            "put(&digest);", "put(&[1, narrow(block)?, narrow(count)?]);", "put(&words);",
            "put(&[2, narrow(offset)?]);", "put(&words);")
    ordered(source("prover_pipeline/examples/ff09_reader.rs"), "paired read stream",
            "native_sidecar::verify(&wire)",
            "native_verify_unified_in_mode(", "a != b || ac != bc || b.is_empty() || bc.words().is_empty()", "encode_reader(&b)?;")

    ordered(source("verifier_common/src/structs.rs"), "lookup hash mode and conversion",
            "type Blake2sTranscript = crate::transcript::Blake2sTranscript<USE_REDUCED_BLAKE2_ROUNDS>;",
            "type TranscriptState = crate::transcript::TranscriptState<USE_REDUCED_BLAKE2_ROUNDS>;",
            "fn ext_from_raw_words",
            "assert_eq!(N, E::DEGREE);", "while i < E::DEGREE { dst.get_unchecked_mut(i)",
            ".write(F::from_raw_repr_with_reduction(words[i])); i += 1;", "E::from_coeffs(coeffs.assume_init())")
    subtract = "if c >= Self::ORDER { c -= Self::ORDER; } "
    ordered(source("field/src/baby_bear/base.rs"), "raw reduction", "ORDER: u32 = 0x78000001;",
            "fn from_raw_repr_with_reduction", "let mut c = value; " + subtract * 2 + "Self(c)")
    pairs = [f"c{i}: BabyBearExt2 {{ c0: coeffs[{2*i}], c1: coeffs[{2*i+1}], }}" for i in range(3)]
    ordered(source("field/src/baby_bear/ext6.rs"), "Ext6 coefficient order",
            "impl FieldExtension<BabyBearField> for BabyBearExt6 { const DEGREE: usize = 6;",
            "fn from_coeffs(", ", ".join(pairs), "fn from_coeffs_ref(",
            "<Self as FieldExtension<BabyBearField>>::from_coeffs(*coeffs)")
    print("PASS 16 lookup draws, both memory readers, nonce and work checks, digest chain and Ext6 lane order")


def check_app_layouts(pinned, source, ordered, factors, base, delegations):
    """Compare the registered Unrolled model with generated layouts and verifier constants."""
    app = (ROOT / "proofs/NativeWorkAppCommitment.lean").read_text()
    replay = (ROOT / "proofs/NativeWorkAppReplay.lean").read_text()
    kinds = base + ["inits_and_teardowns"] + [delegations[i] for i in (1991, 1996, 1997, 1998)]
    slots = re.findall(r"⟨\.(\w+),false⟩", replay.split("def layout :", 1)[1].split("variable (d :", 1)[0])
    require(slots == kinds, "Unrolled memory layout order")
    tags = [1, 2, 3, 4, 16, 17]
    ordered(" ".join(app.split()), "Unrolled owner identifiers",
            "def machines : Words := [1,2,3,4,16,17]", "def others : Words := [1996,1997,1998]",
            "[4,1991,1,8]", "sectionWords machines x.main", "tagged 255 x.init",
            "tagged 1991", "sectionWords others x.rest")
    family_ids = source("common_constants/src/circuit_families.rs")
    machines = ["add_sub_lui_auipc_mop", "jump_branch_slt", "shift_binary", "mul_div_unsigned",
                "load_store_word_only", "load_store_subword_only"]
    for machine, tag in zip(machines, tags, strict=True):
        symbol = machine.removesuffix("_unsigned").upper()
        require(f"const {symbol}_CIRCUIT_FAMILY_IDX: u8 = {tag};" in family_ids,
                "machine tag " + machine)
    ordered(source("common_constants/src/lib.rs"), "CSR base",
            "NON_DETERMINISM_CSR: u32 = 0x7c0;")
    for symbol, code in zip(["BLAKE2S_DELEGATION", "KECCAK_THETA_RHO", "KECCAK_COLUMN_PARITY",
                             "KECCAK_CHI5"], [1991, 1996, 1997, 1998], strict=True):
        path = "blake2s_with_control" if code == 1991 else "keccak_f1600"
        ordered(source(f"common_constants/src/delegation_types/{path}.rs"), "delegation tag " + symbol,
                f"{symbol}_CSR_REGISTER: u32 = super::super::NON_DETERMINISM_CSR + {code - 0x7c0};")
    ordered(source("prover/src/gkr/prover_config/pow_bits.rs"), "memory packing",
            "fn physically_committed_polys(", "let pack = 1usize << pack_log2;",
            "num_memory_columns.div_ceil(pack)")
    files = ["unrolled_circuits/" + n for n in machines + ["inits_and_teardowns"]]
    files += ["blake2_with_compression", "keccak_theta_rho", "keccak_column_parity", "keccak_chi5"]
    widths = []
    selectors = []
    total = 33
    for name, folder in zip(kinds, files, strict=True):
        data = json.loads(pinned(f"circuit_defs/{folder}/generated/layout.json"))
        layout = data["memory_layout"]
        steps = data["trace_len"]
        width = layout["total_width"]
        widths.append(width)
        ram = len(layout["ram_access_sets"])
        sets = len(layout["teardown_sets"])
        standalone = name == "inits_and_teardowns"
        require((ram == 0 and sets == 8) if standalone else (ram > 0 and sets == 0),
                "standalone windows " + name)
        log, arity = factors[name]
        require(steps == 1 << log and arity == (0 if standalone else ram + 1),
                "physical factor count " + name)
        states = [layout[k] for k in ("machine_state", "delegation_state") if layout[k] is not None]
        if standalone:
            def pair(n):
                return [{"BaseLayerMemory": n}, {"BaseLayerMemory": n+1}]

            require(not states and layout["teardown_sets"] == [[pair(4*w+2), pair(4*w)] for w in range(8)],
                    "teardown columns " + name)
            selectors.append(0xffffffff)
        else:
            state = layout["machine_state" if name in base else "delegation_state"]
            require(len(states) == 1 and state and 0 <= state["execute"] < width,
                    "execute column " + name)
            selectors.append(state["execute"])
        total += (arity + sets) * steps
        constants = source(f"verifier/src/generated/{name}/native140/constants.rs")
        ordered(constants, "memory commitment " + name, "CAP_SIZE: usize = 16usize;",
                "NUM_MEMORY_COMMITS: usize = 1usize;")
        packing = re.findall(r"const PACK_LOG2: usize = (\d+)usize;", constants)
        require(packing == (["2"] if folder == "blake2_with_compression" else []),
                "memory packing factor " + name)
        if packing:
            require(f"PACKED_CLAIM_SET_LENS: [usize; 3] = [{width}usize," in constants,
                    "unpacked claim width " + name)
        pack = 1 << int(packing[0]) if packing else 1
        cols = re.findall(r"const ORACLE_NUM_COLS: \[usize; \d+usize\] = \[(\d+)usize", constants)
        require(cols == [str((width + pack - 1) // pack)], "memory oracle width " + name)
    witness = " ".join((ROOT / "proofs/NativeWorkAppWitness.lean").read_text().split())
    keys = tags + [255, 1991, 1996, 1997, 1998]
    masks = " ".join((ROOT / "proofs/NativeWorkAppMasks.lean").read_text().split())
    ordered(masks, "execute columns",
            "def selector : Slot → Nat := ![" + ",".join(map(str, selectors)) + "]")
    ordered(witness, "full witness geometry",
            "def tag : Index → Word := ![" + ",".join(map(str, keys)) + "]",
            "def width : Index → Nat := ![" + ",".join(map(str, widths)) + "]")
    jobs = "cpu_execution_prover/src/jobs/baby_bear/"
    guard = '#[cfg(all(test, feature = "delivery-test"))]'
    ordered(source(jobs + "mod.rs"), "witness test module",
            guard + " mod app_columns;", guard + " mod full_replay;")
    ordered(source(jobs + "app_columns.rs"), "private column replay",
            'std::env::var_os("FF09_COLUMN_OUTPUT")', 'File::create_new(dir.join("complete"))',
            "fn prefix(", "used <= column.len()", "column[..used].iter().all(|x| x.0 == ONE)",
            "column[used..].iter().all(|x| x.0 == 0)", "fn emit(", "fn agrees(",
            "for x in &column[start..start + BLOCK]", "if v >= P || v != x.0",
            "if constant && word == LITERAL", "r.read(&mut [0]).unwrap() == 0", "fn save(",
            "prefix(columns[i], n)", "assert_eq!(tops.len(), 8)", "header.extend(shape);",
            "header.extend([selector, active])", "header.extend(cap.as_flattened())",
            "header.extend(tops)", "emit(&mut out, columns);", "agrees(&mut input, columns)")
    ordered(source(jobs + "memory.rs"), "full witness from the same memory job",
            guard + " let comparison = super::full_replay::start(batch_id, circuit_type, sequence_id, &precomputations);",
            "let flat_cap = match circuit_type",
            "let merkle_tree_caps = split_memory_cap(&flat_cap, config.lde_factor(), config.cap_size);",
            guard + " if let Some(guard) = comparison {",
            "let witness = super::proof::build_witness( &precomputations, circuit_type, "
            "inits_and_teardowns.as_ref(), tracing_data.as_ref(), worker, );",
            "super::full_replay::check( &precomputations, (circuit_type, guard), sequence_id, profile, "
            "witness, &merkle_tree_caps, worker, ); } MemoryCommitmentResult {")
    diagnostic = source(jobs + "full_replay.rs")
    ordered(diagnostic, "witness replay", f"const ORDER: [u32; 11] = {keys};",
            "let (w, tops) = witness; (w.column_major_memory_trace, tops)",
            "let mut replay = BabyBearJobs::default();",
            "let inputs: Vec<_> = columns.iter().map(|c| &c[..]).collect();",
            "(tag == 1991).then(|| super::recommit::compare_file(", "let used = guard.used();",
            "let checked = guard.compare(job, &inputs);",
            "let mem = commit_trace_part_for_config::<BF, EF, DefaultTreeConstructor, _>(",
            "&replay.backend, &inputs,", "let flat = mem.get_cap().cap;",
            "assert!(flat.as_flattened() == expected);", "assert!(equal(&flat, caps, lde));",
            "let mask = match (&layout.machine_state, &layout.delegation_state)",
            "(Some(m), None) => Some(m.execute)", "(None, Some(d)) => Some(d.execute)",
            "(None, None) if tag == 255 => None",
            "super::app_columns::save(shape, mask, used, &inputs, &flat, &tops);",
            "assert!(locked.as_mut().unwrap().insert(tag, entry).is_none());",
            "fn all_commitments()", "super::app_columns::start();", "let result = prover.commit_memory(",
            "let words = owner(&result, &entries);", ".eq(words.iter().copied())",
            "File::create_new(output)", "for id in ORDER",
            "entry.shape.iter().chain(entry.flat.as_flattened())", "for word in words",
            "out.sync_all()", "super::app_columns::finish();")
    require(".external_challenges(" not in diagnostic and ".prove(" not in diagnostic,
            "witness replay must stop before the search and proof")
    split = "circuit_defs/trace_and_split/"
    hook = '#[cfg(feature = "cell-replay")]'
    require('"trace_and_split/cell-replay"' in source("cpu_execution_prover/Cargo.toml"),
            "cell replay test feature")
    code = source(split + "src/lib.rs")
    ordered(code, "memory replay feature", hook + " pub mod cell_replay;")
    for name, origin in [("unrolled_nonmem_circuits", "NonMemory"),
                         ("unrolled_mem_circuits", "Memory"),
                         ("inits_and_teardowns", "Standalone"),
                         ("delegation_circuit", "Delegation(u32::from(D::DELEGATION_TYPE))")]:
        body = code.partition("pub fn commit_memory_tree_for_" + name + "<")[2].partition("pub fn ")[0]
        require(body.count("cell_replay::observe(") == 1, "memory callback count " + name)
        ordered(body, "memory-only input " + name, "let mem_inputs: Vec<_> =", hook,
                "cell_replay::observe(", "cell_replay::Origin::" + origin, "&mem_inputs",
                "None" if origin == "Standalone" else "Some(witness_chunk.len())",
                "let mem = commit_trace_part_for_config::<", "backend, &mem_inputs,")
    ordered(source(split + "src/cell_replay.rs"), "column comparison",
            "pub fn used(&self)", "Rc::ptr_eq(&self.0, &slot.token) && slot.words.is_some()", "slot.used",
            "let slot = SLOT.take()", "Rc::ptr_eq(&self.0, &slot.token) && slot.job == job",
            "assert_eq!(columns.len(), job.width);", "assert_eq!(original.len(), job.width);",
            "original.iter().zip(columns).enumerate()", "assert_eq!(left.len(), job.rows);",
            "assert_eq!(right.len(), job.rows);", "first_difference(left, right)",
            "checked += left.len() as u64;", "fn first_difference", "assert_eq!(words.len(), values.len());",
            ".zip(values)", ".position(|(a, b)| *a != b.as_u32_raw_repr())",
            "fn observe", "slot.words.is_none()", "assert_eq!(slot.job.origin(), origin);",
            "assert_eq!(used.is_none(), origin == Origin::Standalone);",
            "assert!(used.is_none_or(|n| n <= slot.job.rows));", "slot.used = used;",
            "assert_eq!(c.len(), slot.job.rows);", "c.iter().map(|v| v.as_u32_raw_repr()).collect()")
    ordered(source(jobs + "recommit.rs"), "original 1991 columns", "fn compare_file(",
            "for k in 0..ROWS / HEIGHT", "chunk(&mut file, &mut buf, k * HEIGHT);",
            "let col = i / HEIGHT;", "let row = k * HEIGHT + i % HEIGHT;",
            "word < 2_013_265_921 && columns[col][row].0 == word",
            "let cap = read::<128>(&mut file);", "assert_eq!(file.read(&mut [0]).unwrap(), 0);")
    require(f"theorem row_limit : rows (trace11 d) ≤ {total} :=" in replay,
            "Unrolled memory row bound")
    print("PASS 11 Unrolled layouts, tags, memory oracle widths and", total, "positions per side")


def check_geometry(pinned, source, ordered, shapes):
    """Compare the standard verifier's dimensions with the Lean position inventory."""
    proofs = ROOT / "proofs"
    lean = " ".join((proofs / "NativeWorkGeometry.lean").read_text().split())
    lean_widths = dict(re.findall(r"\| \.ff09, \.(\w+) => ⟨[^⟩]+, (\d+)⟩",
                                  (proofs / "BudgetInputs.lean").read_text()))
    factors = {}
    for cases, log, extra, count in re.findall(r"((?:\| \.\w+ )+)=> \(2\^(\d+), (1 \+ )?(\d+)\)", lean):
        for kind in re.findall(r"\.(\w+)", cases):
            factors[kind] = (int(log), int(count) + bool(extra))
    require(factors.keys() == lean_widths.keys() == shapes.keys(), "geometry family coverage")
    windows = {"inits_and_teardowns": 8, "unified_reduced_machine": 2}
    ordered(lean, "position inventory", "def windows", "| .inits_and_teardowns => 8 "
            "| .unified_reduced_machine => if c.attached then 2 else 0 | _ => 0",
            "(Window cs × Fin (2^24))) ⊕ (Fin 32 ⊕ Unit)", "index : Window cs → Fin 64, Function.Injective index")
    for name, (log, _) in factors.items():
        constants = source(f"verifier/src/generated/{name}/native140/constants.rs")
        widths = re.findall(r"const LOOKUP_CHALLENGES_POW_BITS: u32 = (\d+)u32;", constants)
        require(widths == [str(shapes[name]["ff09"])] == [lean_widths[name]], "lookup work width " + name)
        ordered(constants, name,
                f"TRACE_LEN_LOG2: u32 = {log}u32;",
                f"INIT_AND_TEARDOWN_SETS: usize = {windows.get(name, 0)}usize;")

    ordered(source("circuit_defs/setups/src/circuits/mod.rs"), "delegation terms",
            "let mut num_permutation_terms_per_cycle = 1; "
            "num_permutation_terms_per_cycle += circuit.compiled_circuit.memory_layout.ram_access_sets.len();",
            "num_permutation_terms_per_circuit: (num_permutation_terms_per_cycle * circuit.trace_len) as u32,")
    delegations = {1991: "blake2_with_extended_control", 1994: "bigint_with_extended_control",
                   1995: "keccak_special5", 1996: "keccak_theta_rho", 1997: "keccak_column_parity",
                   1998: "keccak_chi5", 2002: "sha256_group4"}
    setup = " ".join(source("circuit_defs/setups/generated/" + file) for file in
                     ("delegation_parameters_ethproofs_soundcalc.rs", "sha256_group4_native140.rs"))
    terms = re.findall(r"delegation_type\s*:\s*(\d+)u32\s*, num_permutation_terms_per_circuit\s*:\s*(\d+)u32", setup)
    require([(int(k), int(n)) for k, n in terms] ==
            [(k, factors[name][1] << factors[name][0]) for k, name in delegations.items()], "delegation counts")
    # The G-function family has no entry in the selected setup table.
    layout = json.loads(pinned("circuit_defs/blake2_g_function/generated/layout.json"))
    log, count = factors["blake2_g_function"]
    require(1 << log == layout["trace_len"] and count == 1 + len(layout["memory_layout"]["ram_access_sets"]),
            "BLAKE G geometry")

    base = ["add_sub_lui_auipc_mop", "jump_branch_slt", "shift_binop", "unsigned_mul_div",
            "mem_word_only", "mem_subword_only"]
    check_app_layouts(pinned, source, ordered, factors, base, delegations)
    recursion = base[:3] + ["mem_word_only"]
    require(all(factors[k][1] == 4 for k in base + ["unified_reduced_machine"]) and
            factors["inits_and_teardowns"] == (24, 0), "machine factors")
    tables = source("full_statement_verifier/src/unrolled_circuit_params.rs")
    require(re.findall(r"imports::(\w+)::TRACE_LEN_LOG2,", tables) == base + recursion, "unrolled families")
    allowed = recursion + ["inits_and_teardowns", "unified_reduced_machine", "blake2_with_extended_control"]
    ordered(lean, "recursion families", "def recursive : Kind → Bool | ." + " | .".join(allowed) +
            " => true | _ => false")
    ordered(source("full_statement_verifier/src/delegation_params.rs"), "recursion delegation",
            "fn reduced_machine_delegation_circuit_verifiers<", "common_constants::BLAKE2S_DELEGATION_CSR_REGISTER",
            "blake2_with_extended_control::verify::<I, E> as _", "unsupported_in_recursion_layers::<I, E> as _")
    ordered(tables, "standalone windows",
            "NUM_INIT_WORDS_PER_INIT_TEARDOWN_CIRCUIT: u32 = (1 << "
            "crate::imports::ethproofs_soundcalc::inits_and_teardowns::TRACE_LEN_LOG2) * "
            "(crate::imports::ethproofs_soundcalc::inits_and_teardowns::INIT_AND_TEARDOWN_SETS as u32);",
            "MAX_NUM_INIT_WORDS: u32 = 1 << 30;",
            "MAX_NUM_INIT_WORDS / NUM_INIT_WORDS_PER_INIT_TEARDOWN_CIRCUIT;",
            "TOP_BITS_UPPER_BOUND: u32 = MAX_INITS_AND_TEARDOWN_CIRCUITS * "
            "(crate::imports::ethproofs_soundcalc::inits_and_teardowns::INIT_AND_TEARDOWN_SETS as u32);")
    delegation = "total_permutation_elements += delegation_circuit_params.num_permutation_terms_per_circuit as u64;"
    boundary = "produce_initial_permutation_product_separate_contributions"
    ordered(source("full_statement_verifier/src/unrolled_proof_statement.rs"), "unrolled geometry",
            "total_cycles += 1u64 << *trace_len_log2;", "assert!(top_bit < TOP_BITS_UPPER_BOUND);",
            "assert!(top_bit > top_bits_previous_el);", "total_permutation_elements = total_cycles << 2;",
            delegation, boundary + "(")
    ordered(source("full_statement_verifier/src/unified_circuit_statement.rs"), "unified geometry",
            "let max_top_bit: u32 = 1 << (32 - 16 - $shift);", "total_cycles += $cycles;",
            "if circuit_sequence >= first_it_circuit {", "$read_acc.mul_assign(&it.read_product);",
            "$write_acc.mul_assign(&it.write_product);", "assert!(*top_bit < max_top_bit,",
            "assert!((*top_bit as i32) > prev_top_bit);", "$total_perm = total_cycles << 2;", boundary + "(", delegation,
            "STANDARD_CYCLES_PER_INSTANCE: u64 = 1 << STANDARD_TRACE_LEN_LOG2;",
            "assert!(STANDARD_TRACE_LEN_LOG2 == 24 && STANDARD_ADDRESS_HIGH_BITS_SHIFT == 11);")
    ordered(source("cs/src/definitions/constants.rs"), "register count", "NUM_REGISTERS: usize = 32;")
    ordered(source("prover/src/definitions/mod.rs"), "register and PC terms", "fn " + boundary + "<",
            "for reg_idx in 0..NUM_REGISTERS {", "write_set_contribution.mul_assign(&contribution);",
            "in register_final_data.iter().enumerate() {", "read_set_contribution.mul_assign(&contribution);",
            "[&mut write_set_contribution, &mut read_set_contribution] .into_iter() "
            ".zip([(initial_pc, initial_timestamp), (final_pc, final_timestamp)])", "dst.mul_assign(&contribution);")
    # The cap is enforced by standard constructors. Worker fields are public.
    ordered(" ".join((proofs / "NativeWorkCPU.lean").read_text().split()),
            "CPU worker limit", "def workers : Nat := 192")
    ordered(source("worker/src/lib.rs"), "CPU worker constructors", "MAX_WORKER_SIZE: usize = 192;",
            "std::cmp::min(num_cpus::get(), Self::MAX_WORKER_SIZE);", "Self::new_with_num_threads(num_cores)",
            "fn new_with_num_threads(", "assert!(num_threads > 0,", "assert!( num_threads <= Self::MAX_WORKER_SIZE,",
            ".num_threads(num_threads)", "Self { pool, num_cores: num_threads, }",
            "impl Default for Worker", "Self::new()")
    print("PASS 16 family widths and position counts, register and PC boundaries, standard CPU worker limits")


def check_chain(source, ordered, pipeline):
    """Trace the opt-in chain inventory from the CPU caller to the final NC1 check."""
    for package, features in (
            ("tools/cli", ["prover_pipeline/pow_audit"]),
            ("prover_pipeline", ["prover/pow_audit", "cpu_execution_prover/pow_audit"]),
            ("cpu_execution_prover", ["trace_and_split/pow_audit", "execution_prover/pow_audit"]),
            ("execution_prover", ["prover/pow_audit", "trace_and_split/pow_audit"]),
            ("circuit_defs/trace_and_split", []),
            ("prover", ["transcript/pow_audit"]), ("transcript", ["pow"])):
        ordered(source(package + "/Cargo.toml"), package + " audit feature",
                "[features]", "pow_audit = " + json.dumps(features))
    ordered(source("tools/cli/src/main.rs"), "single proof only",
            'conflicts_with_all = ["output_dir", "output_file"]', "ff09_audit_dir:",
            "Commands::Prove {", "if let Some(dir) = ff09_audit_dir {",
            "work_audit::prove(&dir, source, prover_config, batch_id, input_words)",
            "return; }", "ProgramProver::new(source, prover_config)", "Commands::ProveBatch {")
    ordered(source("tools/cli/src/work_audit.rs"), "single-use CPU attempt",
            "const QUOTA: Quota = Quota { lookups: 54, components: 54, programs: 5, };",
            "config.validate()?;", "if config.backend != ProverBackend::Cpu",
            "once(dir, || { let mut prover = ProgramProver::new(source, config)?;",
            "prover.prove_words_with_history(batch_id, input_words, MAX_EVENTS, QUOTA)?;",
            '"inventory": report(&inventory)?', '"history_le": history', "Ok((artifact, report))",
            'let marker = dir.join("ff09-attempt"); fs::create_dir(&marker)?; parent.sync_all()?;',
            "let (proof, work) = run()?;", 'write_json(&pending.join("work.json"), &work)?;',
            'write_json(&pending.join("proof.json"), &proof)?;', "File::open(&pending)?.sync_all()?;",
            'fs::rename(&pending, marker.join("complete"))?;', "File::open(&marker)?.sync_all()?;",
            "File::create_new(path)?", "out.flush()?;", "out.get_ref().sync_all()",
            "finalized[s.bits as usize] += 1;", "let n = finalized[bits];",
            ".passing_candidates .checked_sub(n)", ".verifications .checked_sub(n)")
    ordered(source("prover_pipeline/src/work_schedule.rs"), "per-slot work order",
            "pub fn check_widths(", "let key = (s.program, slot);", '"lookup" =>',
            "schedule(slot.0, s.program)", "s.bits != bits || remaining.insert(key, widths).is_some()",
            '"whir" =>', "remaining.get_mut(&key)", "widths.split_first()", "if s.bits != bits",
            "*widths = rest;", "remaining.iter().find(|(_, widths)| !widths.is_empty())")
    ordered(source("prover/src/gkr/whir/mod.rs"), "optional WHIR prover work",
            "if pow_bits > 0 { let (nonce, challenges) = draw_random_field_els_with_pow",
            "nonces.push(nonce);", "if round.ood_pow_bits > 0 {",
            "let (nonce, points) = draw_random_field_els_with_pow", "oracle.ood_pow_nonce = Some(nonce);")
    ordered(source(COMMON), "optional WHIR fold verification",
            "let alpha = if folding_pow_bits > 0 {",
            "::verifier_common::whir::read_and_verify_pow::<I>(ts, folding_pow_bits, nd_source);")
    ordered(source("verifier_common/src/whir/mod.rs"), "two-word WHIR nonce",
            "pub fn read_and_verify_pow<", "let lo = nd_source.read_word(); let hi = nd_source.read_word();",
            "let nonce = (lo as u64) | ((hi as u64) << 32);",
            "Blake2sTranscript::verify_pow_using_hasher(&mut ts.hasher, &mut ts.seed, nonce, pow_bits);")
    ordered(source("transcript/src/pow_chain.rs"), "CPU job and stage markers",
            "pub type Slot = (Family, usize);", "thread_local! { pub(super) static JOB:",
            "impl Drop for JobScope", "JOB.set(self.previous);", "pub fn job_scope(",
            "super::audit::start_job();", "previous: JOB.replace(Some(_slot())),", "pub fn committed(",
            "super::audit::mark(|| Marker::Committed(_bins()));",
            "fn at(i: usize)", "0 => Self::App, 1 => Self::Unrolled, 2 => Self::Bridge, _ => Self::Loop(i - 3),",
            "mark(|| Marker::Begin(stage));", "mark(|| Marker::Finish(proof()));",
            "mark(|| Marker::Verified(programs, components));")
    ordered(pipeline, "checked CPU proof and verification",
            "fn validate_native_profile(", "if target != ProofTarget::RecursionUnified "
            "|| mode != SoundnessMode::EthproofsSoundnessCalc || !exit.is_plain()",
            "validate_native_profile(self.target, self.soundness_mode, self.compression_exit)",
            "fn record_work(", "work::finish(|| {",
            "for (&id, proofs) in &proof.riscv_proofs { for (n, p) in proofs.iter().enumerate() { "
            "lookups.push(((Family::Machine(id), n), p.lookup_challenges_pow_nonce));",
            "for (n, p) in proof.inits_and_teardown_proofs.iter().enumerate() { "
            "lookups.push(((Family::Standalone, n), p.lookup_challenges_pow_nonce));",
            "for (&id, proofs) in &proof.delegation_proofs { for (n, p) in proofs.iter().enumerate() { "
            "lookups.push(((Family::Delegation(id), n), p.lookup_challenges_pow_nonce));",
            "memory: proof.pow_challenge, lookups, inherited: recursive.then(|| { "
            "let (state, components) = Count::decode(proof.recursion_chain_state()); "
            "(Count::programs(state) as usize, components as usize)",
            "pub fn verify(", "validate_artifact_chain(artifact)?;", "verify_against_chain(",
            '#[cfg(feature = "pow_audit")] pub fn prove_words_checked(',
            "self.prove_words_with_inventory(batch_id, input_words, max_events, quota)",
            '#[cfg(feature = "pow_audit")] pub fn prove_words_with_inventory(',
            "if !matches!(self.backend, BackendImpl::Cpu(_))", "self.config.validate()?;",
            "audit::capture(max_events, || { let artifact = self.prove_words(batch_id, input_words)?; "
            "self.verify(&artifact)?; Ok::<_, String>(artifact) })", "let artifact = result?;",
            "let inventory = log .checked_inventory(quota)", "work_schedule::check_widths(&inventory.searches)?;",
            "Ok((artifact, inventory))",
            "fn verify_against_chain(", "ProofTarget::RecursionUnified => native_verify_unified_in_mode(",
            "ensure_recursion_chain_binds_program(&output, &expected_digest)?;",
            "let (chain_state, components) = full_statement_verifier::native_count::Count::decode(chain_state); "
            "ensure_recursion_chain_state(&artifact.chain, expected_state, chain_state)?; "
            '#[cfg(feature = "pow_audit")] work::verified( '
            "full_statement_verifier::native_count::Count::programs(chain_state) as usize, components as usize, );",
            "Ok(output)")
    ordered(source("full_statement_verifier/src/program_proof.rs"), "inherited NC1 registers",
            "fn recursion_chain_state(", "core::array::from_fn(|i| self.register_final_values[26 + i].value)")
    ordered(source("full_statement_verifier/src/native_count.rs"), "NC1 program and component counts",
            "V1: u32 = 0xe601_0000;", "MAX_COMPONENTS: u32 = (1 << 12) - 1;", "MAX_PROGRAMS: u32 = 10;",
            "fn programs(", "let mut n = 1 + milestones.num_proofs(); for &repeat in &state[..3] { "
            "assert!(repeat <= MAX_PROGRAMS - n); n += repeat; } n", "fn decode(",
            "assert_eq!(word & 0xffff_0000, V1); state[3] &= 15; let n = (word >> 4) & 0xfff; "
            "assert!(n >= Self::programs(state) && n <= MAX_COMPONENTS); (state, n)")


def check_deliveries(source, ordered):
    """Request, callback and receipt sites for the two exported Standard CPU families."""
    base = "execution_prover/src/prover/baby_bear/"
    ordered(source("cpu_execution_prover/src/jobs/baby_bear/mod.rs"), "offline test scope",
            '#[cfg(all(test, feature = "delivery-test"))] mod recommit;')
    ordered(source("cpu_execution_prover/src/jobs/baby_bear/recommit.rs"), "retained cell replay",
            "fn restore(", "chunk(file, &mut buf, start)", "u32::from_le_bytes(b)",
            "assert!(v < 2_013_265_921)", "BF(v)", "file.rewind()",
            "columns[i / HEIGHT][k * HEIGHT + i % HEIGHT].0.to_le_bytes()",
            "fn commit(", "BabyBearJobs::default()", "setup.config(ProofProfile::Standard)",
            "config.trace_len_log2, 20", "config.lde_factor(), 8", "config.pack_log2(), 2",
            "config.cap_size, 16", "CommitmentMode::SeparateMemoryAndWitness",
            "jobs.twiddles(1usize << config.whir_message_size_log2(), worker)",
            "cols.iter().map(Vec::as_slice)", "commit_trace_part_for_config::<BF, EF, DefaultTreeConstructor, _>(",
            "&jobs.backend, &inputs, &twiddles, config, &GenericAllocationPool::proxy(), worker,",
            "mem.get_cap().cap.into_iter().flatten().collect()",
            "fn matches(", "[0, 4, 2, 6, 1, 5, 3, 7]", "fn recorded_delegation()",
            "let mut columns = restore(&mut file)", "DelegationCircuitType::Blake2WithCompression",
            "CpuCircuitPrecomputations::from_canonical(", "build_delegation_setup_with_cache_mode(kind, false, &worker)",
            "SoundnessMode::EthproofsSoundnessCalc", "&[ProofProfile::Standard]",
            "let cap = commit(&columns, &setup, &worker)", "read::<128>(&mut file).as_slice(), cap",
            'dir.join("delivery.le32")', 'dir.join("owner.le32")', "matches(&cap, &receipt, &owner)",
            "[(0, ACTIVE - 1), (WIDTH - 1, ACTIVE)]", "let changed = commit(&columns, &setup, &worker)",
            "assert_ne!(cap, changed)", "File::create_new(target)", "word.to_le_bytes()")
    ordered(source("prover/src/gkr/prover/stages/commitment_utils.rs"), "shared commitment entry",
            "pub fn commit_trace_part_for_config<", "1usize << prover_config.trace_len_log2",
            "1usize << prover_config.whir_message_size_log2()",
            "commit_trace_part_with_packing::<F, E, T, B>(", "prover_config.lde_factor()",
            "base_oracles_values_per_leaf()", "prover_config.cap_size")

    ordered(source("cpu_execution_prover/tests/registered_app.rs"), "isolated Unrolled application",
            "fn registered_app()", "load_legacy_binaries(", "bytes.len(), 3886 * 4",
            "std::fs::create_dir(&dir)", "SoundnessMode::EthproofsSoundnessCalc",
            "max_thread_pool_threads = Some(2)", "let profile = ProofProfile::Standard;",
            "prover.add_binary_variants(", "ExecutionKind::Unrolled, MachineType::FullUnsigned, &[profile]",
            "prover.finalize_setup()", "delivery::capture(", ".write_record(&part,",
            "audit::capture_probes(16, 1 << 24,", "owners::enable(65536)",
            "delivery::dispatch(0, BATCH, handle.audit_index())", "prover.commit_memory(",
            "BATCH, &handle, QuasiUARTSource::new_with_reads(input), profile,",
            "prover.external_challenges(&result)", "delivery::finish_dispatch(0)",
            "records.upper(), 1", "records.starts(), [Some(0)]", "records.snapshots().next()",
            "assert_eq!(owner, 0)", '"owner.le32"', '"challenges.le32"',
            ".permutation_argument_linearization_challenges", ".chain([challenges.permutation_argument_additive_part])",
            ".flat_map(|x| [x.c0, x.c1, x.c2])", ".flat_map(|c| [c.c0.0, c.c1.0])",
            "probes.start_rows()", ".write_records(&mut events, &mut observations)",
            "deliveries.checked(probes.log())", '"delivery.le32"', 'dir.join("complete")')
    ordered(source("execution_prover/src/upstream.rs"), "Unrolled transcript selection",
            "fs_transform_unrolled_for_permutation_argument as fs_transform_for_permutation_argument")
    ordered(source("common_constants/src/circuit_families.rs"), "standalone identifier",
            "INITS_AND_TEARDOWNS_FORMAL_CIRCUIT_FAMILY_IDX: u8 = u8::MAX;")
    ordered(source("circuit_defs/trace_and_split/src/lib.rs"), "Unrolled memory transcript",
            "fn fs_transform_unrolled_for_permutation_argument<",
            "register_values_and_timestamps.push(register.value);",
            "split_timestamp(register.last_access_timestamp)", "register_values_and_timestamps.push(low);",
            "register_values_and_timestamps.push(high);", "absorb(&register_values_and_timestamps)",
            "split_timestamp(final_timestamp)", "final_pc_buffer[0] = final_pc;",
            "final_pc_buffer[1] = ts_low;", "final_pc_buffer[2] = ts_high;", "absorb(&final_pc_buffer)",
            "circuit_families_memory_caps.is_sorted_by(|a, b| a.0 < b.0)",
            "buffer[0] = *family;", "absorb(&buffer)", "flatten_merkle_cap(caps)", "absorb(&caps)",
            "INITS_AND_TEARDOWNS_FORMAL_CIRCUIT_FAMILY_IDX", "absorb(&buffer)",
            "for (top_bits, caps) in inits_and_teardowns_memory_caps.iter()",
            "flatten_merkle_cap(caps)", "absorb(&caps)", "copy_from_slice(top_bits)",
            "absorb(&top_bits_buffer)", "delegation_circuits_memory_caps.is_sorted_by(|a, b| a.0 < b.0)",
            "buffer[0] = *delegation_type;", "absorb(&buffer)", "flatten_merkle_cap(caps)",
            "absorb(&caps)", "memory_trace_transcript.finalize()")
    ordered(source("prover_pipeline/src/lib.rs"), "joint CPU recorder",
            "pub fn prove_words_with_deliveries(", "execution_prover::delivery::capture(quota, handler, || {",
            "self.prove_words_with_registrations(", "let evidence = proof?;",
            "deliveries .checked(evidence.trace.probes.log())", "Ok((evidence, rows))")
    ordered(source("prover_pipeline/src/work_dispatch.rs"), "pending call ordinal",
            "let Pending::Compared(input, binary) = self.pending.take()?",
            "execution_prover::delivery::finish_dispatch(self.calls.len());", "self.calls.push(Call",
            "pub(super) fn consume(", "source.oracle != input.nd",
            "execution_prover::delivery::dispatch(s.calls.len(), batch, binary);",
            "s.pending = Some(Pending::Compared(input, binary));")
    ordered(source("transcript/src/pow/audit/owners.rs"), "registration identity",
            "fn origin(&self) -> Origin", "scope: self.scope.clone(),", "id: self.id,",
            "fn contains(", "Arc::ptr_eq(&self.0.scope, &origin.scope) && origin.id == index",
            "self.0.slots.get(index).is_some_and(Option::is_some)")
    ordered(source(base + "ownership.rs"), "batch origin",
            "ticket: owners::reserve()?", "crate::delivery::attach(self.ticket.origin(), self.batch, binary)",
            ".seal(words.unwrap_or_default())")
    ordered(source(base + "pipeline.rs"), "fresh channels and independent receiver",
            "ownership::Producer::begin(", "let (work_results_sender, work_results_receiver) = unbounded();",
            "let (work_requests_sender, work_requests_receiver) = unbounded();",
            "receiver: work_requests_receiver, sender: work_results_sender.clone(),",
            "let deliveries = producer.as_ref().and_then(|p| p.deliveries(binary_key));",
            "if let Some(owner) = deliveries.clone()", "self.backend.submit_recorded(work_batch, owner);",
            "acc.deliveries = deliveries;", "for work_result in work_results_receiver",
            "acc.handle_work_result(", "dispatch_backend_requests(", "acc.deliveries.as_ref(),",
            "assert_eq!(acc.pending_requests_count, 0);", "let result = assemble_result(")
    ordered(source(base + "pipeline/results.rs"), "issued request and actual inserted cap",
            "WorkResult::MemoryCommitment(commitment)", "assert!(!proving);",
            "assert!(caps.insert(sequence_id, merkle_tree_caps).is_none());",
            "batch.inserted(batch_id, circuit_type, sequence_id, &caps[&sequence_id]);",
            "fn dispatch_backend_requests", "let sent = deliveries.and_then(|batch| batch.issue(&request));",
            "work_requests_sender .as_ref() .unwrap() .send(request) .unwrap();",
            "if let Some(sent) = sent { sent.confirm(); }")
    ordered(source("execution_prover/src/backend.rs"), "unsupported backends",
            "fn submit_recorded(", "owner.invalidate();", "self.submit(batch);")
    ordered(source("cpu_execution_prover/src/backend.rs"), "CPU submission",
            "fn submit_recorded(", "self.manager.send_recorded(batch, owner);")
    ordered(source("cpu_execution_prover/src/manager.rs"), "same CPU channel pair",
            "struct Submission {", "owner: Option<execution_prover::delivery::Batch>,", "batch: Batch,",
            "fn send_recorded(", "self.enqueue(Submission {", "owner: Some(owner),", "batch,",
            "fn enqueue(", ".send(batch)", "select.recv(&submission.batch.receiver)",
            "active.insert(batch_id, submission)", "let submission = &active[&batch_id];",
            "match op.recv(&submission.batch.receiver)", "worker.pool.install(|| {",
            "submission.owner.as_ref().and_then(|o| o.enter(&request));",
            "let result = jobs.execute(request, &worker);", "guard.returned(&result)",
            "submission .batch .sender .send(WorkerResult::BackendWorkResult(result))",
            "if let Some(sent) = sent { sent.confirm(); }", "active.remove(&batch_id);")
    ordered(source("cpu_execution_prover/src/precomputations/baby_bear.rs"), "selected CPU setup",
            "precomputed.trace_len, circuit_type.get_domain_size(),")
    ordered(source("cpu_execution_prover/src/jobs/baby_bear/memory.rs"), "compiled dimensions",
            "let config = precomputations.config(profile);",
            "let layout = &precomputations.compiled_circuit().memory_layout;",
            "execution_prover::delivery::compiled(execution_prover::delivery::Geometry {",
            "rows: precomputations.trace_len,", "circuit_rows: precomputations.compiled_circuit().trace_len,",
            "width: layout.total_width,", "ram: layout.ram_access_sets.len(),",
            "sets: layout.teardown_sets.len(),", "lde: config.lde_factor(),", "cap_size: config.cap_size,",
            "separate: config.commitment_mode != CommitmentMode::MergedMemoryAndWitness,",
            "bind(family.map(|family| Job {", "let flat_cap = match circuit_type",
            "split_memory_cap(&flat_cap, config.lde_factor(), config.cap_size);")
    ordered(source("execution_prover/src/caps.rs"), "flat cap order",
            "index.reverse_bits() >> (usize::BITS - log_lde_factor)",
            "let coset = &caps[coset_index];", "cap.extend_from_slice(&coset.cap);")
    d = source("execution_prover/src/delivery.rs")
    ordered(d, "private receipt and closing",
            "self.job != layout.job", "layout.rows != g.rows", "layout.columns != g.width",
            "*self.layout.get_or_insert(layout) != layout", "*start != self.next",
            "self.next = start.checked_add(CHUNK_ROWS)?;", "self.next != g.rows || cap.len() != g.cap_size",
            "self.flat = Some(cap.to_vec());", "join_per_coset_caps(caps).cap != *self.flat.as_ref()?",
            "!self.issued || !self.sent || !self.executing", 'u32::from_le_bytes(*b"F09D")',
            "narrow(self.owner)?, narrow(issue)?, narrow(self.inserted?)?, narrow(l.occurrence)?,",
            "narrow(l.active_rows)?, narrow(g.rows)?, narrow(g.width)?, narrow(g.ram)?, narrow(g.sets)?,",
            "narrow(g.lde)?, narrow(g.cap_size)?,", "row[16..].copy_from_slice(&self.result?);",
            "self.origins.len() == records.upper()", "records.contains(origin, i)",
            "memory_export::capture(", "observe(&sink, layout, &part) && handler(layout, part)",
            "let deliveries = close(log, count)", "Arc::try_unwrap(log.0)", "j.completed != j.origins.len()",
            "count != j.entries.len()", "count != j.inserted", "seen.get_mut(entry.layout?.occurrence)?;",
            "rows.push(entry.row(i)?);")
    ordered(d, "registration and execution transitions",
            "j.pending = Some((index, batch, binary));", "j.completed += 1;",
            "j.pending.take()? != (i, batch, u64::try_from(binary).ok()?)", "j.origins.push(origin);",
            "fn issue<", "index >= j.quota.components", "e.owner == self.owner && e.job == job",
            "fn enter<", "e.owner == self.owner && e.job == job", "e.executing = true;",
            "CURRENT.replace(Some(slot.clone()))", "fn inserted(", "e.owner == self.owner && e.job == job",
            "e.inserted.is_some() || *e.result.as_ref()? != e.natural(caps)?",
            "e.inserted = Some(j.inserted);", "fn returned<", "e.result = Some(e.natural(&r.merkle_tree_caps)?);",
            "g.circuit_rows != g.rows", "Family::Unified => (38, 3, 2, 4),",
            "Family::Blake2WithCompression => (225, 43, 0, 8),", "Arc::ptr_eq(&log.0, &slot.log.0)",
            "slot.apply(|e| e.record(layout, part))")
    ordered(source(base + "pipeline/results.rs"), "production delegation result path",
            "let precomputations = match circuit_type", "prover.common_precomputations[&circuit_type].clone()",
            "fn handle_work_result", "WorkerResult::TracingData(data)",
            ".is_subset(&self.processed_snapshots)", "self.uninitialized_tracing_data.insert(key, data)",
            "WorkerResult::SnapshotReplayed(sequence_id)", "self.processed_snapshots.insert(sequence_id)",
            "self.uninitialized_tracing_data.remove(&key).unwrap()", "enqueue_ready_tracing_data(",
            "WorkerResult::BackendWorkResult(result)", "self.pending_requests_count -= 1;",
            "self.consume_backend_work_result(prover, cache, request_context.proving, result);",
            "fn consume_backend_work_result", "WorkResult::MemoryCommitment(commitment)",
            ".delegation_circuits_memory_caps .entry(circuit_type as u32)",
            "assert!(caps.insert(sequence_id, merkle_tree_caps).is_none());",
            "batch.inserted(batch_id, circuit_type, sequence_id, &caps[&sequence_id]);")
    ordered(source(base + "pipeline/results/delivery_test.rs"), "standalone CPU accumulator exercise",
            "let mut acc = ResultAccumulator::new();", "acc.deliveries = Some(owner);",
            "let data = WorkerResult::TracingData", "participating_snapshot_indexes: BTreeSet::from([0, 1])",
            "for pending in [data, WorkerResult::SnapshotReplayed(1)]",
            ".handle_work_result(&prover, &mut cache, pending, &context)",
            "let requests = acc.handle_work_result(", "WorkerResult::SnapshotReplayed(0)",
            "assert_eq!(requests.len(), 1);", "dispatch_backend_requests(",
            "assert_eq!((sent, acc.pending_requests_count), (1, 1));",
            "let returned = rx.recv().unwrap();",
            ".handle_work_result(&prover, &mut cache, returned, &context)",
            "assert_eq!(acc.pending_requests_count, 0);",
            "let family = &acc.delegation_circuits_memory_caps[&1991];",
            "let caps = &family[&seq];", "caps.iter().all(|x| x.cap.len() == 2)")
    ordered(source("common_constants/src/timestamps.rs"), "RV32 cycle clock",
            "INITIAL_TIMESTAMP: TimestampScalar = 4;", "NUM_EMPTY_BITS_FOR_RAM_TIMESTAMP: u32 = 2;",
            "TIMESTAMP_STEP: TimestampScalar = 1 << NUM_EMPTY_BITS_FOR_RAM_TIMESTAMP;")
    ordered(source("riscv_transpiler/src/replayer/delegations/blake2_round_function.rs"),
            "delegation timestamp even without machine trace",
            "let timestamp_on_entry = state.timestamp;", "let x0_timestamp = state.registers[0].timestamp;",
            "state.registers[0].timestamp = state.timestamp | 2;",
            "state.timestamp += ((num_rounds - 1) as TimestampScalar) * TIMESTAMP_STEP;",
            "state.registers[0].timestamp = state.timestamp | 2;",
            "if needs_delegation_data", "let mut current_timestamp = timestamp_on_entry;")
    ordered(source("riscv_transpiler/src/replayer/mod.rs"), "RV32 cycle advance",
            "InstructionName::ZicsrDelegation =>", "state.timestamp += TIMESTAMP_STEP;")
    ordered(source(base + "pipeline/results/delivery_test.rs"), "physical exit and ownership",
            "ownership::Producer::begin(", "producer.deliveries(0).unwrap();",
            "let endpoint = SimulationResult {", "state.registers.map(", "last_access_timestamp: r.timestamp",
            "final_pc: state.pc,", "final_timestamp: state.timestamp,",
            "WorkerResult::SimulationResult(endpoint.clone())", "let returned = rx.recv().unwrap();",
            "assemble_result(acc, false, 0, 0, input.profile)", "producer.finish(&mut result, dense);",
            ".checked_owner(", ".is_some()", ".checked_owner(", "ExecutionKind::Unified", ".is_none()")
    ordered(d, "stored delivery comparison",
            "pub fn test_submission", "let stored = crate::ExecutionProver::test_commitment(",
            "receipts.checked(&capture)", "assert_eq!(&row[16..], stored.as_slice());")
    print("PASS scoped CPU request, callback dimensions, result channel, insertion and owner sites")


def check_registrations(source, ordered):
    """Audit-only provenance sites. Their order alone cannot establish runtime custody."""
    base = "execution_prover/src/prover/baby_bear/"
    ordered(source("execution_prover/src/prover/mod.rs"), "private handle",
            'pub fn audit_index(&self) -> u64 { self.0 as u64 }')
    ordered(source(base + "pipeline.rs"), "producer reservation and pre-flattening keys",
            'let producer = if proving { None } else { ownership::Producer::begin(',
            "batch_id, binary_holder.execution_kind, self.configuration.soundness_mode,",
            "self.backend.submit(work_batch);",
            "let dense = producer.is_some() && ownership::dense(&acc.inits_and_teardowns_memory_caps)",
            "acc .circuit_families_memory_caps .values() .all(ownership::dense)",
            "acc .delegation_circuits_memory_caps .values() .all(ownership::dense)",
            "let result = assemble_result(acc, proving, pow_challenge, binary_key, profile);",
            "if let Some(pending) = producer", "pending.finish(&mut result, dense);")
    ordered(source(base + "ownership.rs"), "producer at assembly and use",
            "ticket: owners::reserve()?", "dense .then(|| snapshot(result, self.batch, self.kind, self.mode))",
            "result.binding = self .ticket .seal(words.unwrap_or_default())",
            "map.keys().copied().eq(0..map.len())",
            "fn checked_owner(", "let b = self.binding.as_ref()?;",
            "batch.is_some_and(|id| id != b.batch) || self.binary_handle.0 != binary",
            "let words = snapshot(self, b.batch, kind, mode)?;",
            "b.token.matches(&words).then_some(&b.token)",
            "out.extend([x as u32, (x >> 32) as u32]);",
            "out.push(sequences.len().try_into().ok()?);", "out.push(cosets.len().try_into().ok()?);",
            "out.push(coset.cap.len().try_into().ok()?);", "out.extend(coset.cap.iter().flatten().copied());",
            'let mut out = vec![u32::from_le_bytes(*b"F09C")];',
            "wide(&mut out, batch); wide(&mut out, u64::try_from(r.binary_handle.0).ok()?);",
            "ExecutionKind::Unified => 1,", "SoundnessMode::EthproofsSoundnessCalc => 1,",
            "ProofProfile::Standard => 0,", "out.push(r.num_trivial_unified_circuits.try_into().ok()?);",
            "for x in &r.final_register_values { out.push(x.value); wide(&mut out, x.last_access_timestamp); }",
            "out.push(r.final_pc); wide(&mut out, r.final_timestamp);",
            "for (&sequence, words) in &r.inits_and_teardowns_top_bits",
            "caps(&mut out, &r.inits_and_teardowns_memory_caps)?;",
            "for (&family, values) in &r.circuit_families_memory_caps", "caps(&mut out, values)?;",
            "for (&family, values) in &r.delegation_circuits_memory_caps", "caps(&mut out, values)?;")
    ordered(source("transcript/src/pow/audit/owners.rs"), "scoped registration",
            "pub fn enable(", "log.owners.is_some() || !log.starts.is_empty()", "scope: Arc::new(())",
            "let id = book.slots.len();", "if id == log.limit", "book.slots.push(None);",
            "pub fn seal(self,", "!Arc::ptr_eq(&self.scope, &book.scope)",
            "data.is_empty() || data.len() > book.remaining", "book.remaining -= data.len();",
            "book.slots[self.id] = Some(data.clone());", "self.data.as_ref() == words",
            "Source::Other => None", "Source::Memory(Some(owner)) if Arc::ptr_eq(&self.scope, &owner.reservation.scope)",
            "Some(owner.reservation.id)", "Source::Memory(_) => { self.failed = true; None }",
            "self.failed |= index != self.ids.len(); self.ids.push(id);",
            "book.failed || book.ids.len() != self.starts.len()", "Err(Error::Invalid)")
    ordered(source("prover_pipeline/src/work_dispatch.rs"), "dispatch and registration",
            'header[0] != u32::from_le_bytes(*b"F09C")', "wide(header[1], header[2]) != call.input.batch",
            "wide(header[3], header[4]) != call.binary", "header[5..8] != [kind, 1, 0]",
            "words.get(9..108)", ".zip(call.exit.registers.as_chunks::<3>().0)",
            "if time >= 1 << TOTAL_TIMESTAMP_BITS", "let (lo, hi) = split_timestamp(time);",
            "*out == [raw[0], lo, hi]", "fn check_owners(", "trace .probes .log() .registrations()",
            "records.upper() != calls.len() || records.starts().len() != launches.len()",
            'if launch.role != "memory" { if reference.is_some()', "snapshots.next()",
            "launch.program != next || *reference != Some(next) || id != next || !matches_owner(call, words)",
            "next != calls.len() || snapshots.next().is_some()")


def check_cpu_pipeline(source, ordered):
    """Check the standard program loop and the two paths into the CPU proof queue."""
    pipeline = source("prover_pipeline/src/lib.rs")
    ordered(pipeline, "CPU registration and selected handle",
            ".add_binary_variants(bin.to_vec(), text.to_vec(), &kinds, cycles_bound);",
            "std::sync::Arc::<[u32]>::from(bin)", "std::sync::Arc::<[u32]>::from(text)",
            "variants.iter().zip(handles)", "handle_key(kind, machine, bin, text),",
            "RegisteredBinary { handle,", "input: work_dispatch::Registration { kind, machine,",
            "bin: images.0.clone(),", "text: images.1.clone(),",
            "work_dispatch::begin(&request);", "let registered = &self.handles[&handle_key(kind, machine, bin, text)];",
            "let handle = registered.handle;", "work_dispatch::consume( batch_id, handle.audit_index(), &registered.input, profile, &source, );")
    ordered(source("riscv_transpiler/src/vm/mod.rs"), "flat CPU input",
            "pub struct FlatResponsesSource { pub oracle: Vec<u32>, }",
            "pub fn new_with_reads(reads: Vec<u32>) -> Self { Self { oracle: reads } }",
            "impl NonDeterminismCSRSource for FlatResponsesSource",
            "Some(self.oracle[..].as_ptr())", "fn flattened_words(&self)", "Some(&self.oracle)")
    ordered(pipeline, "CPU dispatch inputs and assembled counts",
            "work_dispatch::begin(&request);", "let ProveRequest {", "} = request;",
            "self.handles[&handle_key(kind, machine, bin, text)]",
            "let source = FlatResponsesSource::new_with_reads(nd_words);",
            "work_dispatch::consume( batch_id, handle.audit_index(), &registered.input, profile, &source, );",
            ".commit_memory_and_prove(batch_id, &handle, source, profile);",
            "program_prover::assemble_program_proof(&artifacts, result);",
            "work_dispatch::finish(&proof, &setups, || {", "proof.riscv_proofs.values().map(Vec::len).sum(),",
            "proof.delegation_proofs.values().map(Vec::len).sum(),",
            "pub fn prove_words_with_dispatches(",
            "pub fn prove_words_with_registrations(", "Some(owner_words),",
            "work_dispatch::capture(batch_id, quota.programs, max_words, || {",
            "if let Some(owner_limit) = owner_words {", "self.prove_recorded(",
            "Some(limits.step_words), Some(owner_limit), quota,", "} else {",
            "self.prove_words_with_transcript(batch_id, input_words, limits, quota)? };",
            "let frames = result.1.history.frames.len();", "Ok((result, frames))",
            "work_dispatch::check_artifact(&calls, &artifact)?;",
            "if owner_words.is_some() { work_dispatch::check_owners(&calls, &trace)?; }",
            "Ok(work_dispatch::Evidence {", "config: self.config.clone(),", "artifact,", "trace,", "steps,", "calls,")
    ordered(source("full_statement_verifier/src/host_utils/mod.rs"), "FSV cap ordering",
            "proof.build_unified_stream(flattened_caps(setups), blake)", "pub fn fsv_stream(",
            "FsvProgram::UnrolledBaseLayer | FsvProgram::UnrolledRecursionLayer",
            "assert!(setups.keys().eq(riscv_order(descriptor.program)));",
            "proof.build_unrolled_stream( flattened_caps(setups), descriptor.blake, descriptor.program, )",
            "FsvProgram::UnifiedRecursionLayer => build_unified_stream(setups, proof, descriptor.blake)",
            "fn flattened_caps(", "setups.values().map(|params| params.flattened_setup_caps())")
    proof = source("full_statement_verifier/src/program_proof.rs")
    ordered(proof, "FSV input prefix and cycle count",
            "fn executed_cycles(", "(self.final_timestamp - INITIAL_TIMESTAMP) / TIMESTAMP_STEP",
            "fn set_recursion_chain", "self.recursion_chain_hash()", "self.recursion_chain_state()",
            "self.recursion_chain_preimage = Some(*chain.end_params());",
            "fn build_unrolled_stream", "flattened_setup_caps.flatten().copied().collect();",
            "stream.extend(self.flatten_for_verification(blake, program));",
            "fn build_unified_stream", "flattened_setup_caps.flatten().copied().collect();",
            "stream.extend(self.flatten_unified_for_verification(blake));")
    # Compare the whole common prefix so a word inserted between fields cannot pass.
    prefix = ("let mut responses = Vec::with_capacity(32 + 32 * 2); "
              "assert_eq!(self.register_final_values.len(), 32); "
              "for final_values in self.register_final_values.iter() { responses.push(final_values.value); "
              "let (low, high) = split_timestamp(final_values.last_access_timestamp); "
              "responses.push(low); responses.push(high); } { responses.push(self.final_pc); "
              "let (low, high) = split_timestamp(self.final_timestamp); responses.push(low); responses.push(high); }")
    for name in ("flatten_for_verification", "flatten_unified_for_verification"):
        marker = f"pub fn {name}("
        require(proof.count(marker) == 1 and proof.split(marker)[1].partition("{ ")[2].startswith(prefix),
                f"register and PC prefix in {name}")
    dispatch = source("prover_pipeline/src/work_dispatch.rs")
    ordered(dispatch, "proof-side exit and cycle comparison",
            "fn from_rows(", "let end = rows[32].1;", "!(INITIAL_TIMESTAMP..1 << TOTAL_TIMESTAMP_BITS)",
            "!(end - INITIAL_TIMESTAMP).is_multiple_of(TIMESTAMP_STEP)",
            "rows[..32].iter().any(|(_, ts)| *ts >= end)", "let mut registers = [0; 99];",
            "let (lo, hi) = split_timestamp(ts);", "chunk.copy_from_slice(&[value, lo, hi]);",
            "fn measured(", "proof.register_final_values.len() != 32",
            "len == 0 || len.checked_add(99)? > budget",
            ".flat_map(|p| p.flattened_setup_caps().iter().copied())", "if i == 32",
            "(proof.final_pc, proof.final_timestamp)", "let r = &proof.register_final_values[i];",
            "(r.value, r.last_access_timestamp)", "Self::from_rows(rows, caps)",
            "fn followed_by(", ".strip_prefix(self.caps.as_slice())",
            ".is_some_and(|s| s.starts_with(&self.registers))", "fn cycles(",
            "u64::from(self.registers[97])", "u64::from(self.registers[98])",
            "TIMESTAMP_COLUMNS_NUM_BITS", "(ts - INITIAL_TIMESTAMP) / TIMESTAMP_STEP",
            "fn check_artifact(", "Exit::measured(&artifact.proof, &artifact.setups, max)",
            "terminal != last.exit", "first.exit.cycles() != artifact.program_cycles",
            "last.exit.cycles() != artifact.cycles")
    ordered(source("prover_pipeline/examples/ff09_registers.rs"), "independent register sample",
            "preprocess_bytecode::<FullUnsignedMachineDecoderConfig, true>",
            "QuasiUARTSource::new_with_reads(words(tape)?)", "run_basic_unrolled::<",
            "if !done || !input.oracle.is_empty()", "File::create_new(out)?",
            ".map(|r| (r.value, r.timestamp))", ".chain([(state.pc, state.timestamp)])",
            "let (lo, hi) = split_timestamp(timestamp);", "for word in [value, lo, hi]",
            "output.write_all(&word.to_le_bytes())?;")
    ordered(dispatch, "private CPU dispatch consumption",
            "self.pending = Some(Pending::Requested(Input", "nd: req.nd_words.clone(),",
            "let Pending::Compared(input, binary) = self.pending.take()?", "fn record(",
            "if !s.failed && f(s).is_none() { s.failed = true;", "pub(super) fn consume(",
            "let Pending::Requested(input) = s.pending.take()? else { return None; };",
            "batch != input.batch", "profile != ProofProfile::Standard", "image.kind != input.kind",
            "image.machine != input.machine", "image.bin.as_ref() != input.bin.as_slice()",
            "image.text.as_ref() != input.text.as_slice()", "source.oracle != input.nd",
            "return None;", "s.pending = Some(Pending::Compared(input, binary));")
    ordered(dispatch, "private CPU dispatch bounds",
            "pub fn header(", "i.batch as u32,", "(i.batch >> 32) as u32,", "tag,",
            "self.machines.try_into().ok()?,", "self.delegations.try_into().ok()?,",
            "i.bin.len().try_into().ok()?,", "i.text.len().try_into().ok()?,", "i.nd.len().try_into().ok()?,",
            "fn begin(", "self.pending.is_some()", "self.calls.len() >= self.max_calls",
            "req.batch_id != self.batch", "req.profile != ProofProfile::Standard",
            "(req.kind, req.machine) != allowed", "self.remaining.checked_sub(len)?;",
            "bin: req.bin.to_vec(),", "text: req.text.to_vec(),", "nd: req.nd_words.clone(),",
            "let Pending::Compared(input, binary) = self.pending.take()? else { return None; };",
            ".checked_sub(exit.caps.len())?", ".checked_sub(99)?;",
            "self.calls.push(Call {", "exit,", "input,",
            "self.failed || self.pending.is_some() || frames < 4 || frames != self.calls.len()",
            "for pair in self.calls.windows(2)", "!pair[0].exit.followed_by(&pair[1].input.nd)",
            ".enumerate().skip(3)", "(call.machines == 1 && call.delegations == 1) != (i + 1 == frames)",
            "s.failed = true", "pub(super) fn finish(", "Exit::measured(proof, setups, s.remaining)?",
            "pub(super) fn capture", "CURRENT.with_borrow(Option::is_some)",
            "let _reset = Reset;", "let (value, frames) = f()?;", ".checked(frames)?;")
    require(pipeline.count("work_history::finish(") == 4, "one history frame per stage")
    ordered(pipeline, "FF09 launch observations",
            "record_work(&new_proof, true);", "new_proof.set_recursion_chain(&state.chain);",
            "compute_end_params(&new_setups, new_proof.final_pc);", "work_history::finish(batch_id, end_params);",
            "record_work(&bridge_proof, true);", "bridge_proof.set_recursion_chain(&state.chain);",
            "compute_end_params(&bridge_setups, bridge_proof.final_pc);",
            "work_history::finish(batch_id, bridge_end_params);",
            "record_work(&new_proof, true);", "new_proof.set_recursion_chain(&state.chain);",
            "compute_end_params(&new_setups, new_proof.final_pc);", "work_history::finish(batch_id, end_params);",
            "if state.chain_end_params.last() != Some(&end_params)",
            "fn record_work(", "work_history::dispatched(|| recursive.then(|| proof.recursion_chain_state()));",
            "pub fn prove_words_with_history(", "work_history::capture(batch_id, || {",
            "self.prove_words_with_inventory(batch_id, input_words, max_events, quota)",
            "record_work(&proof, false);", "compute_end_params(&setups, proof.final_pc);",
            "work_history::finish(batch_id, base_end_params);",
            "fn verify_against_chain(", "let tagged_meter = chain_state;", "Count::decode(chain_state);",
            "ensure_recursion_chain_state(&artifact.chain, expected_state, chain_state)?;",
            "work_history::verified(artifact, expected, chain_state, tagged_meter);")
    ordered(source("prover_pipeline/src/work_history.rs"), "checked pipeline history",
            "j.prior.replace(prior())", "if let Some(prev) = j.prior.take()", "j.frames.push((id, end, prev));",
            "trusted: layers_end_params(expected)", "artifact: artifact.chain_end_params.clone()",
            "slots: artifact.chain.end_params().to_vec()", "self.frames.len() != count",
            "request != batch", "end != trusted[i.min(3)]", "let mut row = request.to_le_bytes().to_vec();",
            "row.extend(words(&end));", "row.extend(words(&registers));",
            "trusted_layers: words(trusted.as_flattened())", "artifact_layers: words(artifact.as_flattened())",
            "slots: words(slots.as_flattened())", "state: words(&state)", "meter: words(&meter)",
            "ACTIVE.set(Some(Journal::default()));", "let _reset = Reset;", "let (result, inventory) = f()?;",
            ".checked(id, inventory.attempts.memory.len())?;")
    ordered(pipeline, "FF09 private chain trace",
            '#[cfg(feature = "pow_audit")] pub fn prove_words_with_probes(',
            "self.prove_recorded(", "[max_events, max_probes, max_reads],", "None,",
            "pub fn prove_words_with_transcript(", "self.prove_recorded(",
            "Some(limits.step_words)", "steps", ".filter(|s| !s.words().is_empty())",
            "fn prove_recorded(",
            "if !matches!(self.backend, BackendImpl::Cpu(_))", "self.config.validate()?;",
            "work_history::capture(batch_id, || {",
            "audit::capture_probes(max_events, max_probes, || {",
            "if let Some(limit) = owner_words { audit::owners::enable(limit)",
            "let artifact = self.prove_words(batch_id, input_words)?;",
            "let verify = || self.verify(&artifact);", "match words {",
            "Some(limit) => audit::capture_transcript(max_reads, limit, verify)",
            "None => audit::capture_reader(max_reads, verify)",
            "output?;", "let (artifact, reader, steps) = result?;",
            "let inventory = probes .log() .checked_inventory(quota)",
            "work_schedule::check_widths(&inventory.searches)?;",
            "probes .check_verifier_work(&reader)", "Ok(((artifact, probes, reader, steps), inventory))")
    ordered(source("transcript/src/pow/audit/packets.rs"), "FF09 verifier work suffix",
            "pub fn check_verifier_work(", "Finish(_)", "Verified(_, _)",
            "if first >= end || *end != self.log.events.len()",
            ".filter(|r| matches!(r, Read::Verify { .. }))",
            "let mut tail = self.observations.iter().rev();",
            "for index in (*first..*end).rev()", "Some(Observation::Digest { event, words })",
            "Some(Observation::Event(id))", "Event::Verification {",
            "*event != index", "*id != index", "words != digest", "&k.0 != seed",
            "n != nonce", "b != bits", "if checks.next().is_some()")
    check_chain(source, ordered, pipeline)
    standard = pipeline.partition("fn advance_standard_stages(")[2].partition("fn unified_recursion_has_converged(")[0]
    require(standard.count("backend.prove(ProveRequest {") == 3, "standard recursion proof sites")
    require(pipeline.count("work::begin(") == pipeline.count("record_work(&") == 4, "four Standard stage sites")
    ordered(pipeline, "standard program inventory",
            "let result = self .prover .commit_memory_and_prove(batch_id, &handle, source, profile);",
            "program_prover::assemble_program_proof(&artifacts, result);",
            "state = advance_standard_stages(backend, fsv, state, target, batch_id);",
            "fn advance_standard_stages(", "if state.input_is_base {", "FsvProgram::UnrolledBaseLayer",
            "work::begin(work::Stage::Unrolled);", "backend.prove(ProveRequest {",
            "kind: ExecutionKind::Unrolled, machine: MachineType::Reduced,", "record_work(&new_proof, true);",
            "state.input_is_base = false;", "let bridge =", "FsvProgram::UnrolledRecursionLayer",
            "work::begin(work::Stage::Bridge);", "backend.prove(ProveRequest {", "kind: ExecutionKind::Unified,",
            "record_work(&bridge_proof, true);", "FsvProgram::UnifiedRecursionLayer",
            "let mut rounds = 0usize;", "loop { let nd_words = fsv_input(final_guest, &setups, &proof);",
            "work::begin(work::Stage::Loop(rounds));", "backend.prove(ProveRequest {", "kind: ExecutionKind::Unified,",
            "record_work(&new_proof, true);",
            "record_chain_layer(&mut state.chain, SetupMachine::Unified, &end_params)",
            "rounds += 1; proof = new_proof; setups = new_setups;",
            "if unified_recursion_has_converged(&proof) { break; }", "shape < before,",
            "fn unified_recursion_has_converged(", "riscv == 1 && delegation == 1",
            "pub fn prove_words(", "work::begin(work::Stage::App);", "self.backend.as_dyn().prove(ProveRequest {",
            "kind: ExecutionKind::Unrolled, machine: MachineType::FullUnsigned,",
            "record_work(&proof, false);", "input_is_base: true,", "let state = advance_to_target(")

    # The outer vector counts sequences. The inner vector holds each sequence's coset caps.
    base = "execution_prover/src/prover/baby_bear/"
    ordered(source(base + "result.rs"), "sequence dimensions",
            "pub struct CommitMemoryResult {",
            "pub circuit_families_memory_caps: BTreeMap<u8, Vec<Vec<MerkleTreeCapVarLength>>>,",
            "pub inits_and_teardowns_memory_caps: Vec<Vec<MerkleTreeCapVarLength>>,",
            "pub delegation_circuits_memory_caps: BTreeMap<u32, Vec<Vec<MerkleTreeCapVarLength>>>,",
            "pub struct ProveResult {",
            "pub circuit_families_proofs: BTreeMap<u8, Vec<GKRProof<BF, EF, DefaultTreeConstructor>>>,",
            "pub inits_and_teardowns_proofs: Vec<GKRProof<BF, EF, DefaultTreeConstructor>>,",
            "pub delegation_proofs: BTreeMap<u32, Vec<GKRProof<BF, EF, DefaultTreeConstructor>>>,")
    path = base + "pipeline"
    ordered(source(path + "/cache_seed.rs"), "cached proof dispatch",
            "for entry in cache.entries.drain(..)", ".get(&(circuit_type, sequence_id))",
            "let request = WorkRequest::Proof(request);", ".send(request)",
            "pending_requests_count += 1; sent_requests_count += 1;",
            "requests_served_from_cache.insert((circuit_type, sequence_id));")
    insert = ".insert(sequence_id, proof) .is_none()"
    ordered(source(path + "/results.rs"), "replay dispatch and unique completions",
            "if self.proving {", ".get(&(circuit_type, sequence_id))", "WorkRequest::Proof(request)",
            "WorkRequest::MemoryCommitment(request)", "fn enqueue_unified_work_request",
            "Some(inits_and_teardowns), Some(tracing_data), allocator, ); work_requests.push_back(request);",
            "WorkerResult::BackendWorkResult(result)", "self.pending_requests_count -= 1;",
            "assert!(caps.insert(sequence_id, merkle_tree_caps).is_none());",
            "WorkResult::Proof(proof) => { assert!(proving);",
            ".delegation_circuits_proofs", insert, ".inits_and_teardowns_proofs", insert,
            ".circuit_families_proofs", insert, "fn dispatch_backend_requests",
            "let key = (request.circuit_type(), request.sequence_id()); if requests_served_from_cache.contains(&key)",
            "prover.free_traces(inits_and_teardowns, tracing_data);", "continue;", ".send(request)",
            "*pending_requests_count += 1; *sent_requests_count += 1;",
            "cache.total_requests_count == sent_requests_count", "abort.store(true,")
    collect = " .into_iter() .map(|(i, v)| (i, v.into_values().collect_vec())) .collect();"
    ordered(source(path + ".rs"), "proof and commitment inventory",
            "self.backend.submit(work_batch);", "seed_from_cache(", "for work_result in work_results_receiver",
            "acc.handle_work_result(", "dispatch_backend_requests(", "assert_eq!(acc.pending_requests_count, 0);",
            "cache.total_requests_count = sent_requests_count;", "self.get_result( false,", "self.get_result( true,",
            *(site for item in ("proofs", "memory_caps") for site in
              ("circuit_families_" + item + collect, "inits_and_teardowns_" + item + ".into_values().collect_vec();",
               "delegation_circuits_" + item + collect)))
    ordered(source("cpu_execution_prover/src/manager.rs"), "CPU completion",
            "let submission = &active[&batch_id];", "match op.recv(&submission.batch.receiver)",
            'worker.pool.install(|| jobs.execute(request, &worker));',
            ".send(WorkerResult::BackendWorkResult(result))")
    ordered(source("cpu_execution_prover/src/jobs/mod.rs"), "CPU request type",
            "WorkRequest::MemoryCommitment(request)", "baby_bear::memory::run(",
            "WorkRequest::Proof(request)", "WorkResult::Proof(baby_bear::proof::run(")
    proof = source("cpu_execution_prover/src/jobs/baby_bear/proof.rs")
    require(proof.count("prove_configured_with_gkr_with_storage_and_backend::<") == 1, "CPU proof call count")
    ordered(proof, "CPU proof mode",
            "let _job = ::prover::transcript::pow::chain::job_scope(|| {", "let family = match circuit_type {",
            "CircuitType::Unrolled(UnrolledCircuitType::InitsAndTeardowns) => Family::Standalone,",
            "CircuitType::Unrolled(kind) => Family::Machine(u32::from(kind.get_family_idx())),",
            "CircuitType::Delegation(kind) => Family::Delegation(kind as u32),",
            "(family, sequence_id) }); let config = precomputations.config(profile);",
            "let (witness, top_bits) = build_witness(", "let proof = prove_configured_with_gkr_with_storage_and_backend::<",
            "Blake2sTranscript,", "OperationMode::MultipleChunks,",
            "let committed = join_memory_caps(&memory_caps, config.lde_factor(), config.cap_size);",
            "assert!( proof.whir_proof.memory_commitment.commitment.cap.cap == committed.cap,",
            "ProofResult { batch_id, circuit_type, sequence_id,")
    ordered(source("program_prover/src/proof_assembly.rs"), "program proof assembly",
            "result .circuit_families_proofs .into_iter() .map(|(family_idx, proofs)| (family_idx as u32, proofs))",
            "let proof = ProgramProof { riscv_proofs,", "inits_and_teardown_proofs: result.inits_and_teardowns_proofs,",
            "delegation_proofs: result.delegation_proofs,", "pow_challenge: result.pow_challenge,")
    print("PASS standard recursion loop, CPU cache and replay dispatch, sequence counts and proof assembly")


def check_search(source, ordered):
    """Pin prover search sites. Source order does not establish a runtime attempt count."""
    for kind in ("unified", "unrolled"):
        ordered(source(f"program_prover/src/{kind}.rs"), kind + " memory work",
                "let pow_challenge = if permutation_argument_pow_bits > 0 {",
                "Blake2sTranscript::<USE_REDUCED_BLAKE2_ROUNDS, BabyBearExt6>::search_pow(",
                "&all_challenges_seed, permutation_argument_pow_bits, worker, ) .1",
                "} else { 0 }; program_proof.pow_challenge = pow_challenge;",
                "draw_from_blake_transcript_seed( all_challenges_seed, "
                "permutation_argument_pow_bits as usize, pow_challenge, )")
    ordered(source("execution_prover/src/upstream.rs"), "execution transcript",
            "use field::baby_bear::ext6::BabyBearExt6 as EF;",
            "use prover::definitions::USE_REDUCED_BLAKE2_ROUNDS;",
            "type Blake2sTranscript = prover::transcript::Blake2sTranscript<USE_REDUCED_BLAKE2_ROUNDS, EF>;")
    ordered(source("execution_prover/src/prover/baby_bear/mod.rs"), "host memory mode",
            "mod proof_artifacts;", "use crate::upstream::{ Blake2sTranscript,",
            "use verifier_common::MEMORY_DELEGATION_POW_BITS;")
    artifacts = source("execution_prover/src/prover/baby_bear/proof_artifacts.rs")
    require(artifacts.count("Blake2sTranscript::search_pow_for_memory(") == 1, "memory search site count")
    require(artifacts.count("Blake2sTranscript::search_pow_for_registered_memory(") == 1,
            "audited memory search site count")
    ordered(artifacts, "execution memory work",
            'self.derive_proof_artifacts( commitment.binary_handle.0, commitment, #[cfg(feature = "pow_audit")] None, )',
            "fn derive_proof_artifacts(", "let all_challenges_seed = match execution_kind {",
            "ExecutionKind::Unrolled => fs_transform_for_permutation_argument(",
            "inits_and_teardowns_memory_caps.is_empty()", "fs_transform_unified(",
            "let pow_challenge = if MEMORY_DELEGATION_POW_BITS == 0 { 0 } else {",
            "::prover::transcript::pow::chain::committed(|| {",
            "let mut bins = vec![(Family::Standalone, inits_and_teardowns_memory_caps.len())]; "
            "for (&family, sequences) in circuit_families_memory_caps { "
            "bins.push((Family::Machine(u32::from(family)), sequences.len())); } "
            "for (&id, sequences) in delegation_circuits_memory_caps { "
            "bins.push((Family::Delegation(id), sequences.len())); } bins }); "
            "let components = || {",
            "circuit_families_memory_caps .values() .chain(delegation_circuits_memory_caps.values()) "
            ".try_fold(inits_and_teardowns_memory_caps.len(), |total, sequences| { "
            "total.checked_add(sequences.len()) }) };",
            '#[cfg(feature = "pow_audit")] let search = Blake2sTranscript::search_pow_for_registered_memory(',
            "&all_challenges_seed, MEMORY_DELEGATION_POW_BITS as u32, &self.worker, components,",
            "memory_commitment.checked_owner( expected_batch, binary_key, execution_kind, "
            "self.configuration.soundness_mode, ), );",
            '#[cfg(not(feature = "pow_audit"))] let search = Blake2sTranscript::search_pow_for_memory(',
            "&all_challenges_seed, MEMORY_DELEGATION_POW_BITS as u32, &self.worker, components, ); search.1 };",
            "GKRExternalChallenges::<BF, EF>::"
            "draw_from_blake_transcript_seed( all_challenges_seed, MEMORY_DELEGATION_POW_BITS, pow_challenge, );",
            "for (family_idx, per_seq) in circuit_families_memory_caps.iter()",
            "for (sequence_id, caps) in per_seq.iter().enumerate()", "(CircuitType::Unrolled(circuit_type), sequence_id)",
            "for (sequence_id, caps) in inits_and_teardowns_memory_caps.iter().enumerate()",
            "CircuitType::Unrolled(UnrolledCircuitType::InitsAndTeardowns), sequence_id,",
            "for (delegation_type, per_seq) in delegation_circuits_memory_caps.iter()",
            "for (sequence_id, caps) in per_seq.iter().enumerate()", "(CircuitType::Delegation(delegation_type), sequence_id)",
            "fn prove(", 'self.derive_proof_artifacts( binary_key, &commit_ticket, #[cfg(feature = "pow_audit")] Some(batch_id), );', "self.prove_inner(",
            "fn commit_memory_and_prove(", "self.commit_memory_inner(", "nd_wrapper.into_replay_source();",
            'self.derive_proof_artifacts( binary_key, &memory_commitment, #[cfg(feature = "pow_audit")] Some(batch_id), );',
            "self.prove_inner(")
    gkr = source("prover/src/gkr/prover/mod.rs")
    require(gkr.count("::transcript::pow::lookup_scope()") == gkr.count("::transcript::pow::whir_scope()") == 1,
            "CPU lookup and WHIR scope sites")
    ordered(gkr, "multi-chunk lookup work",
            "<TR as ::transcript::Transcript<F, E>>::commit_initial_u32(&transcript_input);",
            "prover_config.lookup_challenges_pow_bits::<_, _, TR>(compiled_circuit);",
            "OperationMode::MultipleChunks => { let _work = ::transcript::pow::lookup_scope();",
            "draw_random_field_els_with_pow::<F, E, TR>( &mut seed, 2, lookup_challenges_pow_bits, worker, );",
            "(lookup_challenges_pow_nonce, challenges.try_into().unwrap()) } OperationMode::SingleChunk",
            "let whir_work = ::transcript::pow::whir_scope(); let whir_proof = whir_fold::<",
            "pool, worker, ); drop(whir_work);")
    ordered(source("prover/src/gkr/prover/transcript_utils.rs"), "lookup seed", "fn draw_random_field_els_with_pow<",
            "TR::draw_random_field_elements_with_pow(&*seed, pow_bits, &mut all_challenges, worker); *seed = new_seed;",
            "(pow_challenge, all_challenges)")
    ordered(source("transcript/src/blake2s.rs"), "lookup winner",
            "Transcript<BabyBearField, E> for Blake2sTranscript<REDUCED_ROUNDS, E>",
            "fn draw_random_field_elements_with_pow(",
            "Self::search_pow(seed, pow_bits, worker);", "TranscriptState::<REDUCED_ROUNDS>::new(new_seed);",
            'let _ = it.next().expect("transcript word"); for slot in buffer.iter_mut()',
            "BabyBearField::from_raw_repr_with_reduction(", "(state.into_seed(), pow_challenge)")
    search = source("transcript/src/pow.rs")
    require(search.count("Self::pow_challenge_matches(") == 2, "CPU predicate call sites")
    require(search.count("audit::passing_candidate(") == 1, "CPU passing candidate count site")
    ordered(search, "CPU serial and worker search",
            '#[path = "pow_chain.rs"] pub mod chain;',
            "BLAKE2S_NO_RESULT: u64 = u64::MAX;", "BLAKE2S_ROUNDS_PER_INVOCAITON: usize = 1 << 16u32;",
            "impl Drop for WorkScope", "ROLE.set(self.previous);",
            "pub fn lookup_scope()", "ROLE.replace(Role::Lookup)",
            "pub fn whir_scope()", "ROLE.replace(Role::Whir)",
            "fn start(", "if index == log.limit { log.truncated = true; return; }",
            "if let Some(book) = &mut log.owners { book.start(index, source); }",
            "rec.observations.push(Observation::Start(index));", "log.starts.push(Start {", "caller: std::thread::current().id(), job: chain::JOB.get(),",
            "workers: worker.num_cores,",
            "let role = role();", "starts[index].role = role;",
            "fn start_job()", "if log.jobs == log.limit { log.truncated = true; } else { log.jobs += 1; }",
            "fn mark(", "if ACTIVE.lock().unwrap().is_none() { return; } let marker = make();",
            "if log.markers.len() == log.limit { log.truncated = true; } else { "
            "log.markers .push((log.starts.len(), log.events.len(), marker)); }",
            "if let Some(log) = ACTIVE.lock().unwrap().as_mut() { "
            "if log.events.len() == log.limit { log.truncated = true; } else {",
            ".find(|s| s.caller == caller && s.report.is_none())",
            "s.verification = Some(log.events.len())", "s.report = Some(log.events.len())", "log.events.push(event);",
            "rec.observations.push(Observation::Event(id));",
            "impl Drop for Reset", "ACTIVE.lock().unwrap().take();", "pub fn capture<T>(",
            "if slot.is_some() { return Err(CaptureError::Busy); } let before = snapshots();",
            "limit: max_events,", "let _reset = Reset; let value = run();",
            "if log.truncated { return Err(CaptureError::Truncated); }",
            "let counts = reconcile(&events, before, snapshots())?;",
            "markers: std::mem::take(&mut log.markers), jobs: log.jobs,",
            "let c = &mut counts[report.bits as usize];", "for n in &report.prefixes",
            "c.candidates.checked_add(*n).ok_or(CountMismatch)?;",
            "c.passing_candidates += report.passing_nonces.iter().flatten().count() as u64;",
            "counts[*bits as usize].verifications += 1,", "before.iter().zip(after).zip(counts)",
            *(f"end.{k}.checked_sub(start.{k}) != Some(c.{k})" for k in
              ("candidates", "passing_candidates", "verifications")),
            "return Err(CountMismatch);",
            "attempts.lookups > self.lookups || attempts.memory.len() > self.programs",
            ".try_fold(self.components, |left, m| left.checked_sub(m.components)) .is_some()",
            "pub fn capture_checked<T>(", "let attempts = log.checked_attempts()?;",
            "if !quota.fits(&attempts) { return Err(AttemptError::OverBudget); } Ok((value, attempts))",
            "fn position(", "let chunk = nonce / size;",
            "(chunk % workers) as usize, (chunk / workers) * size + nonce % size,",
            "fn issued(", "index < self.prefixes[worker]",
            "pub fn checked_chain(", "let attempts = self.checked_attempts()?; "
            "if !quota.fits(&attempts) { return Err(AttemptError::OverBudget); }",
            "Verified(programs, components)), stages)) = self.markers.split_last()",
            "if *end != self.starts.len() || *events != self.events.len() || self.jobs != attempts.lookups "
            "|| *programs < 4 || *programs != attempts.memory.len() || *components != attempts.lookups "
            "|| stages.len() != programs.checked_mul(3).ok_or(InvalidChain)? { return Err(InvalidChain); }",
            "for (i, stage) in stages.as_chunks::<3>().0.iter().enumerate()",
            "[(first, _, Begin(tag)), (caps, before, Committed(bins)), (next, after, Finish(proof))]",
            "if *tag != chain::Stage::at(i) || *first != cursor || first != caps "
            "|| proof.inherited != (i != 0).then_some((i, total)) { return Err(InvalidChain); }",
            "for &(family, count) in bins", "!(0..count).all(|j| slots.insert((family, j)))",
            "if slots.len() != attempts.memory[i].components { return Err(InvalidChain); }",
            "for &(slot, nonce) in &proof.lookups { if !slots.remove(&slot) { return Err(InvalidChain); } "
            "expected.insert(slot, Some(nonce)); } let mut memory = Some(proof.memory);",
            "for start in &self.starts[cursor..*next]", "let index = start.report.ok_or(InvalidChain)?;",
            "if index >= *after || start.verification.ok_or(InvalidChain)? < *before { return Err(InvalidChain); }",
            "match (start.role, start.job) { (Role::Memory(_), None) if memory.take() == Some(report.winner) => {} "
            "(Role::Lookup, Some(slot)) if memory.is_none() && expected.get_mut(&slot).and_then(Option::take) "
            "== Some(report.winner) => {} (Role::Whir, Some(slot)) if expected.get(&slot) == Some(&None) => {} "
            "_ => return Err(InvalidChain),",
            "if memory.is_some() || !slots.is_empty() || expected.values().any(Option::is_some) "
            "{ return Err(InvalidChain); } total += proof.lookups.len(); cursor = *next; } "
            "if cursor != *end || total != *components { return Err(InvalidChain); } Ok(attempts)",
            "pub fn checked_inventory(", "let attempts = self.checked_chain(quota)?;",
            "self.markers.as_chunks::<3>().0.iter().enumerate()", "for start in &self.starts[stage[0].0..stage[2].0]",
            "slot: start.job,", "prefixes: report.prefixes.clone(),",
            "passed: report.passing_nonces.iter().map(Option::is_some).collect(),",
            "winner: report.position(report.winner).0,", "counts: self.counts, searches,",
            "pub fn checked_attempts(",
            "for s in &self.starts", "s.report.ok_or(Incomplete)?", "s.verification.ok_or(Incomplete)?",
            "seed != &s.seed", "check >= end", "claimed[check]", "claimed[end]",
            "nonce == report.winner", "claimed[check] = true;", "claimed[end] = true;",
            "1..=Worker::MAX_WORKER_SIZE", "report.prefixes.len() != workers",
            "report.passing_nonces.len() != workers", "report.passing_nonces.contains(&Some(report.winner))",
            "worker != i || k.checked_add(1) != Some(report.prefixes[i])",
            "Role::Lookup if serial => attempts.lookups += 1,", "Role::Whir => attempts.whir += 1,",
            "Role::Memory(Some(components)) if s.bits == 19 && components > 0",
            "attempts.memory.push(MemoryAttempt", "_ => return Err(InvalidRole),",
            "roles.insert(s.seed.0, tag).is_some_and(|old| old != tag)",
            "for (i, event) in self.events.iter().enumerate()", "if !claimed[i]",
            ".get(&(seed.0, *bits))", "logs.iter().any(|r| r.issued(*nonce))",
            "return Err(UnmatchedVerification);", "if reports != self.starts.len()",
            "let report = Search { bits, prefixes, passing_nonces, winner, }; "
            "let _ = push(|| Event::Search { seed: *seed, report: report.clone(), }); LAST_SEARCH.set(Some(report));",
            "passing_candidates: PASSING_CANDIDATES[pow_bits as usize].load(Relaxed),",
            "fn candidate(", "increment(&CANDIDATES[pow_bits as usize]);",
            "fn passing_candidate(pow_bits: u32) { increment(&PASSING_CANDIDATES[pow_bits as usize]); }",
            "fn verification<const REDUCED_ROUNDS: bool>", "if !REDUCED_ROUNDS",
            "increment(&VERIFICATIONS[pow_bits as usize]); "
            "return push(|| Event::Verification { seed: *seed, nonce, bits: pow_bits, });",
            "fn search_pow(", "audit::start(seed, pow_bits, worker, audit::owners::Source::Other, || { ROLE.get() });",
            "Self::run_pow(seed, pow_bits, worker)", "fn search_pow_for_memory(",
            "Self::search_pow_for_registered_memory(seed, pow_bits, worker, _components, None)",
            'Self::run_pow(seed, pow_bits, worker)', 'pub fn search_pow_for_registered_memory(',
            'audit::start( seed, pow_bits, worker, audit::owners::Source::Memory(owner), || Role::Memory(components()), );',
            "Self::run_pow(seed, pow_bits, worker)", "fn run_pow(",
            "assert!(pow_bits <= 32);", "Self::prepare_pow_search(seed);",
            "if pow_bits <= BLAKE2S_ROUNDS_PER_INVOCAITON.trailing_zeros() { "
            "return Self::search_pow_serial_from_prepared(", "Self::search_pow_parallel_from_prepared(",
            "base_input[..BLAKE2S_DIGEST_SIZE_U32_WORDS].copy_from_slice(&seed.0);",
            "fn search_pow_serial_from_prepared(",
            "let threshold = Self::pow_threshold(pow_bits);",
            'let launch = audit::packets::current();',
            "for challenge in 0u64..(BLAKE2S_NO_RESULT - 1) { if Self::pow_challenge_matches( "
            '&mut input, &initial_state, challenge, threshold, #[cfg(feature = "pow_audit")] (launch, 0), ) {',
            "let answer = Self::finalize_pow_result(seed, challenge, pow_bits);",
            '#[cfg(feature = "pow_audit")] if !REDUCED_ROUNDS { '
            "audit::record( seed, pow_bits, vec![challenge + 1], vec![Some(challenge)], challenge, ); } return answer;",
            "fn search_pow_parallel_from_prepared(", "AtomicU64::new(BLAKE2S_NO_RESULT)",
            "let threshold = Self::pow_threshold(pow_bits);",
            "let pow_rounds_per_invocation = BLAKE2S_ROUNDS_PER_INVOCAITON as u64;",
            "let num_workers = worker.num_cores as u64;", "let mut prefixes = vec![0u64; worker.num_cores];",
            "let mut passing_nonces = vec![None; worker.num_cores];",
            "let launch = audit::packets::current();",
            "let mut records = prefixes.iter_mut().zip(&mut passing_nonces);", "for worker_idx in 0..num_workers",
            "let (issued, passing_nonce) = records.next()", "Worker::smart_spawn(",
            "for round_idx in 0..((BLAKE2S_NO_RESULT - 1) / num_workers / pow_rounds_per_invocation)",
            "let base = (worker_idx + round_idx * num_workers) * pow_rounds_per_invocation;",
            "let poll = || result.load(Ordering::Relaxed);",
            "let observed = audit::packets::atomic(launch, worker_idx, base, false, poll);",
            "let observed = poll();",
            'cfg(feature = "deterministic_pow")] if observed <= base { break; }',
            'cfg(not(feature = "deterministic_pow"))] '
            'if observed != BLAKE2S_NO_RESULT { break; }',
            "pow_rounds_per_invocation.min((BLAKE2S_NO_RESULT - 1) - base);",
            "for j in 0..rounds_this_invocation { let challenge_u64 = base + j; "
            '#[cfg(feature = "pow_audit")] if !REDUCED_ROUNDS { '
            '*issued = issued.checked_add(1).expect("PoW audit prefix overflow"); } '
            # Every matching worker records its nonce before either winner update.
            "if Self::pow_challenge_matches( &mut input, &initial_state, challenge_u64, threshold, "
            '#[cfg(feature = "pow_audit")] (launch, worker_idx), ) { '
            '#[cfg(feature = "pow_audit")] if !REDUCED_ROUNDS { *passing_nonce = Some(challenge_u64); } '
            '#[cfg(feature = "deterministic_pow")] let publish = || result.fetch_min(challenge_u64, Ordering::Relaxed);',
            'cfg(not(feature = "deterministic_pow"))] let publish = || match result.compare_exchange( '
            'BLAKE2S_NO_RESULT, challenge_u64, Ordering::Relaxed, Ordering::Relaxed, ) { '
            'Ok(old) | Err(old) => old, };',
            'audit::packets::atomic( launch, worker_idx, challenge_u64, true, publish, );',
            'publish(); return;',
            "let challenge_u64 = result.load(Ordering::Relaxed);",
            "let answer = Self::finalize_pow_result(seed, challenge_u64, pow_bits);",
            '#[cfg(feature = "pow_audit")] if !REDUCED_ROUNDS { '
            "audit::record(seed, pow_bits, prefixes, passing_nonces, challenge_u64); } answer",
            "fn pow_challenge_matches(",
            '#[cfg(feature = "pow_audit")] if !REDUCED_ROUNDS { audit::candidate(threshold.leading_zeros()); }',
            "input[BLAKE2S_DIGEST_SIZE_U32_WORDS] = challenge_u64 as u32;",
            "input[BLAKE2S_DIGEST_SIZE_U32_WORDS + 1] = (challenge_u64 >> 32) as u32;",
            'let ticket = if REDUCED_ROUNDS { None } else { audit::packets::issue(origin.0, origin.1, input) };',
            "round_function_full_rounds(&mut state, input);",
            "CONFIGURED_IV[0] ^ state[0] ^ state[8]; let passed = word_to_test <= threshold; "
            '#[cfg(feature = "pow_audit")] if let Some(id) = ticket { '
            "audit::packets::complete(id, word_to_test, passed); } "
            '#[cfg(feature = "pow_audit")] if !REDUCED_ROUNDS && passed { '
            "audit::passing_candidate(threshold.leading_zeros()); } passed }",
            "fn finalize_pow_result(", "Self::verify_pow(&mut new_seed, challenge_u64, pow_bits);")

    ordered(source("transcript/src/pow/audit/packets.rs"), "post-capture CPU value replay",
            "pub fn capture_probes", "super::capture_inner(max_events, Some(max_probes), run)",
            "log.checked_attempts()?;", "capture.check()?;", "capture.check_values()?;",
            "Ok((value, capture))", "fn work_digest(", "let mut input = [0; 10];",
            "input[..8].copy_from_slice(&seed.0);", "input[8] = lo;", "input[9] = hi;",
            "crate::Blake2sTranscript::<false>::commit_initial(&input).0",
            "fn check_values(&self)", "for obs in &self.observations", "match *obs",
            "Observation::Probe", "packet: [_, lo, hi, raw, flag]", "self.log.starts.get(start)",
            "work_digest(&launch.seed, lo, hi)[0]", "u32::MAX.checked_shr(launch.bits).unwrap_or(0)",
            "launch.bits > 32 || raw != word || flag != u32::from(word <= threshold)",
            "return Err(Incomplete);", "Observation::Digest { event, words }",
            "let Some(Event::Verification { seed, nonce, bits }) = self.log.events.get(event)",
            "return Err(Incomplete);", "*bits > 32",
            "words != work_digest(seed, *nonce as u32, (*nonce >> 32) as u32)", "return Err(Incomplete);")
    ordered(source("transcript/src/blake2s.rs"), "initial transcript digest",
            "pub fn commit_initial(input: &[u32]) -> Seed", "DelegatedBlake2sState::new();",
            "Self::commit_inner(&mut hasher, input, &mut offset);", "Self::flush(&mut hasher, offset);",
            "Seed(hasher.read_state_for_output())")
    ordered(source("transcript/src/pow/audit/packets.rs"), "CPU probe observation",
            "fn atomic(", "let mut slot = ACTIVE.lock().unwrap();", "let old = op();",
            "Observation::Publish {", "previous: old,", "Observation::Poll {", "observed: old,",
            "fn issue(", "rec.left == 0", "s.seed.0 != input[..8]", "rec.left -= 1;",
            "packet: [worker, input[8], input[9], 0, u32::MAX]",
            "fn complete(", "packet[3] = word;", "packet[4] = u32::from(passed);",
            "rec.observations.push(Observation::Complete(id));",
            "fn digest(", "rec.observations.push(Observation::Digest { event, words });",
            "fn capture_probes", "log.checked_attempts()?;", "capture.check()?;",
            "fn poll(", "observed != self.result", "count != l.until", "observed <= base",
            "fn publish(", "l.success.take() != Some(nonce)", "previous != self.result",
            "self.result = previous.min(nonce);", "fn finished(", "self.result == report.winner",
            "pending.insert((start, worker), pos).is_some()", "report.position(nonce) != (lane, *local)",
            "pass != u32::from(word <= threshold)",
            "pass != u32::from(report.passing_nonces[lane] == Some(nonce))",
            "winners[start].replace(word).is_some()",
            "pending.remove(&(*start, packet[0])) != Some(id)",
            "let first = winners[start].ok_or(Incomplete)?;",
            "digests.get(v) != Some(&Some(first))", "digests[event] = Some(words[0]);",
            "!pending.is_empty()", "lanes != &report.prefixes || !controls[i].finished(report)")
    ordered(source("transcript/examples/ff09_probes.rs"), "public FF09 probe export",
            "Full::commit_initial(&message)", "capture_probes(2, 1 << 22, ||",
            "transcript::TranscriptState::<false>::new(advanced);",
            "let used = if bits == 19 { 42 } else { 12 };",
            "state .iterator() .take(if bits == 19 { 48 } else { 16 }) .enumerate()",
            "draw.write_all(&word.to_le_bytes())?;",
            "if (1..=used).contains(&i)",
            "BabyBearField::from_raw_repr_with_reduction(word).as_u32_raw_repr_reduced()",
            "reduced.write_all(&raw.to_le_bytes())?;", "state.into_seed().0",
            "last.write_all(&word.to_le_bytes())?;",
            "for (index, entry) in trace.observations().iter().enumerate()",
            "trace.verification(index).unwrap()", "reads.write_all(&word.to_le_bytes())?;",
            "events.write_all(&word.to_le_bytes())?;",
            "for word in packet", "out.write_all(&word.to_le_bytes())?;")
    ordered(source("transcript/src/pow/audit/packets.rs"), "FF09 verification packet",
            "pub fn verification(", "Observation::Digest { event, words }",
            "Event::Verification { seed, nonce, bits }", "out[..8].copy_from_slice(&seed.0);",
            "out[8] = *nonce as u32;", "out[9] = (*nonce >> 32) as u32;", "out[10] = *bits;",
            "out[11..].copy_from_slice(words);")

    # GPU lookup only. The execution prover still derives the memory challenge on the host.
    ordered(source("gpu/core/src/primitives/field/baby_bear.rs"), "GPU lookup lanes",
            "type Ext6Field = BabyBearExt6;", "type E4 = Ext6Field;", "assert!(EXT_WORDS == 6")
    ordered(source("gpu/circuit_prover/src/baby_bear/orchestration/stage1_forward.rs"), "GPU lookup work",
            "transcript_commit_initial_chunked(&mut d_seed, chunks, stream)?;", "context.alloc(2,",
            "prover_config.lookup_challenges_pow_bits::<BF, E4, Blake2sTranscript>(compiled_circuit);",
            "schedule_draw_e4_challenges_with_pow( &mut d_seed, &mut d_lookup_challenges, "
            "lookup_pow_bits, lookup_nonce_dst, context, )?;")
    ordered(source("gpu/whir/src/baby_bear/pow.rs"), "GPU lookup winner",
            "fn schedule_draw_e4_challenges_with_pow(", "if pow_bits > 0 {",
            "blake2s_pow( device_seed, pow_bits, nonce_slab_dst, &mut counter[0], stream, )?; } else {",
            "memory_set_async(nonce_slab_dst.transmute_mut::<u8>(), 0, stream)?; } }",
            "transcript_pow_update(device_seed, &nonce_as_u32[..2], stream)?;", "let e4_words = count * EXT_WORDS;",
            "transcript_squeeze(device_seed, &mut d_raw, stream)?;", "reduce_raw_words_to_e4(&d_raw[1..1 + e4_words],")
    ordered(source("gpu/core/src/primitives/utils.rs"), "warp width",
            "LOG_WARP_SIZE: u32 = 5;", "WARP_SIZE: u32 = 1 << LOG_WARP_SIZE;")
    ordered(source("gpu/hash/src/pow.rs"), "warp steps", "fn pow_chunk_steps(", "threads = blocks as u64 * 128;",
            "expected_per_thread = (1u64 << bits.min(63)) / threads;", "(expected_per_thread / 32).clamp(1, 32) as u32")
    ordered(source("gpu/hash/src/blake2s/transcript.rs"), "GPU launch", "Blake2sPow, ab_blake2s_pow_kernel(",
            "fn blake2s_pow(", "assert!((1..=32).contains(&bits_count));",
            "memory_set_async(result.transmute_mut(), 0xff, stream)?;",
            'if cfg!(feature = "deterministic_pow") { memory_set_async(counter.transmute_mut(), 0, stream)?;',
            "BLOCK_SIZE: u32 = WARP_SIZE * 4;", "MultiProcessorCount", "Blake2sPowFunction::default();",
            "max_active_blocks_per_multiprocessor(", "let num_blocks = (mpc * max_blocks) as u32;",
            "CudaLaunchConfig::basic(num_blocks, BLOCK_SIZE, stream);", "max_nonce: u64::MAX,",
            "chunk_steps: pow_chunk_steps(bits_count, num_blocks),", "kernel_function.launch(&config, &args)")
    ordered(source("gpu/hash/native/hash.cu"), "GPU entry", "void ab_blake2s_pow_kernel(",
            "pow_search(seed, bits_count, max_nonce, chunk_steps, counter, result);")
    ordered(source("gpu/hash/native/hash.cuh"), "GPU work predicate", "ROUNDS = 10;", "STATE_SIZE = 8;",
            "void pow_search(", "digest_mask = 0xffffffff << 32 - bits_count;", "m_u64[i] = seed[i];",
            "m_u64[STATE_SIZE / 2] = nonce;", "compress<true>(state, t, m_u32, STATE_SIZE + 2);",
            "return !(state[0] & digest_mask);",
            "pow_search_detail::search<pow_search_detail::COUNTER_SEARCH, true, false>")
    ordered(source("gpu/hash/native/pow_search.cuh"), "GPU counter and grid search",
            "#ifdef AB_DETERMINISTIC_POW constexpr bool COUNTER_SEARCH = true; "
            "#else constexpr bool COUNTER_SEARCH = false;",
            "STOP = u64{1} << 63;", "if constexpr (COUNTER)", "lane = threadIdx.x & 31;",
            "if (predicate(nonce)) { atomicMin(result_ptr,", "hit = true;",
            "chunk = static_cast<u64>(chunk_steps) * 32;",
            "if (lane == 0) index = atomicAdd(counter_ptr, 1ull);", "index = __shfl_sync(0xffffffffu, index, 0);",
            "start = index * chunk; if (index >= STOP || __umul64hi(index, chunk) != 0 || start >= max_nonce) return;",
            "limit = max_nonce - start;", "if (FULL_CHUNK && limit >= chunk)",
            "step < chunk_steps; step++) try_nonce(start + step * 32 + lane);",
            "offset = step * 32 + lane; if (offset < limit) try_nonce(start + offset);",
            "if (__any_sync(0xffffffffu, hit)) { if (lane == 0) "
            "atomicMax(counter_ptr, static_cast<unsigned long long>(STOP)); return;",
            "nonce = threadIdx.x + blockIdx.x * blockDim.x; stride = blockDim.x * gridDim.x;",
            "while (nonce < max_nonce) { if (predicate(nonce)) { atomicCAS(result_ptr, UINT64_MAX,",
            "if (published() != UINT64_MAX) return;", "nonce += stride;")
    print("PASS CPU memory and lookup search sites, GPU lookup launch and both CUDA search branches")


def check_layout(data):
    rust = data[GKR].decode()
    lines = rust.splitlines(keepends=True)
    first = "".join(lines[7027:7093])
    for j in range(20):
        i, n = 23 - j, 4 + j
        actual = "".join(lines[7027 + 66 * j:7093 + 66 * j])
        generated = (first.replace("23usize", f"{i}usize")
                     .replace("INDICES_23", f"INDICES_{i}").replace("LAYER 23", f"LAYER {i}")
                     .replace("I, E, 4usize", f"I, E, {n}usize")
                     .replace("fc_len = 4usize", f"fc_len = {n}usize"))
        require(actual == generated, f"unexpected layer {i} body")

    def array(label):
        values = re.findall(r"const " + label + r": [^=]*= \[(.*?)\];", rust, re.S)
        return [[int(i) for i in re.findall(r"(\d+)usize", x)] for x in values]

    for i in range(4, 24):
        expected = [6, 7, 0, 1, 2, 3, 4, 5, 8, 9] if i == 4 else list(range(10))
        require(array(f"DIM_REDUCE_INDICES_{i}") == [expected], f"dimension map {i}")
    rows = array("DESCS")
    require(len(rows) == 4, "main descriptors")
    for i, (row, end) in enumerate(zip(rows, [72, 25, 16, 10])):
        out = []
        for j in range(0, len(row), 3):
            n, a, b = row[j:j + 3]
            require(n in (1, 2), "unexpected descriptor")
            out.extend([a, b][:n])
        require(out == list(range(end)), f"claim ordering {i}")
    require(array("EXTRA_POS") == [[k for i in range(40) for k in (8 + i, i)]], "layer 1 merge")
    kinds, positions = array("LAYOUT_KIND")[0], array("LAYOUT_POS")[0]
    indices = [k * 111 + p for k, p in zip(kinds, positions)]
    order = [111, 112, 58, 59, 113, *range(60, 67), 114, 115, *range(67, 91),
             *range(58), *range(116, 126), *range(91, 111)]
    require(len(kinds) == len(positions) and indices == order, "layer 0 merge")
    print("PASS 20 normalized 66-line Rust layer bodies and index permutations")
    print("PASS 4 main claim selectors and 2 cached evaluation merge orders")

    nd = [s.strip() for s in lines[6848:9480] if "nd_source" in s]
    sequence = [
        "read_and_verify_pow::<I>(ts, LOOKUP_CHALLENGES_POW_BITS, nd_source);",
        ".data_write(i, read_reduced_field_el::<I>(nd_source).as_u32_raw_repr());",
    ]
    for i in range(23, -1, -1):
        sequence.extend([
            "nd_source,",
            "eval_buf.data_write(i, read_reduced_field_el::<I>(nd_source).as_u32_raw_repr());",
        ])
        if i in (1, 0):
            sequence.append("read_reduced_field_el::<I>(nd_source).as_u32_raw_repr(),")
    sequence.append("read_and_verify_pow::<I>(ts, BATCHED_PROXIMITY_POW_BITS, nd_source);")
    require(nd == sequence, "unaccounted for or reordered source access in verify_gkr")
    main = "".join(lines[8347:9398])
    require(main.count("let next_batching = draw_single_field_el(ts);") == 4, "main draw schedule")
    require(main.count("ts.commit(&mut eval_buf, data_words);") == 2, "base schedule")
    commit = "ts.commit(&mut eval_buf, data_words + NUM_EXTRA_EVALS * EXT_DEGREE);"
    require(main.count(commit) == 2, "cache evaluation schedule")
    print("PASS", len(sequence), "ordered nd_source references, 4 main commitment and draw sites")
    reads = [i for i, row in enumerate(data[WHIR].splitlines()[110:358], 111) if b"nd_source" in row]
    require(reads == [124, 148, 161, 164, 165, 254, 271, 288, 303, 317, 331], "initial WHIR reads")
    print("PASS initial WHIR opening roles and ordered reader sites")
    check_blake(data)


def check_blake(data):
    rust = data["blake2s_u32/src/lib.rs"].decode()
    lean = (ROOT / "proofs" / "NativeUnifiedHash.lean").read_text()

    def iv(text):
        return re.findall("0x[0-9A-Fa-f]{8}", text)[:8]

    def sigmas(text, start, end):
        return list(map(int, re.findall(r"\b\d+\b", text.split(start, 1)[1].split(end, 1)[0])))

    require(len(iv(rust)) == 8 and iv(rust) == iv(lean), "BLAKE IV")
    matrix = sigmas(rust, "; 10] = [", "];")
    require(len(matrix) == 160 and matrix == sigmas(lean, "Array (Array Nat) := #[", "def rotr"),
            "BLAKE sigma")
    flag = b"pub const USE_REDUCED_BLAKE2_ROUNDS: bool = false;"
    require(flag in data["prover/src/definitions/mod.rs"], "ten-round requirement")
    print("PASS ten-round alias, BLAKE IV and 160 permutation indices")


if __name__ == "__main__":
    extract(Path(sys.argv[1]))
