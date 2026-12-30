#!/usr/bin/env python3
"""Read-only FF09 v33 reduced-continuation source check. Python 3.9+, stdlib.

    python3 check_reduced_continuation.py ROOT [--lean PATH] [--require-schedules]

ROOT is a materialized zksync-airbender tree. Read its working files, including
uncommitted edits. Never consult HEAD, run the project, or write to the tree.
Default Lean path: ROOT/cs_formal_verification/syscoin/proofs/
NativeWorkReducedContinuation.lean. A relative override is relative to the CWD.
For full comparison use --require-schedules. Without it, any of the three
schedule companions absent under ROOT are reported, even with a Lean override.

Source grammar: 0129a8ab5e32e68a8556fc345aaeca33f88abdf0.
Inputs per family: verifier/src/generated/<kind>/native140/{mod,constants,
gkr,whir}.rs. Schedule companions in proofs/: NativeWorkAppDenseWhir.lean,
NativeWorkWidths.lean and NativeUnifiedLayers.lean. If DenseWhir is absent,
only its unexposed work widths and coset logs use explicit FF09 parameters.
The six Rust rows are always reconstructed from their respective sources.

The recognizer derives every Main and Spec literal independently of Lean,
checks descriptor expansion, and compares in order, including unused tuple
slots. Invariant templates check the generated loops and Lean definitions
that consume these tables. Unknown spellings in checked forms can fail even
for equivalent implementations. Assumes normal module/name resolution,
imported primitives (including the external BLAKE_MODE
multiproof policy), Lean's type checking and the registered fixed front.
No Rust or Lean evaluation, execution evidence or soundness conclusion.
Unrelated code or matching edits on both sides need independent review.
No source digest is an acceptance input.

Suggested negative controls, one edit per disposable copy, in each family:
swap DESCS rows or change padding, change a gate operand/mask or Horner arm,
change a raw field literal or a zero-length column start, reverse a sign on
a permutation term, swap layout entries or a DIM_REDUCE_INDICES pair, alter
a stack slot/gamma offset in just one branch, change an OOD bit or a query
width, or swap two Lean fields, stages or operations. Also exercise EXTRA_POS
on shift/1 and mem/2, the split shift coefficients and mem's 1-x. Expect a
nonzero exit in each case. Comments alone should pass.
"""

import argparse
import re
import sys
from pathlib import Path


class Mismatch(ValueError):
    """A required production, value, or correspondence was absent."""


def require(cond, msg):
    if not cond:
        raise Mismatch(msg)


FAMILIES = (
    ("alu", "add_sub_lui_auipc_mop", "add"),
    ("jump", "jump_branch_slt", "jump"),
    ("shift", "shift_binop", "shift"),
    ("mem", "mem_word_only", "mem"),
)
PROOFS = Path("cs_formal_verification/syscoin/proofs")
LEAN_FILE = "NativeWorkReducedContinuation.lean"
PRIME = 2013265921
R = (1 << 32) % PRIME  # raw BabyBear Montgomery representation of one
EXT = 6
DIGEST = 8
MAIN_ROUNDS = 24
COMPRESSION = [(23 - j, 4 + j) for j in range(20)]


def compact(s):
    return "".join(s.split())


def ls(xs):
    return "[" + ",".join(map(str, xs)) + "]"


def mk(*xs):
    return "⟨" + ",".join(map(str, xs)) + "⟩"


_STRING = re.compile(r'r(?P<hash>\#*)"(?s:.*?)"(?P=hash)|"(?:[^"\\]|\\.)*"')
_TOKEN = re.compile(r'"(?:[^"\\]|\\.)*"|[\w]+[\x27]*|\S')


def clean(src, lean=False):
    """Blank comments in place, respecting nesting and quoted strings."""
    line, start, end = ("--", "/-", "-/") if lean else ("//", "/*", "*/")
    special = re.compile(r'\br\#*"|"|' + re.escape(line) + "|" + re.escape(start))
    delim = re.compile(re.escape(start) + "|" + re.escape(end))
    pieces = []
    i = 0
    while True:
        m = special.search(src, i)
        if not m:
            pieces.append(src[i:])
            break
        j = m.start()
        pieces.append(src[i:j])
        if m[0] == line:
            i = src.find("\n", j)
            if i < 0:
                break
        elif m[0] == start:
            level, i = 1, m.end()
            while level:
                d = delim.search(src, i)
                require(d, "unterminated comment")
                level += 1 if d[0] == start else -1
                i = d.end()
        else:
            s = _STRING.match(src, j)
            require(s, "unterminated string")
            pieces.append(s[0])
            i = s.end()
            continue
        pieces.append(re.sub(r"[^\n]", " ", src[j:i]))
    return "".join(pieces)


def same(actual, expected, where):
    """Compare lexical units in order and show the first difference."""
    a, e = _TOKEN.findall(actual), _TOKEN.findall(expected)
    if a == e:
        return
    i = next((j for j, pair in enumerate(zip(a, e)) if pair[0] != pair[1]),
             min(len(a), len(e)))
    context = " ".join(e[max(0, i-9):i])
    raise Mismatch(f"{where}, token {i+1} after {context!r}: "
                   f"expected {' '.join(e[i:i+8]) or '<end>'!r}, "
                   f"got {' '.join(a[i:i+8]) or '<end>'!r}")


def one(pattern, src, where):
    hits = list(re.finditer(pattern, src, re.S))
    require(len(hits) == 1, f"{where}: expected one occurrence, got {len(hits)}")
    return hits[0]


def declaration(src, name):
    m = one(r"\bconst\s+" + re.escape(name) + r"\s*:", src, name)
    d = re.match(r"\s*(\[[^\[\]]+\]|\w+)\s*=\s*(\[[^\[\]]*\]|\w+)\s*;",
                 src[m.end():])
    require(d, f"{name}: expected literal declaration")
    return d[1], d[2], src[m.start():m.end()+d.end()]


def number(text, ty, where):
    m = re.fullmatch(r"(0|[1-9][0-9]*)" + re.escape(ty), text.strip())
    require(m, f"{where}: expected decimal {ty}, got {text[:80]!r}")
    value = int(m[1])
    require(value < (1 << 32), f"{where}: outside u32 range")
    return value


def scalar(src, name):
    ty, rhs, _ = declaration(src, name)
    expected = "u32" if name.endswith("POW_BITS") or name == "TRACE_LEN_LOG2" else "usize"
    require(ty == expected, f"{name}: expected {expected}, got {ty}")
    return number(rhs, ty, name)


_TUPLES = {
    "SC_DESCS": ("usize", "u32", "usize", "usize"),
    "SC_TERMS": ("u32", "usize"),
    "VL_COLS": ("u32", "usize", "usize"),
    "VL_TERMS": ("u32", "usize"),
}


def arr(src, name, n=1):
    """Type, literal suffix, tuple width and declared length all matter."""
    typ, rhs, _ = declaration(src, name)
    ty = "u32" if name.endswith("POW_BITS") else "usize"
    types = _TUPLES.get(name, (ty,) * n)
    item = "(" + ",".join(types) + ")" if n > 1 else ty
    size = re.fullmatch(r"\[" + re.escape(item) + r";([0-9]+)(?:usize)?\]", compact(typ))
    require(size and len(types) == n, f"{name}: unexpected array type {typ!r}")
    require(rhs.startswith("[") and rhs.endswith("]"), f"{name}: bad literal")
    pattern = r"\s*,\s*".join(r"((?:0|[1-9][0-9]*)" + t + ")" for t in types)
    if n > 1:
        pattern = r"\(\s*" + pattern + r"\s*\)"
    row = re.compile(pattern + r"\s*(?:,\s*|$)")
    rest = rhs[1:-1].strip()
    out = []
    i = 0
    while i < len(rest):
        m = row.match(rest, i)
        require(m, f"{name}[{len(out)}]: malformed row near {rest[i:i+80]!r}")
        values = [number(s, t, name) for s, t in zip(m.groups(), types)]
        out.append(values[0] if n == 1 else values)
        i = m.end()
    require(len(out) == int(size[1]), f"{name}: declared {size[1]}, read {len(out)}")
    return out


def brace_end(s, at):
    require(s[at:at+1] == "{", "expected opening brace")
    depth = 0
    for m in re.finditer(r'"(?:[^"\\]|\\.)*"|[{}]', s[at:]):
        if m[0] == "{":
            depth += 1
        elif m[0] == "}":
            depth -= 1
            if not depth:
                return at + m.end()
    raise Mismatch("unterminated block")


def function(src, name):
    m = one(r"\b(?:unsafe\s+)?fn\s+" + re.escape(name) + r"\b", src, name)
    return src[m.start():brace_end(src, src.index("{", m.end()))]


def interior(fn):
    return fn[fn.index("{")+1:-1].strip()


# Rows in this table describe the generated dispatch, not any family data.
# The input count also determines the required zero padding in [usize; 4].
gate_types = {
    "Copy": ("copy", 1, 1),
    "Product": ("product", 2, 1),
    "MaskToIdentity": ("mask", 2, 1),
    "UnbalancedProduct": ("unbalanced", 2, 1),
    "LookupInitialPair": ("initial", 2, 2),
    "LookupWithSetup": ("setup", 3, 2),
    "LookupUnbalanced": ("mixed", 3, 2),
    "LookupAggregatePair": ("aggregate", 4, 2),
    "LookupInitialWithCachedDenominators": ("cached", 4, 2),
}


def gate_batch(value):
    return """{
        let mut h = VALUE;
        field_ops::add_assign_product(&mut h, &acc[j], &batch_base);
        acc[j] = h;
    }""".replace("VALUE", value)


def gate_dispatch():
    """Specify the entire shared traversal, including unused match arms."""
    formulas = {
        "Copy": """
            let val = evals.get_unchecked(idx[0])[j];""",
        "Product": """
            let mut val = evals.get_unchecked(idx[0])[j];
            let vb = evals.get_unchecked(idx[1])[j];
            field_ops::mul_assign(&mut val, &vb);""",
        "MaskToIdentity": """
            let mut val = evals.get_unchecked(idx[0])[j];
            let mask_val = evals.get_unchecked(idx[1])[j];
            field_ops::sub_assign_base(&mut val, &BabyBearField::ONE);
            field_ops::mul_assign(&mut val, &mask_val);
            field_ops::add_assign_base(&mut val, &BabyBearField::ONE);""",
        "UnbalancedProduct": """
            let mut val = evals.get_unchecked(idx[0])[j];
            let vi = evals.get_unchecked(idx[1])[j];
            field_ops::mul_assign(&mut val, &vi);""",
        "LookupInitialPair": """
            let mut bg = evals.get_unchecked(idx[0])[j];
            let mut dg = evals.get_unchecked(idx[1])[j];
            field_ops::add_assign(&mut bg, &lookup_additive_challenge);
            field_ops::add_assign(&mut dg, &lookup_additive_challenge);
            let mut num = bg;
            field_ops::add_assign(&mut num, &dg);
            let mut den = bg;
            field_ops::mul_assign(&mut den, &dg);
            let out0 = num; let out1 = den;""",
        "LookupWithSetup": """
            let mut bg = evals.get_unchecked(idx[0])[j];
            let mut dg = evals.get_unchecked(idx[2])[j];
            let mut cb = evals.get_unchecked(idx[1])[j];
            field_ops::add_assign(&mut bg, &lookup_additive_challenge);
            field_ops::add_assign(&mut dg, &lookup_additive_challenge);
            field_ops::mul_assign(&mut cb, &bg);
            let mut num = dg;
            field_ops::sub_assign(&mut num, &cb);
            let mut den = bg;
            field_ops::mul_assign(&mut den, &dg);
            let out0 = num; let out1 = den;""",
        "LookupUnbalanced": """
            let a_val = evals.get_unchecked(idx[0])[j];
            let b_val = evals.get_unchecked(idx[1])[j];
            let mut r_g = evals.get_unchecked(idx[2])[j];
            field_ops::add_assign(&mut r_g, &lookup_additive_challenge);
            let mut num = a_val;
            field_ops::mul_assign(&mut num, &r_g);
            field_ops::add_assign(&mut num, &b_val);
            let mut den = b_val;
            field_ops::mul_assign(&mut den, &r_g);
            let out0 = num; let out1 = den;""",
        "LookupAggregatePair": """
            let a_val = evals.get_unchecked(idx[0])[j];
            let b_val = evals.get_unchecked(idx[1])[j];
            let c_val = evals.get_unchecked(idx[2])[j];
            let d_val = evals.get_unchecked(idx[3])[j];
            let mut num = a_val;
            field_ops::mul_assign(&mut num, &d_val);
            let mut cb_tmp = c_val;
            field_ops::mul_assign(&mut cb_tmp, &b_val);
            field_ops::add_assign(&mut num, &cb_tmp);
            let mut den = b_val;
            field_ops::mul_assign(&mut den, &d_val);
            let out0 = num; let out1 = den;""",
        "LookupInitialWithCachedDenominators": """
            let a_val = evals.get_unchecked(idx[0])[j];
            let mut b_cd = evals.get_unchecked(idx[1])[j];
            let c_val = evals.get_unchecked(idx[2])[j];
            let mut d_cd = evals.get_unchecked(idx[3])[j];
            field_ops::add_assign(&mut b_cd, &lookup_additive_challenge);
            field_ops::add_assign(&mut d_cd, &lookup_additive_challenge);
            let mut ad_cd = a_val;
            field_ops::mul_assign(&mut ad_cd, &d_cd);
            let mut cb_cd = c_val;
            field_ops::mul_assign(&mut cb_cd, &b_cd);
            field_ops::sub_assign(&mut ad_cd, &cb_cd);
            let mut den = b_cd;
            field_ops::mul_assign(&mut den, &d_cd);
            let out0 = ad_cd; let out1 = den;""",
    }
    loop = """while _sg > 0 {
        _sg -= 1;
        let (gt, idx) = unsafe { *SIMPLE_GATES.get_unchecked(_sg) };
        match gt {"""
    for op, (_, _, arity) in gate_types.items():
        loop += "SimpleGateType::" + op + " => { for j in 0..1 {"
        loop += formulas[op]
        loop += gate_batch("val") if arity == 1 else gate_batch("out1") + gate_batch("out0")
        loop += "}}"
    return loop + "}}"


def gate_tokens(s):
    # Keep identifier and literal boundaries even when formatting changes.
    return re.findall(r"[A-Za-z_0-9]+|::|->|=>|-=|\.\.|\S", s)


def gate_rows(body, count):
    """Read all final-step blocks in execution order. Return Lean syntax and
    the output arities and polynomial flags in DESCS order, including zeros.
    The caller selects the function by its full, layer-specific name.
    """
    toks = gate_tokens(body)
    pos = 0
    require(len(toks) >= 3 and re.fullmatch(r"layer_[0-3]_final_step_accumulator", toks[2]),
            "expected a generated final_step_accumulator")
    name = toks[2]

    def peek():
        return toks[pos] if pos < len(toks) else "<end>"

    def error(expected):
        return f"{name} token {pos}: expected {expected}, found {peek()!r}"

    def take(text):
        nonlocal pos
        for token in gate_tokens(text):
            if peek() != token:
                require(False, error(token))
            pos += 1

    def number(suffix, bound=None):
        nonlocal pos
        m = re.fullmatch(r"(0|[1-9][0-9]*)" + suffix, peek())
        require(m, error("decimal " + suffix + " literal"))
        n = int(m[1])
        require(bound is None or n < bound, error(f"value below {bound}"))
        pos += 1
        return n

    def simple():
        take("const SIMPLE_GATES: [(SimpleGateType, [usize; 4]);")
        size = number("usize")
        take("] = [")
        rows, arities = [], []
        while peek() == "(":
            take("(SimpleGateType::")
            op = peek()
            require(op in gate_types, error("simple gate kind"))
            tag, width, arity = gate_types[op]
            take(op + ", [")
            args = []
            for j in range(4):
                if j:
                    take(",")
                args.append(number("usize", count))
            require(not any(args[width:]), f"{name}: nonzero padding in {op} {args}")
            take("]")
            if peek() == ",":
                take(",")
            take(")")
            if peek() != "]":
                take(",")
            rows.append(mk("." + tag, *args))
            arities.append(arity)
        require(size == len(rows) > 0, f"{name}: SIMPLE_GATES length mismatch")
        take("]; let mut _sg = " + str(size) + "usize;")
        take(gate_dispatch())
        return ".simple " + ls(rows), arities

    def field():
        take("BabyBearField::from_reduced_raw_repr(")
        value = number("u32", PRIME)
        take(")")
        return value

    def index():
        take("evals.get_unchecked(")
        value = number("usize", count)
        take(")[j]")
        return value

    def poly():
        take("for j in 0..1 { let val = { let mut val = BabyBearExt6::from_base(")
        c = field()
        take(");")
        code = []
        # A nested scope loads exactly one inner value and contributes
        # exactly one product. Linear terms update val directly.
        inner = False
        while peek() != "val":
            if not inner and peek() == "{":
                take("{ let mut inner =")
                code.append(f".load {index()}")
                take(";")
                inner = True
                continue
            take("field_ops::")
            op = peek()
            target = "inner" if inner else "val"
            if op == "add_assign_product" and inner:
                take("add_assign_product(&mut val, &inner, &")
                code.append(f".finish {index()}")
                take(",); }")
                inner = False
            elif op == "mul_assign_by_base" and inner:
                take("mul_assign_by_base(&mut inner, &")
                code.append(f".scale {field()}")
                take(",);")
            elif op == "negate" and inner:
                take("negate(&mut inner);")
                code.append(".neg")
            elif op == "add_assign_product_with_base":
                take("add_assign_product_with_base(&mut " + target + ", &")
                idx = index()
                take(", &")
                tag = "scaled" if inner else "term"
                code.append(f".{tag} {idx} {field()}")
                take(",);")
            elif op in ("add_assign", "sub_assign"):
                take(op + "(&mut " + target + ", &")
                tags = ("plus", "minus") if inner else ("add", "sub")
                code.append("." + tags[op == "sub_assign"] + " " + str(index()))
                take(");")
            else:
                require(False, error("generated polynomial operation on " + target))
        require(not inner, error("end of product scope"))
        take("val }; " + gate_batch("val") + "}")
        return ".poly " + mk(c, ls(code)), [1]

    take("unsafe fn " + name + """(
        evals: &[[BabyBearExt6; 1]],
        batch_base: BabyBearExt6,
        lookup_additive_challenge: BabyBearExt6,
        _lookup_alpha: BabyBearExt6,
        _linearization_challenges: &[BabyBearExt6],
        _permutation_argument_additive_part: BabyBearExt6,
        _address_high_bits_shift: u32,
        _inits_and_teardowns_top_bits: &[u32],
    ) -> [BabyBearExt6; 2] {
        let mut acc = [BabyBearExt6::ZERO; 2];""")
    blocks, groups = [], []
    while peek() == "{":
        take("{")
        block, outputs = simple() if peek() == "const" else poly()
        take("}")
        blocks.append(block)
        groups.append(outputs)
    take("acc }")
    require(pos == len(toks) and blocks, error("nonempty body and exact end"))
    # The accumulator consumes blocks in source order. Its simple loops
    # traverse rows backwards, so reversing blocks restores DESCS order.
    outputs = [n for group in reversed(groups) for n in group]
    polynomials = [block.startswith(".poly ") for block, group in zip(reversed(blocks), reversed(groups))
                   for _ in group]
    return ls(blocks), outputs, polynomials


def cache_slices(name, descs, data):
    """Require an ordered partition, retaining zero-length slices in place."""
    pos = 0
    parts = []
    for row in descs:
        start, size = row[-2:]
        require(start == pos and 0 <= size <= len(data) - pos,
                f"{name} invalid slice ({start}, {size}) at offset {pos}")
        pos += size
        parts.append(data[start:pos])
    require(pos == len(data), f"{name} has unconsumed entries")
    return parts


def cache_rows(stage, count):
    """Parse exactly the interval from layout completion to rebatching.

    Grammar literals check the generated arithmetic and rejection paths.
    Values come from typed Rust arrays or decimal operands at the point of use.
    """
    src = compact(stage)
    head = re.match(r"letinitial_claim=layer_([0-3])_compute_claim\(", src)
    require(head is not None, "missing main layer before cache checks")
    layer = int(head[1])
    merged = "constEXTRA_POS:" in src
    if layer == 0:
        end_layout = "state.prev_claims.push(claim);i+=1;}}"
    elif merged:
        end_layout = "regular_idx+=1;}merged_idx+=1;}}"
    else:
        end_layout = (f"fold_standard_claims::<{count}usize,GKR_ADDRS,GKR_EVAL_BUF>"
                      "(&eval_buf,state.prev_claims);")
    batch = "state.batching_challenge=next_batching;"
    require(src.count(end_layout) == src.count(batch) == 1,
            "missing or ambiguous layout/cache boundary")
    begin = src.index(end_layout) + len(end_layout)
    end = src.index(batch)
    require(begin <= end, "cache checks must precede rebatching")
    body = src[begin:end]
    pos = 0
    targets, lookups, permutations, perm_targets = [], [], [], []

    def take(template):
        # Only @ slots vary. Never skip unknown code between productions.
        nonlocal pos
        pattern = re.escape(compact(template)).replace("@", "(0|[1-9][0-9]*)")
        match = re.compile(pattern).match(body, pos)
        require(match is not None, f"layer {layer} unexpected cache code at "
                f"{pos}, expected {compact(template)[:65]!r}, got {body[pos:pos+65]!r}")
        pos = match.end()
        return tuple(int(x) for x in match.groups())

    def table(name, *types):
        nonlocal pos
        rows = arr(stage, name, len(types))
        ty = types[0] if len(types) == 1 else "(" + ",".join(types) + ")"
        require(src.count("const" + name + ":") == 1, f"ambiguous table {name}")
        take(f"const {name}: [{ty}; {len(rows)}usize] = [")
        # arr validates the typed entries. Also require this exact declaration
        # at the cursor, preventing a shadow or unparsed intervening expression.
        close = body.find("];", pos)
        require(close >= pos and "[" not in body[pos:close] and "]" not in body[pos:close],
                f"malformed cache table {name}")
        pos = close + 2
        return rows

    def index(i):
        require(0 <= i < count, f"cache claim index {i} outside [0,{count})")
        return i

    def raw(v):
        require(0 <= v < PRIME, f"noncanonical raw cache coefficient {v}")
        return v

    def col(constant, *terms):
        return mk(raw(constant), ls(f"({raw(v)},{index(i)})" for v, i in terms))

    def lookup(t, columns):
        targets.append(index(t))
        lookups.append(mk(t, ls(columns)))

    if layer == 0:
        take("{")
        sc = table("SC_DESCS", "usize", "u32", "usize", "usize")
        terms = table("SC_TERMS", "u32", "usize")
        for (t, constant, _, _), ts in zip(sc, cache_slices("SC_TERMS", sc, terms)):
            lookup(t, [col(constant, *ts)])
        take("""
            let mut _sc = 0;
            while _sc < @usize {
                let (cached_idx, constant, term_start, term_count) = SC_DESCS[_sc];
                let mut expected: BabyBearExt6 = BabyBearExt6::from_base(
                    BabyBearField::from_reduced_raw_repr(constant));
                let mut _t = 0;
                while _t < term_count {
                    let (coeff, dep_idx) = SC_TERMS[term_start + _t];
                    let mut t = *state.prev_claims.get_unchecked(dep_idx);
                    field_ops::mul_assign_by_base(&mut t, &BabyBearField::from_reduced_raw_repr(coeff),);
                    field_ops::add_assign(&mut expected, &t);
                    _t += 1;
                }
                let cached = *state.prev_claims.get_unchecked(cached_idx);
                if expected != cached {
                    return Err(E::gkr_single_lookup_cache_relation_failed(0usize, _sc));
                }
                _sc += 1;
            }
        }""".replace("@", str(len(sc))))

    if layer == 0 or merged:
        take("{")
        vl = table("VL_DESCS", "usize", "usize", "usize")
        take("#[allow(clippy::large_const_arrays)]")
        cols = table("VL_COLS", "u32", "usize", "usize")
        take("#[allow(clippy::large_const_arrays)]")
        terms = table("VL_TERMS", "u32", "usize")
        slices = cache_slices("VL_TERMS", cols, terms)
        columns = [col(row[0], *ts) for row, ts in zip(cols, slices)]
        for (t, _, _), group in zip(vl, cache_slices("VL_COLS", vl, columns)):
            lookup(t, group)
        take("""
            let mut _vl = 0;
            while _vl < @usize {
                let (cached_idx, col_start, col_count) = VL_DESCS[_vl];
                let mut expected: BabyBearExt6 = BabyBearExt6::ZERO;
                let mut alpha_power: BabyBearExt6 = BabyBearExt6::ONE;
                let mut _c = 0;
                while _c < col_count {
                    let (col_constant, term_start, term_count) = VL_COLS[col_start + _c];
                    let mut col_val: BabyBearExt6 = BabyBearExt6::from_base(
                        BabyBearField::from_reduced_raw_repr(col_constant),);
                    let mut _t = 0;
                    while _t < term_count {
                        let (coeff, dep_idx) = VL_TERMS[term_start + _t];
                        let mut t = *state.prev_claims.get_unchecked(dep_idx);
                        field_ops::mul_assign_by_base(&mut t, &BabyBearField::from_reduced_raw_repr(coeff),);
                        field_ops::add_assign(&mut col_val, &t);
                        _t += 1;
                    }
                    let mut term = col_val;
                    field_ops::mul_assign(&mut term, &alpha_power);
                    field_ops::add_assign(&mut expected, &term);
                    field_ops::mul_assign(&mut alpha_power, &lookup_alpha);
                    _c += 1;
                }
                let cached = *state.prev_claims.get_unchecked(cached_idx);
                if expected != cached {
                    return Err(E::gkr_vector_lookup_cache_relation_failed(LAYERusize, _vl));
                }
                _vl += 1;
            }
        }""".replace("@", str(len(vl))).replace("LAYER", str(layer)))

    if layer == 0:
        take("{")
        vs = table("VS_DESCS", "usize", "usize", "usize")
        deps = table("VS_DEPS", "usize")
        for (t, _, _), group in zip(vs, cache_slices("VS_DEPS", vs, deps)):
            lookup(t, [col(0, (R, i)) for i in group])
        take("""
            let mut _vs = 0;
            while _vs < @usize {
                let (cached_idx, dep_start, dep_count) = VS_DESCS[_vs];
                let mut expected: BabyBearExt6 = BabyBearExt6::ZERO;
                let mut alpha_power: BabyBearExt6 = BabyBearExt6::ONE;
                let mut _d = 0;
                while _d < dep_count {
                    let dep_idx = VS_DEPS[dep_start + _d];
                    let mut term = *state.prev_claims.get_unchecked(dep_idx);
                    field_ops::mul_assign(&mut term, &alpha_power);
                    field_ops::add_assign(&mut expected, &term);
                    field_ops::mul_assign(&mut alpha_power, &lookup_alpha);
                    _d += 1;
                }
                let cached = *state.prev_claims.get_unchecked(cached_idx);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, _vs));
                }
                _vs += 1;
            }
        }""".replace("@", str(len(vs))))

        # These unrolled checks continue the relation numbering after VS.
        start = """{ let mut expected: BabyBearExt6 =
            external_challenges.permutation_argument_additive_part;"""
        while body.startswith(compact(start), pos):
            take(start)
            terms = []

            def challenge(var, n):
                take(f"let mut t_{var}: BabyBearExt6 = external_challenges."
                     f"permutation_argument_linearization_challenges[{n}usize];")

            def product(var, operand):
                take(f"field_ops::mul_assign(&mut t_{var}, &{operand});"
                     f"field_ops::add_assign(&mut expected, &t_{var});")

            def add(n, column):
                terms.append(f"({n},{column})")

            def address(n):
                challenge("addr", n)
                if body.startswith("letaddr_claim=", pos):
                    i, = take("let addr_claim = *state.prev_claims.get_unchecked(@usize);")
                    product("addr", "addr_claim")
                    add(n, col(0, (R, i)))
                else:
                    v, = take("""
                        field_ops::mul_assign_by_base(&mut t_addr,
                            &BabyBearField::from_reduced_raw_repr(@u32),);
                        field_ops::add_assign(&mut expected, &t_addr);
                    """)
                    add(n, col(v))

            if body.startswith("letc_addr_space=", pos):
                v, = take("""
                    let c_addr_space = BabyBearField::from_reduced_raw_repr(@u32);
                    field_ops::add_assign_base(&mut expected, &c_addr_space);
                """)
                space = col(v)
                address(0)
            else:
                i, = take("let as_claim = *state.prev_claims.get_unchecked(@usize);")
                if body.startswith("letmutas_term:", pos):
                    take("""
                        let mut as_term: BabyBearExt6 = BabyBearExt6::from_base(BabyBearField::ONE);
                        field_ops::sub_assign(&mut as_term, &as_claim);
                        field_ops::add_assign(&mut expected, &as_term);
                    """)
                    space = col(R, (PRIME - R, i))
                else:
                    take("field_ops::add_assign(&mut expected, &as_claim);")
                    space = col(0, (R, i))
                for n in (0, 1):
                    take("{")
                    address(n)
                    take("}")

            take("{")
            challenge("ts", 2)
            i, v = take("""
                let mut ts_low = *state.prev_claims.get_unchecked(@usize);
                field_ops::add_assign_base(&mut ts_low,
                    &BabyBearField::from_reduced_raw_repr(@u32),);
            """)
            product("ts", "ts_low")
            add(2, col(v, (R, i)))
            take("}{")
            challenge("ts", 3)
            i, = take("let ts_high = *state.prev_claims.get_unchecked(@usize);")
            product("ts", "ts_high")
            add(3, col(0, (R, i)))
            take("}")
            for n in (4, 5):
                take("{")
                if body.startswith("letlow=", pos):
                    lo, hi, scale = take("""
                        let low = *state.prev_claims.get_unchecked(@usize);
                        let mut combined = *state.prev_claims.get_unchecked(@usize);
                        field_ops::mul_assign_by_base(&mut combined,
                            &BabyBearField::from_reduced_raw_repr(@u32),);
                        field_ops::add_assign(&mut combined, &low);
                    """)
                    challenge("val", n)
                    product("val", "combined")
                    add(n, col(0, (R, lo), (scale, hi)))
                else:
                    challenge("val", n)
                    i, = take("let val_claim = *state.prev_claims.get_unchecked(@usize);")
                    product("val", "val_claim")
                    add(n, col(0, (R, i)))
                take("}")
            t, check_id = take("""
                let cached = *state.prev_claims.get_unchecked(@usize);
                if expected != cached {
                    return Err(E::gkr_permutation_cache_relation_failed(0usize, @usize));
                }
            }""")
            require(check_id == len(vs) + len(permutations), "permutation relation order")
            perm_targets.append(index(t))
            permutations.append(mk(t, space, ls(terms)))
        require(permutations, "missing permutation relations")
        take("""
            check_virtual_setup_range_check_16bits::<E>(&state)?;
            check_virtual_setup_range_check_timestamp::<E>(&state)?;
        """)
    require(pos == len(body), f"unexpected trailing cache code {body[pos:pos+65]!r}")
    require(len(set(targets + perm_targets)) == len(lookups) + len(permutations),
            "duplicate cache relation target")
    return ls(lookups), ls(permutations), targets


def whir_order(src, name, parts):
    """Check each generated statement at its cursor, with no skipped code."""
    text = compact(interior(function(src, name)))
    pos = 0
    for part in parts:
        expected = compact(part)
        if not text.startswith(expected, pos):
            k = 0
            while k < len(expected) and pos+k < len(text) and expected[k] == text[pos+k]:
                k += 1
            raise Mismatch(f"whir.rs: {name} at {pos+k}: "
                           f"expected {expected[k:k+75]!r}, got {text[pos+k:pos+k+75]!r}")
        pos += len(expected)
    require(len(text) == pos, "whir.rs: unexpected code at end of " + name)


def whir_stats(idx):
    labels = "".join(f'"WHIR SINGLE ROUND {i}",' for i in range(28))
    return ('#[cfg(feature="verifier_stats")]verifier_common::stats::log(['
            + labels + '][' + idx + '],);')


def whir_base_branches(cols, depth):
    # Emit expected argument tuples from the ordered Rust oracle widths.
    # These include both leaf coordinates and the running gamma offset.
    parts = []
    for i in range(len(cols)):
        parts.append(f"let mut multiproof_stack_{i}=MerkleMultiproofStack::<{depth}usize>::new();")
    calls = []
    for multi in (True, False):
        calls.append("if INITIAL_MERKLE_MULTIPROOF {"
                     "::verifier_common::record_merkle_multiproof_query!(0);" if multi else "} else {")
        for i, bank in enumerate(("memory", "witness", "setup")):
            width, offset = cols[i], sum(cols[:i])
            fn = "process_oracle_query" + ("_multiproof" if multi else "")
            cap = f",{depth}usize" if multi else ""
            route = f"&mut multiproof_stack_{i},tree_index,prev_index_equal,next_index," if multi else "tree_index,"
            calls.append(f"{fn}::<I,E,WHIR_HASH_BUF_SIZE,{2 * width}usize{cap}>("
                         f"&mut ts.hasher,hash_buf,{width}usize,{route}{depth}usize,"
                         f"initial_transcript.{bank}_caps_slice(),&gamma_powers[..],{offset}usize,"
                         "&mut acc0,&mut acc1,q,nd_source,)?;")
    return "".join(parts), "".join(calls) + "}"


def whir_round(w, phase, cols, base_depth, last):
    first, final = phase == "initial", phase == "final"
    inner = not (first or final)
    idx = "0" if first else "round_idx"
    step = "round_idx" if first else "round"
    folds = "WHIR_FOLD_STEPS[0]" if first else "FINAL_FOLD_STEPS" if final else "fold_steps"
    fold_cap = "{WHIR_FOLD_STEPS[0]}" if first else "FINAL_FOLD_STEPS" if final else "MAX_INTERNAL_FOLD_STEPS"
    work = "FINAL_FOLDING_POW_BITS" if final else f"WHIR_FOLDING_POW_BITS[{idx}]"
    n = "num_queries" if inner else phase.upper() + "_NUM_QUERIES"
    width = "query_index_bits" if inner else phase.upper() + "_QUERY_INDEX_BITS"
    words = "draw_words" if inner else phase.upper() + "_DRAW_WORDS"
    cap = "MAX_INTERNAL_NUM_QUERIES" if inner else n
    pow_bits = "WHIR_POW_BITS[round_idx]" if inner else phase.upper() + "_POW_BITS"
    parts = ["unsafe {"]
    if first:
        parts += ["let gamma_powers:[BabyBearExt6;TOTAL_ORACLE_COLS]=materialize_gamma_powers(batching_challenge);"
                  "let mut claim=BabyBearExt6::ZERO;{",
                  "let mut col_idx=0; while col_idx<TOTAL_ORACLE_COLS {"
                  "let eval:BabyBearExt6=*base_layer_claims.get_unchecked(col_idx);"
                  "let mut term=*gamma_powers.get_unchecked(col_idx);",
                  "field_ops::mul_assign(&mut term,&eval);field_ops::add_assign(&mut claim,&term);"
                  "col_idx+=1;}}"]
    if inner:
        parts += ["let fold_steps=WHIR_FOLD_STEPS[round_idx];let num_queries=WHIR_QUERIES[round_idx];"
                  "let values_per_leaf=1usize<<fold_steps;let leaf_ext_words=values_per_leaf*EXT_DEGREE;"
                  "let ir=round_idx-1;"]
    if not first:
        parts += ["let mut claim=claim;"]
    parts += [f"let mut folding_challenges:LazyVec<BabyBearExt6,{fold_cap}>=LazyVec::new();"
              f"let mut {step}=0; while {step}<{folds} {{"
              f"let (new_claim,alpha)=verify_whir_sumcheck_step::<I,E>(ts,claim,{step},{work},nd_source,)?;"
              "claim=new_claim;folding_challenges.push(alpha);fold_whir_accumulator(accumulator,alpha,z_initial);"
              f"{step}+=1;}}::verifier_common::whir::fold_base_openings("
              "accumulator.base_pow_entries.as_mut_slice(),folding_challenges.as_slice(),);"]
    if final:
        parts += ["debug_assert_eq!(accumulator.z_initial_idx+FINAL_MONOMIALS_LEN.trailing_zeros() as usize,z_initial.len(),);"
                  "debug_assert_eq!(accumulator.pow_entries.len()+accumulator.base_pow_entries.len(),MAX_POW_ENTRIES,);",
                  "const FINAL_MONOMIALS_DATA_WORDS:usize=FINAL_MONOMIALS_LEN*EXT_DEGREE;"
                  "const FINAL_MONOMIALS_COMMIT_BUF:usize=FINAL_MONOMIALS_DATA_WORDS.next_multiple_of(BLAKE2S_BLOCK_SIZE_U32_WORDS);"
                  "let mut monomials_buf=CommitBuf::<FINAL_MONOMIALS_COMMIT_BUF>::new();"
                  "{let mut i=0;while i<FINAL_MONOMIALS_DATA_WORDS{"
                  "monomials_buf.data_write(i,read_reduced_field_el::<I>(nd_source).as_u32_raw_repr());i+=1;}}"
                  "ts.commit(&mut monomials_buf,FINAL_MONOMIALS_DATA_WORDS);"
                  "let monomials:&[BabyBearExt6]=monomials_buf.data_as::<BabyBearExt6>(FINAL_MONOMIALS_LEN);"]
    else:
        parts += ["const CAP_COMMIT_BUF:usize=WHIR_CAP_WORDS.next_multiple_of(BLAKE2S_BLOCK_SIZE_U32_WORDS);"
                  "let intermediate_cap=read_commit_return_merkle_cap::<I,WHIR_CAP_WORDS,CAP_COMMIT_BUF>(ts,nd_source);",
                  "let mut ood_points:LazyVec<BabyBearExt6,MAX_OOD_SAMPLES>=LazyVec::new();"
                  "let mut ood_values:LazyVec<BabyBearExt6,MAX_OOD_SAMPLES>=LazyVec::new();",
                  f"read_ood_samples::<I>(ts,{idx},&mut ood_points,&mut ood_values,nd_source);"]
    parts += [f"read_and_verify_pow::<I>(ts,{pow_bits},nd_source);"]
    if inner:
        parts += ["let query_index_bits=INTERNAL_QUERY_INDEX_BITS[ir];let draw_words=INTERNAL_DRAW_WORDS[ir];"]
    draw_cap = "INITIAL_NUM_QUERIES,INITIAL_DRAW_WORDS" if first else "MAX_INTERNAL_NUM_QUERIES,MAX_INTERNAL_DRAW_WORDS"
    parts += [f"let query_indices=draw_query_indices::<{draw_cap}>(ts,{n},{width},{words},);"]
    if not final:
        parts += ["let delinearization_challenge=draw_fresh_single_field_el(ts);"
                  "let(mut claim_correction,mut current_delinearization_challenge)="
                  "accumulate_ood_samples(accumulator,&ood_points,&ood_values,delinearization_challenge,);"]
    if inner:
        parts += ["let rs_domain_log2=INTERNAL_RS_DOMAIN_LOG2[ir];"]
    log = "rs_domain_log2" if inner else phase.upper() + "_RS_DOMAIN_LOG2"
    parts += ["let extended_generator=::verifier_common::whir::QueryPowers::new("
              f"BabyBearField::TWO_ADICITY_GENERATORS[{log}],);"]
    if first:
        parts += ["let extended_generator_inv=::verifier_common::whir::QueryPowers::new("
                  "BabyBearField::TWO_ADICITY_GENERATORS_INVERSED[INITIAL_RS_DOMAIN_LOG2],);"]
    if inner:
        parts += ["let num_cosets=INTERNAL_NUM_COSETS[ir];let num_cosets_log2=INTERNAL_NUM_COSETS_LOG2[ir];"
                  "let coset_tree_size=INTERNAL_COSET_TREE_SIZE[ir];let oracle_depth=WHIR_ORACLE_DEPTHS[round_idx-1];"]
    if final:
        parts += ["let oracle_depth=WHIR_ORACLE_DEPTHS[FINAL_ORACLE_DEPTH_IDX];"]
    if not first:
        values_cap = "FINAL_VALUES_PER_LEAF" if final else "MAX_INTERNAL_VALUES_PER_LEAF"
        parts += [f"let mut monomial_weights=LazyVec::<BabyBearExt6,{values_cap}>::new();"
                  "precompute_monomial_tensor(folding_challenges.as_slice(),&mut monomial_weights);"]
    if final:
        parts += ["let mut folded_values:LazyVec<BabyBearExt6,FINAL_NUM_QUERIES>=LazyVec::new();"
                  "let mut query_base_roots:LazyVec<BabyBearField,FINAL_NUM_QUERIES>=LazyVec::new();"]
    cosets = ("num_cosets,num_cosets_log2,coset_tree_size," if inner else
              "FINAL_NUM_COSETS,FINAL_NUM_COSETS_LOG2,FINAL_COSET_TREE_SIZE," if final else
              "NUM_COSETS,NUM_COSETS_LOG2,COSET_TREE_SIZE,")
    parts += [f"let mut tree_indices:LazyVec<usize,{cap}>=LazyVec::new();"
              f"{{let mut q=0;while q<{n}{{let query_index=*query_indices.get(q);"
              f"tree_indices.push(compute_tree_index(query_index,{cosets}));q+=1;}}}}"
              f"let mut perm:LazyVec<usize,{cap}>=LazyVec::new();let mut sorted:LazyVec<usize,{cap}>=LazyVec::new();"
              f"sort_queries_by_tree_index::<{cap}>(&tree_indices,{width},&mut perm,&mut sorted,);"]
    if not final:
        parts += [f"let mut delin_powers:LazyVec<BabyBearExt6,{cap}>=LazyVec::new();"
                  f"{{let mut q=0;while q<{n}{{"
                  "field_ops::mul_assign(&mut current_delinearization_challenge,&delinearization_challenge,);"
                  "delin_powers.push(current_delinearization_challenge);q+=1;}}"]
    if first:
        stacks, branches = whir_base_branches(cols, base_depth)
        parts += [stacks]
    else:
        stack = "FINAL_ORACLE_DEPTH" if final else "MAX_INTERNAL_ORACLE_DEPTH"
        parts += [f"let mut multiproof_stack=MerkleMultiproofStack::<{stack}>::new();"]
    parts += [f"let mut j=0;while j<{n}{{let q=*perm.get(j);let tree_index=*sorted.get(j);"
              "let prev_index_equal=j>0&&*sorted.get(j-1)==tree_index;"
              f"let next_index=if j+1<{n}{{*sorted.get(j+1)}}else{{NO_NEXT_INDEX}};"
              "let query_index=*query_indices.get(q);"]
    if not final:
        parts += ["let current_delinearization_challenge=*delin_powers.get(q);"]
    else:
        parts += ["let base_root=extended_generator.pow(query_index as u32);"]
    if first:
        parts += ["let base_root_inv=extended_generator_inv.pow(query_index as u32);"
                  "let mut acc0=BabyBearExt6::ZERO;let mut acc1=BabyBearExt6::ZERO;" + branches]
    else:
        size = "FINAL_LEAF_EXT_WORDS" if final else "leaf_ext_words"
        values = "FINAL_VALUES_PER_LEAF" if final else "values_per_leaf"
        mask = "FINAL_MERKLE_MULTIPROOF" if final else "(INTERNAL_MERKLE_MULTIPROOF_MASK>>ir)&1==1"
        marker = f"{last}usize" if final else "ir+1"
        parts += [f"{{let mut i=0;while i<{size}{{let mut k=0;while k<EXT_DEGREE{{"
                  "hash_buf.write(i+k,read_reduced_field_el::<I>(nd_source).as_u32_raw_repr(),);k+=1;}i+=EXT_DEGREE;}}"
                  f"let block_end=({size}).next_multiple_of(BLAKE2S_BLOCK_SIZE_U32_WORDS);"
                  f"hash_buf.zero_range({size},block_end);let init_buf=hash_buf.assume_init_prefix(block_end);"
                  f"hash_leaf_data_into_state(&mut ts.hasher,init_buf,{size});",
                  f"let merkle_ok=if {mask}{{::verifier_common::record_merkle_multiproof_query!({marker});"
                  f"verify_merkle_multiproof_leaf::<I,{stack}>(&mut ts.hasher,&mut multiproof_stack,"
                  "tree_index,prev_index_equal,next_index,oracle_depth,prev_oracle_cap,nd_source,)"
                  "}else{verify_merkle_path::<I>(&mut ts.hasher,tree_index,oracle_depth,prev_oracle_cap,nd_source,)};"
                  "if !merkle_ok{return Err(E::whir_merkle_path_failed(q));}",
                  f"let leaf:&[BabyBearExt6]=unsafe{{hash_buf.transmute_subslice(0,{values})}};"
                  "let folded=eval_multilinear_with_monomial_tensor(leaf,monomial_weights.as_slice());"]
    if first:
        parts += ["""
            let mut sum=acc0; field_ops::add_assign(&mut sum,&acc1);
            let mut diff=acc0; field_ops::sub_assign(&mut diff,&acc1);
            let mut alpha_r=unsafe{*folding_challenges.get_unchecked(0)};
            field_ops::mul_assign_by_base(&mut alpha_r,&base_root_inv);
            let mut scaled_diff=diff; field_ops::mul_assign(&mut scaled_diff,&alpha_r);
            let mut folded=sum; field_ops::add_assign(&mut folded,&scaled_diff);
            field_ops::mul_assign_by_base(&mut folded,&BabyBearField::HALF);
        """]
    if not final:
        parts += ["let mut query_point_base=extended_generator.pow(query_index as u32);",
                  f"query_point_base.exp_power_of_2({folds});"
                  "push_whir_base_pow_entry(accumulator,query_point_base,current_delinearization_challenge,);",
                  "let mut t=folded;field_ops::mul_assign(&mut t,&current_delinearization_challenge);"
                  "field_ops::add_assign(&mut claim_correction,&t);"
                  "j+=1;}field_ops::add_assign(&mut claim,&claim_correction);Ok((claim,intermediate_cap))"]
    else:
        parts += ["folded_values.push(folded);query_base_roots.push(base_root);j+=1;}"
                  "let mut q=0;while q<FINAL_NUM_QUERIES{let mut query_point=*query_base_roots.get(q);"
                  "query_point.exp_power_of_2(FINAL_FOLD_STEPS);"]
        horner = ("let mut eval=*monomials.get_unchecked(FINAL_MONOMIALS_LEN-1);"
                  "let mut j=FINAL_MONOMIALS_LEN-1;while j>0{j-=1;")
        add_coeff = "let coeff=*monomials.get_unchecked(j);field_ops::add_assign(&mut eval,&coeff);}"
        parts += [horner, "field_ops::mul_assign_by_base(&mut eval,&query_point);", add_coeff,
                  "if eval!=*folded_values.get(q){return Err(E::whir_fold_agreement_failed(q));}q+=1;}",
                  "let mut f_m_buf=LazyVec::<BabyBearExt6,FINAL_MONOMIALS_LEN>::new();"
                  "{let mut i=0;while i<FINAL_MONOMIALS_LEN{f_m_buf.set_unchecked(i,*monomials.get_unchecked(i));i+=1;}}"
                  "f_m_buf.set_len(FINAL_MONOMIALS_LEN);{let mut level=0;let mut active_len=FINAL_MONOMIALS_LEN;"
                  "while active_len>1{let half=active_len>>1;",
                  """
                  let zj=*z_initial.get_unchecked(accumulator.z_initial_idx+level);
                  let mut i=0;while i<half{
                      let c0=*f_m_buf.get_unchecked(2*i);let c1=*f_m_buf.get_unchecked(2*i+1);
                      let mut t=c1;field_ops::mul_assign(&mut t,&zj);
                      field_ops::add_assign(&mut t,&c0);f_m_buf.set_unchecked(i,t);i+=1;
                  }active_len=half;level+=1;}}
                  let f_m_at_z_initial=*f_m_buf.get_unchecked(0);
                  let mut expected=accumulator.z_initial_prefactor;
                  field_ops::mul_assign(&mut expected,&f_m_at_z_initial);
                  """]
        for entries in ("pow_entries", "base_pow_entries"):
            step_body = ("field_ops::mul_assign(&mut eval,&s);" + add_coeff
                         if entries == "pow_entries" else
                         "let mut t=*monomials.get_unchecked(j);"
                         "field_ops::add_assign_product_with_base(&mut t,&eval,&s); eval=t;}")
            parts += ["{", f"let n=accumulator.{entries}.len();let mut ei=0;while ei<n{{"
                      f"let entry=accumulator.{entries}.get_unchecked(ei);let s=entry.current_scalar;",
                      horner, step_body,
                      "field_ops::mul_assign(&mut eval,&entry.prefactor);"
                      "field_ops::mul_assign(&mut eval,&entry.coefficient);"
                      "field_ops::add_assign(&mut expected,&eval); ei+=1;}}"]
        parts += ["if expected!=claim{return Err(E::whir_final_constraint_failed());}Ok(())"]
    parts.append("}")
    whir_order(w, "verify_" + phase + "_whir_round", parts)


def whir_tables(c, w, cols):
    """Extract six rounds as DenseWhir.Round tuples and validate Rust uses."""
    def constant(src, name, value):
        got = scalar(src, name)
        require(got == value, f"WHIR {name}: {got} != {value}")

    def array(src, name, length):
        ty = "u32" if name.endswith("_POW_BITS") else "usize"
        size = "NUM_INTERNAL_ROUNDS" if name.startswith("INTERNAL_") else str(length) + r"(?:usize)?"
        pat = rf"\bconst\s+{name}\s*:\s*\[\s*{ty}\s*;\s*({size})\s*\]"
        declarations = list(re.finditer(pat, src))
        require(len(declarations) == 1, "WHIR array declaration " + name)
        i, j = declarations[0].span(1)
        values = arr(src[:i] + str(length) + "usize" + src[j:], name)
        require(len(values) == length, "WHIR array length " + name)
        return values

    def series(name, initial="INITIAL_"):
        return ([scalar(w, initial + name)] + array(w, "INTERNAL_" + name, internal)
                + [scalar(w, "FINAL_" + name)])

    def power(x, exponent):
        return x > 0 and (x & (x - 1)) == 0 and x.bit_length() == exponent + 1

    internal = scalar(w, "NUM_INTERNAL_ROUNDS")
    require(internal == 4, "WHIR requires four internal rounds")
    n = internal + 2
    folds = array(c, "WHIR_FOLD_STEPS", n)
    fold_work = array(c, "WHIR_FOLDING_POW_BITS", n)
    ood_work = array(c, "WHIR_OOD_POW_BITS", n - 1)
    queries = array(c, "WHIR_QUERIES", n)
    query_work = array(c, "WHIR_POW_BITS", n)
    samples = array(c, "WHIR_NUM_OOD_SAMPLES", n - 1)
    require(folds[0] == 1 and min(folds[1:]) > 1 and samples == [1] * (n - 1)
            and min(fold_work + query_work + ood_work + queries) > 0, "WHIR round shape")
    constant(c, "MAX_POW_ENTRIES", sum(queries[:-1]) + sum(samples))
    constant(c, "WHIR_OOD_ENTRIES", sum(samples))
    constant(w, "MAX_OOD_SAMPLES", max(samples))
    constant(c, "GKR_ROUNDS", 24)
    constant(c, "TRACE_LEN_LOG2", 24)
    constant(c, "CLAIM_POINT_CAPACITY", 24)
    length = scalar(c, "FINAL_MONOMIALS_LEN")
    require(length == 2 and power(length, scalar(c, "CLAIM_POINT_CAPACITY") - sum(folds)),
            "WHIR remaining coordinates vs final monomial count")

    constant(c, "CAP_SIZE", 16)
    constant(c, "WHIR_CAP_SIZE", scalar(c, "CAP_SIZE"))
    constant(c, "WHIR_CAP_WORDS", 8 * scalar(c, "WHIR_CAP_SIZE"))
    for bank in ("MEMORY", "WITNESS", "SETUP"):
        constant(c, "NUM_" + bank + "_COMMITS", 1)
    constant(c, "NUM_ORACLES", 3)
    require(len(cols) == 3 and array(c, "ORACLE_NUM_COLS", 3) == cols, "WHIR base widths")
    constant(c, "TOTAL_ORACLE_COLS", sum(cols))
    widths = series("QUERY_INDEX_BITS")
    logs = series("NUM_COSETS_LOG2", "")
    domains = series("RS_DOMAIN_LOG2")
    draws = series("DRAW_WORDS")
    cosets = series("NUM_COSETS", "")
    trees = series("COSET_TREE_SIZE", "")
    depths = [width - (scalar(c, "WHIR_CAP_SIZE").bit_length() - 1) for width in widths]
    require(array(c, "ORACLE_DEPTHS", 3) == [depths[0]] * 3 and
            array(c, "WHIR_ORACLE_DEPTHS", n - 1) == depths[1:], "WHIR tree depths")
    for i in range(n):
        require(domains[i] == widths[i] + folds[i] and power(cosets[i], logs[i])
                and power(trees[i], widths[i] - logs[i]), f"WHIR coset geometry round {i}")
        require(draws[i] > 0 and draws[i] % 8 == 0, f"WHIR draw blocks round {i}")
    for prefix, i in (("INITIAL_", 0), ("FINAL_", -1)):
        constant(w, prefix + "NUM_QUERIES", queries[i])
        constant(w, prefix + "POW_BITS", query_work[i])
    constant(w, "FINAL_FOLD_STEPS", folds[-1])
    constant(w, "FINAL_FOLDING_POW_BITS", fold_work[-1])
    constant(w, "FINAL_ORACLE_DEPTH_IDX", internal)
    constant(w, "MAX_INTERNAL_FOLD_STEPS", max(folds[1:-1]))
    constant(w, "MAX_INTERNAL_NUM_QUERIES", max(queries[1:-1]))
    constant(w, "MAX_INTERNAL_DRAW_WORDS", max(draws[1:-1]))
    require(queries[-1] <= max(queries[1:-1]) and draws[-1] <= max(draws[1:-1]),
            "WHIR final draw exceeds internal capacities")
    constant(w, "MAX_INTERNAL_VALUES_PER_LEAF", 1 << max(folds[1:-1]))
    constant(w, "FINAL_VALUES_PER_LEAF", 1 << folds[-1])
    max_words = max(2 * max(cols), 6 * (1 << max(folds[1:])))
    constant(w, "WHIR_HASH_BUF_SIZE", ((max_words + 15) // 16) * 16)

    # Only the call to the external BLAKE_MODE predicate is present here.
    bindings = {
        "FINAL_LEAF_EXT_WORDS": "FINAL_VALUES_PER_LEAF*EXT_DEGREE",
        "FINAL_ORACLE_DEPTH": "WHIR_ORACLE_DEPTHS[FINAL_ORACLE_DEPTH_IDX]",
        "OOD_DRAW_BUF": "(MAX_OOD_SAMPLES*super::common::EXT_DEGREE+1).next_multiple_of(BLAKE2S_DIGEST_SIZE_U32_WORDS)",
        "OOD_COMMIT_BUF": "(MAX_OOD_SAMPLES*super::common::EXT_DEGREE).next_multiple_of(BLAKE2S_BLOCK_SIZE_U32_WORDS)",
        "INTERNAL_MERKLE_MULTIPROOF_MASK": (
            "{let mut mask=0;let mut ir=0;while ir<NUM_INTERNAL_ROUNDS{"
            "if ::verifier_common::BLAKE_MODE.merkle_multiproofs(WHIR_QUERIES[ir+1],WHIR_CAP_SIZE)"
            "{mask|=1<<ir;}ir+=1;}mask}"),
        "MAX_INTERNAL_ORACLE_DEPTH": (
            "{let mut max=0;let mut i=0;while i<NUM_INTERNAL_ROUNDS{"
            "if WHIR_ORACLE_DEPTHS[i]>max{max=WHIR_ORACLE_DEPTHS[i];}i+=1;}max}"),
    }
    for prefix in ("INITIAL_", "FINAL_"):
        bindings[prefix + "MERKLE_MULTIPROOF"] = (
            f"::verifier_common::BLAKE_MODE.merkle_multiproofs({prefix}NUM_QUERIES,WHIR_CAP_SIZE)")
    text = compact(w)
    for name, expr in bindings.items():
        ty = "bool" if name.endswith("_MULTIPROOF") else "usize"
        require(text.count(f"const{name}:") == 1 and
                compact(f"const {name}:{ty}={expr};") in text, "whir.rs: " + name)

    whir_order(w, "read_ood_samples", [
        "let num_ood=WHIR_NUM_OOD_SAMPLES[committed_oracle];"
        "let ood_pow_bits=WHIR_OOD_POW_BITS[committed_oracle];",
        "ood_points.clear();let ood_points_dst=&mut ood_points.spare_capacity_mut()[..num_ood];"
        "if ood_pow_bits>0{read_and_verify_pow::<I>(ts,ood_pow_bits,nd_source);"
        "super::common::draw_field_els_into_uninit_after_pow::<OOD_DRAW_BUF>(ts,ood_points_dst);"
        "}else{super::common::draw_field_els_into_uninit::<OOD_DRAW_BUF>(ts,ood_points_dst);}",
        "unsafe{ood_points.set_len(num_ood);}",
        "let ood_data_words=num_ood*super::common::EXT_DEGREE;"
        "let mut ood_buf=CommitBuf::<OOD_COMMIT_BUF>::new();let mut i=0;while i<ood_data_words{"
        "ood_buf.data_write(i,read_reduced_field_el::<I>(nd_source).as_u32_raw_repr());i+=1;}",
        "unsafe{let values:&[BabyBearExt6]=ood_buf.data_as::<BabyBearExt6>(num_ood);let mut j=0;while j<num_ood{"
        "ood_values.push(*values.get_unchecked(j));j+=1;}}", "ts.commit(&mut ood_buf,ood_data_words);"])
    whir_order(w, "accumulate_ood_samples", ["""
        let mut claim_correction=BabyBearExt6::ZERO;
        let mut current=delinearization_challenge; let num_ood=ood_points.len();
        let mut j=0; while j<num_ood{
            if j>0{field_ops::mul_assign(&mut current,&delinearization_challenge);}
            push_whir_pow_entry(accumulator,*ood_points.get(j),current);
            let mut t=*ood_values.get(j);field_ops::mul_assign(&mut t,&current);
            field_ops::add_assign(&mut claim_correction,&t); j+=1;
        }(claim_correction,current)"""])
    whir_order(w, "verify_whir", [
        "let mut hash_buf=AlignedArray64::<u32,WHIR_HASH_BUF_SIZE>::new_uninit();"
        "let mut accumulator=::verifier_common::whir::WhirAccumulator::<BabyBearField,BabyBearExt6,"
        "MAX_POW_ENTRIES,WHIR_OOD_ENTRIES,>::new(BabyBearExt6::ONE);"
        "let(mut claim,mut cap)=verify_initial_whir_round::<I,E>(initial_transcript,ts,&mut hash_buf,"
        "batching_challenge,base_layer_claims,z_initial,&mut accumulator,nd_source,)?;",
        stats("WHIR BATCHED ROUND 0"),
        "let mut round_idx=1;while round_idx<=NUM_INTERNAL_ROUNDS{"
        "let(new_claim,new_cap)=verify_internal_whir_round::<I,E>(ts,&mut hash_buf,claim,&cap,round_idx,"
        "z_initial,&mut accumulator,nd_source,)?;",
        whir_stats("round_idx"),
        "claim=new_claim;cap=new_cap;round_idx+=1;}verify_final_whir_round::<I,E>("
        "ts,&mut hash_buf,claim,&cap,z_initial,&mut accumulator,nd_source,)?;",
        whir_stats("NUM_INTERNAL_ROUNDS+1"), "Ok(())"])
    for phase in ("initial", "internal", "final"):
        whir_round(w, phase, cols, depths[0], n - 1)
    return list(zip(folds, fold_work, ood_work + [0], query_work, queries,
                    widths, logs, [d // 8 for d in draws], domains))


# These productions check the binding to the typed verifier, rather than
# assuming that an arbitrary collection of arrays is the active reader.
def entry(mod, c, g, addresses):
    names = ("INIT_AND_TEARDOWN_SETS", "EXTERNAL_CHALLENGES_FLATTENED_SIZE",
             "CAP_SIZE", "NUM_MEMORY_COMMITS", "NUM_WITNESS_COMMITS",
             "NUM_SETUP_COMMITS", "PADDING_WORDS", "CLAIM_POINT_CAPACITY", "GKR_ADDRS")
    same(mod, """
        #[allow(clippy::duplicate_mod)] #[path = "../../common_native140/mod.rs"]
        pub mod common; pub mod constants; pub mod gkr; pub mod whir;
        use verifier_common::errors::ErrorCreator;
        use verifier_common::field::baby_bear::base::BabyBearField;
        use verifier_common::field::baby_bear::ext6::BabyBearExt6;
        use verifier_common::non_determinism_source::NonDeterminismSource;
        use verifier_common::GKRExternalChallenges;
        pub fn verify<I: NonDeterminismSource<BabyBearField>, E: ErrorCreator>(
           external_challenges: &GKRExternalChallenges<BabyBearField, BabyBearExt6>,
           nd_source: &mut I,) -> Result<constants::ConcreteVerifierOutput, E::Error> {
           ::verifier_common::verify_impl::<I,E,BabyBearField,BabyBearExt6,"""
         + "".join("{ constants::" + n + " }," for n in names)
         + "gkr::VerifierImplementation,>(external_challenges,nd_source) }", "mod.rs")
    parts = g.split("pub struct VerifierImplementation;")
    require(len(parts) == 2, "missing or ambiguous GKR verifier implementation")
    dispatch = parts[1]
    prefix = ("impl ::verifier_common::ConcreteVerifierImpl<BabyBearField,BabyBearExt6,"
              + ",".join(names) + ",> for VerifierImplementation {")
    require(compact(dispatch).startswith(compact(prefix)), "verifier implementation dimensions")
    same(interior(function(dispatch, "verify_gkr")),
         "verify_gkr::<I,E>(external_challenges,initial_transcript,transcript_state,"
         "nd_source,claim_point,base_layer_claims,)", "verify_gkr delegation")
    same(interior(function(dispatch, "verify_whir")),
         "super::whir::verify_whir::<I,E>(initial_transcript,transcript_state,"
         "whir_batching_challenge,base_layer_claims,initial_claim_point,nd_source,)",
         "verify_whir delegation")

    require(scalar(c, "INIT_AND_TEARDOWN_SETS") == 0, "unexpected standalone prefix")
    require(scalar(c, "GKR_EVALS") == 8 * 16, "initial evaluation count")
    require(scalar(c, "BATCHED_PROXIMITY_POW_BITS") == 11, "batch work bits")
    defs = {
        "EXTERNAL_CHALLENGES_FLATTENED_SIZE": "EXT_DEGREE * (6usize + 1)",
        "PADDING_WORDS": """{
            let mut total = 0usize;
            total += EXT_DEGREE * (::verifier_common::cs::definitions::
                   NUM_PERMUTATION_ARGUMENT_LINEARIZATION_CHALLENGES + 1);
            total += CAP_SIZE * BLAKE2S_DIGEST_SIZE_U32_WORDS *
                   (NUM_MEMORY_COMMITS + NUM_WITNESS_COMMITS + NUM_SETUP_COMMITS);
            let rem = total % BLAKE2S_BLOCK_SIZE_U32_WORDS;
            if rem == 0 {0} else {BLAKE2S_BLOCK_SIZE_U32_WORDS - rem}
        }""",
        "DRAW_BUF_CAPACITY": """{
            let sumcheck = (5usize * EXT_DEGREE).next_multiple_of(BLAKE2S_DIGEST_SIZE_U32_WORDS);
            let lookup_after_pow = (2 * EXT_DEGREE + 1).next_multiple_of(BLAKE2S_DIGEST_SIZE_U32_WORDS);
            if sumcheck > lookup_after_pow {sumcheck} else {lookup_after_pow}
        }""",
    }
    for key, formula in (
        ("GKR_EVAL_BUF", f"""
            let dim_reducing = {addresses}usize * DIM_REDUCE_EVAL_POINTS * EXT_DEGREE;
            let standard = {addresses}usize * STANDARD_EVAL_POINTS * EXT_DEGREE;
            let evals = 128usize * EXT_DEGREE;""" + """
            let max_data = if dim_reducing > standard {dim_reducing} else {standard};
            let max_data = if max_data > evals {max_data} else {evals};
            let total = max_data;"""),
        ("GKR_COMMIT_BUF", "let total = SUMCHECK_POLY_COEFFS * EXT_DEGREE;"),
        ("GKR_EVALS_COMMIT_BUF", "let total = 128usize * EXT_DEGREE;"),
    ):
        defs[key] = ("{" + formula +
                     " total.div_ceil(BLAKE2S_BLOCK_SIZE_U32_WORDS) * BLAKE2S_BLOCK_SIZE_U32_WORDS }")
    for key, expr in defs.items():
        one(r"\bconst\s+" + key + r"\s*:", c, key)
        require(compact(f"pub const {key}: usize = {expr};") in compact(c),
                "constants.rs: " + key)
    aliases = (
        ("ConcreteInitialTranscript", "InitialGKRTranscript", names[:7]),
        ("ConcreteGKRVerifierOutput", "GKRVerifierOutput", ()),
        ("ConcreteVerifierOutput", "VerifierOutput", (names[0], names[2], names[3], names[5])),
    )
    for alias, implementation, parameters in aliases:
        args = "BabyBearExt6" + ("," + ",".join(parameters) + "," if parameters else "")
        binding = one(r"\bpub\s+type\s+" + alias + r"\s*=[^;]*;", c, alias)
        same(binding[0], f"pub type {alias}=::verifier_common::{implementation}<{args}>;", alias)
    return parts[0], dispatch


def dim_helpers(g, cols):
    """Claim and final batch must traverse the same ordered eight coordinates."""
    name = "dim_reducing_compute_claim"
    steps = ["let mut combined = *output_claims.get_unchecked(7usize);"]
    for i in reversed(range(7)):
        steps.append("{ let mut h = *output_claims.get_unchecked(" + str(i) +
                     "usize); field_ops::add_assign_product(&mut h,&combined,&batch_base);"
                     " combined=h; }")
    same(function(g, name), "unsafe fn " + name +
         "(output_claims:&[BabyBearExt6;8usize],batch_base:BabyBearExt6,)->BabyBearExt6 {"
         + "".join(steps) + " combined }", name)

    def batch(term):
        return ("{ let mut h=" + term +
                "; field_ops::add_assign_product(&mut h,&acc,&batch_base); acc=h; }")

    name = "dim_reducing_final_step_accumulator"
    steps = ["unsafe fn " + name + "(evals:&[[BabyBearExt6;2]],batch_base:BabyBearExt6,"
             "indices:&[usize],)->BabyBearExt6 { let mut acc:BabyBearExt6;"]
    for i in (6, 4, 2):
        steps.append("{")
        for j in range(2):
            steps.append(f"let si{j}=unsafe{{*indices.get_unchecked({i+j}usize)}};")
        for j in range(2):
            steps.append(f"let v{j}=unsafe{{evals.get_unchecked(si{j})}};")
        for j in range(2):
            for k, letter in enumerate("ab"):
                steps.append(f"let v{j}{letter}=unsafe{{*v{j}.get_unchecked({k})}};")
        steps.append("""
            let mut num=v0a; field_ops::mul_assign(&mut num,&v1b);
            let mut cb_tmp=v0b; field_ops::mul_assign(&mut cb_tmp,&v1a);
            field_ops::add_assign(&mut num,&cb_tmp);
            let mut den=v1a; field_ops::mul_assign(&mut den,&v1b);""")
        steps.extend(["acc=den;" if i == 6 else batch("den"), batch("num"), "}"])
    for i in (1, 0):
        steps.append("{ let si=unsafe{*indices.get_unchecked(" + str(i) + """usize)};
            let es=unsafe{evals.get_unchecked(si)};
            let e0=unsafe{*es.get_unchecked(0)}; let e1=unsafe{*es.get_unchecked(1)};
            let mut v01=e0; field_ops::mul_assign(&mut v01,&e1);""" + batch("v01") + "}")
    same(function(g, name), "\n".join(steps) + " acc }", name)

    for label, bits, target in (("16bits", 16, cols), ("timestamp", 19, cols+1)):
        name = "check_virtual_setup_range_check_" + label
        same(interior(function(g, name)), """
            unsafe {
              let pt=state.prev_point.as_slice().get_unchecked(..24usize);
              let mut result:BabyBearExt6=BabyBearExt6::ZERO;
              let mut prefactor:BabyBearField=BabyBearField::ONE;
              let mut k:usize=0;
              while k<BITSusize {
                let mut t=*pt.get_unchecked(k);
                field_ops::mul_assign_by_base(&mut t,&prefactor);
                field_ops::add_assign(&mut result,&t);
                field_ops::double(&mut prefactor); k+=1;
              }
              while k<24usize {
                let mut t:BabyBearExt6=BabyBearExt6::ONE;
                let p=pt.get_unchecked(k); field_ops::sub_assign(&mut t,p);
                field_ops::mul_assign(&mut result,&t); k+=1;
              }
              if result!=*state.prev_claims.get_unchecked(IDXusize) {
                return Err(E::gkr_virtual_setup_eval_mismatch(IDXusize));
              }
            } Ok(())""".replace("BITS", str(bits)).replace("IDX", str(target)), name)


def stats(label):
    return '#[cfg(feature="verifier_stats")] verifier_common::stats::log("' + label + '");'


def initial(src):
    head = """
        let mut init_challenges=[BabyBearExt6::ZERO;2];
        read_and_verify_pow::<I>(ts,LOOKUP_CHALLENGES_POW_BITS,nd_source);
        draw_field_els_into_after_pow::<DRAW_BUF_CAPACITY>(ts,&mut init_challenges);
        let [lookup_alpha, lookup_additive_challenge]=init_challenges;
        let address_high_bits_shift:u32=0u32;
        let mut evals_commit_buf=CommitBuf::<GKR_EVALS_COMMIT_BUF>::new();
        let evals_data_words=128usize*EXT_DEGREE;
        { let mut i=0; while i<evals_data_words {
            evals_commit_buf.data_write(i,read_reduced_field_el::<I>(nd_source).as_u32_raw_repr());
            i+=1; }}
        ts.commit(&mut evals_commit_buf,evals_data_words);
        let evals_slice:&[BabyBearExt6]=unsafe{evals_commit_buf.data_as(128usize)};
        let mut all_challenges=LazyVec::<BabyBearExt6,{CLAIM_POINT_CAPACITY+1}>::new();
        draw_field_els_into_uninit::<DRAW_BUF_CAPACITY>(ts,&mut all_challenges.spare_capacity_mut()[..5usize],);
        unsafe{all_challenges.set_len(5usize);}
        let batching_challenge=*all_challenges.get(5usize-1);
        let mut eq_buf=LazyVec::<BabyBearExt6,16usize>::new();
        let eq_challenges:&[BabyBearExt6;4usize]=all_challenges.as_slice()[..4usize].try_into().unwrap_unchecked();
        make_eq_poly(eq_challenges,&mut eq_buf);
        let prev_claims=base_layer_claims; prev_claims.clear();"""
    for j in range(8):
        head += ("{let vals:&[BabyBearExt6;16usize]="
                 f"evals_slice[{16*j}usize..{16*(j+1)}usize].try_into().unwrap_unchecked();"
                 "let eq_arr:&[BabyBearExt6;16usize]=eq_buf.as_slice().try_into().unwrap_unchecked();"
                 "let claim=dot_eq(vals,eq_arr);prev_claims.push(claim);}")
    head += """
        let prev_point=claim_point; prev_point.clear();
        for i in 0..4usize {prev_point.push(*all_challenges.get(i));}
        let mut state=LayerState{prev_point,prev_claims,batching_challenge,};
        let mut eval_buf=CommitBuf::<GKR_EVAL_BUF>::new();"""
    for i, _ in reversed(COMPRESSION):
        key = f"DIM_REDUCE_INDICES_{i}"
        order = arr(src, key)
        identity = list(range(8))
        if i == 4:
            require(sorted(order) == identity, key + " must be a permutation")
            last = order
        else:
            require(order == identity, key + " must be identity")
        head += declaration(src, key)[2]
    same(src, head + stats("GKR COMPRESSION INIT"), "initial claims and DIM_REDUCE_INDICES")
    return last


def sumcheck(idx, rounds, inputs, compression):
    name = "dim_reducing" if compression else f"layer_{idx}"
    binding = "let mut" if compression else "let"
    return f"""
        let initial_claim={name}_compute_claim(
            state.prev_claims.as_array::<{inputs}usize>(),state.batching_challenge,);
        let (final_claim,final_eq_prefactor)=
            verify_sumcheck_rounds::<I,E,{rounds}usize,GKR_COMMIT_BUF>(
                ts,initial_claim,state.prev_point.as_mut_slice(),{idx}usize,nd_source,)?;
        {binding} fc_len={rounds}usize;"""


READ_EVALS = """
    {let mut i=0;while i<data_words{
        eval_buf.data_write(i,read_reduced_field_el::<I>(nd_source).as_u32_raw_repr());i+=1;
    }}"""


def compression_stage(src, i, rounds):
    wanted = (sumcheck(i, rounds, 8, True)
              + "let data_words=8usize*2*EXT_DEGREE;" + READ_EVALS
              + "{let evals:&[[BabyBearExt6;2]]=eval_buf.data_as(8usize);"
              + f"let f=dim_reducing_final_step_accumulator(evals,state.batching_challenge,&DIM_REDUCE_INDICES_{i},);"
              + f"verify_final_step_check::<E>(f,final_eq_prefactor,final_claim,{i}usize)?;" + """
        }
        ts.commit(&mut eval_buf,data_words);
        let mut draw_buf=LazyVec::<BabyBearExt6,2>::new();
        draw_field_els_into_uninit::<DRAW_BUF_CAPACITY>(ts,draw_buf.spare_capacity_mut());
        unsafe{draw_buf.set_len(2);}
        let r_last=*draw_buf.get(0); let next_batching=*draw_buf.get(1);
        {let mut i=fc_len;while i>0{
            let coordinate=*state.prev_point.get_unchecked(i-1);
            state.prev_point.set_unchecked(i,coordinate);i-=1;
        }state.prev_point.set_unchecked(0,r_last);}
        fc_len+=1;
        const DIM_REDUCING_EXTRA_CHALLENGES:usize=1;
        const DIM_REDUCING_EQ_SIZE:usize=1<<DIM_REDUCING_EXTRA_CHALLENGES;
        let mut eq2=LazyVec::<BabyBearExt6,DIM_REDUCING_EQ_SIZE>::new();
        make_eq_poly(&[r_last],&mut eq2);
        let evals:&[[BabyBearExt6;DIM_REDUCING_EQ_SIZE]]=eval_buf.data_as(8usize);
        let eq2_arr:&[BabyBearExt6;DIM_REDUCING_EQ_SIZE]=eq2.as_slice().try_into().unwrap_unchecked();
        state.prev_claims.clear();
        for i in 0..8usize{let e=evals.get_unchecked(i);state.prev_claims.push(dot_eq(e,eq2_arr));}
        state.batching_challenge=next_batching;state.prev_point.set_len(fc_len);
    """ + stats(f"GKR COMPRESSION LAYER {i}"))
    same(src, wanted, f"compression layer {i}")


def finish_gkr(src):
    wanted = """
        read_and_verify_pow::<I>(ts,BATCHED_PROXIMITY_POW_BITS,nd_source);
        state.batching_challenge=draw_single_field_el_after_pow(ts);
        let permutation_read_product:BabyBearExt6;
        let permutation_write_product:BabyBearExt6;
        let inits_and_teardowns_read_product:BabyBearExt6=BabyBearExt6::ONE;
        let inits_and_teardowns_write_product:BabyBearExt6=BabyBearExt6::ONE;
        {let mut read_product=BabyBearExt6::ONE;for i in 0..16usize{
            let eval=*evals_slice.get_unchecked(i);field_ops::mul_assign(&mut read_product,&eval);}
         let mut write_product=BabyBearExt6::ONE;for i in 0..16usize{
            let eval=*evals_slice.get_unchecked(16usize+i);field_ops::mul_assign(&mut write_product,&eval);}
         permutation_read_product=read_product;permutation_write_product=write_product;}"""
    for j in range(3):
        start = (j+1)*32
        wanted += ("""
            {let mut acc_num=BabyBearExt6::ZERO;let mut acc_den=BabyBearExt6::ONE;
             for i in 0..16usize{"""
            + f"let n=*evals_slice.get_unchecked({start}usize+i);"
            + f"let d=*evals_slice.get_unchecked({start+16}usize+i);" + """
              field_ops::mul_assign(&mut acc_num,&d);let mut t=n;
              field_ops::mul_assign(&mut t,&acc_den);field_ops::add_assign(&mut acc_num,&t);
              field_ops::mul_assign(&mut acc_den,&d);}
             if !acc_num.is_zero()||acc_den.is_zero(){"""
            + f"return Err(E::gkr_lookup_identity_failed({j}usize));" + "}}")
    wanted += stats("GKR MAIN OUTPUT") + """
        Ok(GKRVerifierOutput{permutation_read_product,permutation_write_product,
           inits_and_teardowns_read_product,inits_and_teardowns_write_product,
           whir_batching_challenge:state.batching_challenge,})"""
    same(src, wanted, "batch, lookup identities and WHIR handoff")


def stages(g):
    body = interior(function(g, "verify_gkr"))
    start = re.match(r"unsafe\s*\{", body)
    require(start and brace_end(body, start.end()-1) == len(body), "verify_gkr block")
    body = body[start.end():-1].strip()
    first = re.search(r"\{\s*let\s+initial_claim\s*=", body)
    require(first, "missing GKR stages")
    last = initial(body[:first.start()])
    todo = body[first.start():]
    main = []
    for i, rounds in COMPRESSION + [(i, MAIN_ROUNDS) for i in range(3, -1, -1)]:
        end = brace_end(todo, 0)
        stage, todo = todo[1:end-1].strip(), todo[end:].strip()
        if i >= 4:
            compression_stage(stage, i, rounds)
        else:
            main.append((i, stage))
    finish_gkr(todo)
    return last, main


def layout(stage, i, n, extra):
    """Return claim-to-tape map on regular ++ extra, and the Rust use site."""
    if not extra:
        require(i != 0, "missing base layout")
        return list(range(n)), (
            "ts.commit(&mut eval_buf,data_words);let next_batching=draw_single_field_el(ts);"
            f"fold_standard_claims::<{n}usize,GKR_ADDRS,GKR_EVAL_BUF>(&eval_buf,state.prev_claims);")
    total = n + extra
    expected = f"const NUM_EXTRA_EVALS:usize={extra}usize;" + """
        {let mut i=0;while i<NUM_EXTRA_EVALS*EXT_DEGREE {
          eval_buf.data_write(data_words+i,read_reduced_field_el::<I>(nd_source).as_u32_raw_repr(),);
          i+=1;}}
        let mut extra_evals=LazyVec::<BabyBearExt6,NUM_EXTRA_EVALS>::new();
        {let slice:&[BabyBearExt6]=unsafe{eval_buf.data_as(NUM_AT_POINT_EVALS+NUM_EXTRA_EVALS)};
          let mut k=NUM_AT_POINT_EVALS;
          while k<NUM_AT_POINT_EVALS+NUM_EXTRA_EVALS{
            extra_evals.push(unsafe{*slice.get_unchecked(k)});k+=1;}}
        ts.commit(&mut eval_buf,data_words+NUM_EXTRA_EVALS*EXT_DEGREE);
        let next_batching=draw_single_field_el(ts);
        let final_step_evals:&[[BabyBearExt6;1]]=unsafe{eval_buf.data_as(NUM_AT_POINT_EVALS)};
        state.prev_claims.clear(); {"""
    if i == 0:
        kinds, positions = arr(stage, "LAYOUT_KIND"), arr(stage, "LAYOUT_POS")
        require(len(kinds) == len(positions) == total, "base layout length")
        mapping = []
        for k, p in zip(kinds, positions):
            require(k in (0, 1) and p < (n, extra)[k], f"layout bank {k}, index {p}")
            mapping.append(p if k == 0 else n + p)
        expected += declaration(stage, "LAYOUT_KIND")[2] + declaration(stage, "LAYOUT_POS")[2]
        expected += f"let mut i=0usize;while i<{total}usize" + """{
            let kind=unsafe{*LAYOUT_KIND.get_unchecked(i)};
            let pos=unsafe{*LAYOUT_POS.get_unchecked(i)};
            let claim:BabyBearExt6=if kind==0usize{unsafe{final_step_evals.get_unchecked(pos)[0]}}
                else{*extra_evals.get(pos)};
            state.prev_claims.push(claim);i+=1;}}"""
    else:
        # EXTRA_POS is a stream of (destination, extra index), never a map
        # to be sorted by the checker. Require every destination in order.
        rows = arr(stage, "EXTRA_POS", 2)
        require(len(rows) == extra, "EXTRA_POS length")
        mapping = []
        ep = regular = 0
        for dst in range(total):
            if ep < extra and rows[ep][0] == dst:
                mapping.append(n + rows[ep][1])
                ep += 1
            else:
                mapping.append(regular)
                regular += 1
        require(ep == extra and regular == n, "EXTRA_POS order or bounds")
        expected += declaration(stage, "EXTRA_POS")[2]
        expected += ("let mut regular_idx:usize=0;let mut ep_idx:usize=0;let mut merged_idx:usize=0;"
                     f"while merged_idx<{total}usize{{if ep_idx<{extra}usize" + """
            && EXTRA_POS[ep_idx].0==merged_idx {
               state.prev_claims.push(*extra_evals.get(EXTRA_POS[ep_idx].1));ep_idx+=1;
            }else{state.prev_claims.push(final_step_evals.get_unchecked(regular_idx)[0]);
              regular_idx+=1;} merged_idx+=1;}}""")
    require(sorted(mapping) == list(range(total)), "layout is not a permutation")
    return mapping, expected


def main_site(stage, i, inputs, n, extra):
    mapping, placement = layout(stage, i, n, extra)
    prefix = (sumcheck(i, MAIN_ROUNDS, inputs, False)
              + f"const NUM_AT_POINT_EVALS:usize={n}usize;"
              + "let data_words=NUM_AT_POINT_EVALS*EXT_DEGREE;" + READ_EVALS
              + "{let evals:&[[BabyBearExt6;1]]=eval_buf.data_as(NUM_AT_POINT_EVALS);"
              + f"let f=layer_{i}_final_step_accumulator(" + """
                evals,state.batching_challenge,lookup_additive_challenge,lookup_alpha,
                &external_challenges.permutation_argument_linearization_challenges,
                external_challenges.permutation_argument_additive_part,address_high_bits_shift,
                &initial_transcript.inits_and_teardowns_top_bits,);"""
              + f"verify_final_step_check::<E>(f[0],final_eq_prefactor,final_claim,{i}usize)?;"
              + "}" + placement)
    end = ("state.batching_challenge=next_batching;debug_assert_eq!(state.prev_point.len(),fc_len);"
           + stats(f"GKR MAIN LAYER {i}"))
    # cache_rows parses exactly the remaining interval, including empty cases.
    require(compact(stage).startswith(compact(prefix)), "main sumcheck, reads or placement")
    require(compact(stage).endswith(compact(end)), "missing main layer transition")
    lookup, perm, targets = cache_rows(stage, n + extra)
    return mapping, lookup, perm, targets


def claim_rows(g, i, inputs, arities, polynomials, previous_targets):
    name = f"layer_{i}_compute_claim"
    claim = function(g, name)
    rows = arr(claim, "DESCS", 3)
    same(claim, f"unsafe fn {name}(output_claims:&[BabyBearExt6;{inputs}usize],"
         "batch_base:BabyBearExt6,)->BabyBearExt6{" + declaration(claim, "DESCS")[2]
         + "super::common::compute_claim(output_claims,&DESCS,batch_base)}", name)
    # A mere flattened [0..used) check misses split/merged pairs and padding.
    require(len(rows) <= len(arities), "more DESCS than gate outputs")
    used = 0
    for j, (row, width) in enumerate(zip(rows, arities)):
        expected = [width, used, used+1 if width == 2 else 0]
        require(row == expected, f"DESCS[{j}]: expected {expected}, got {row}")
        used += width
    require(used <= inputs and previous_targets == list(range(used, inputs)),
            f"DESCS covers {used}/{inputs}, preceding cache targets {previous_targets}")
    tail = arities[len(rows):]
    require(all(a == 1 for a in tail) and all(polynomials[len(rows):]),
            "high zero claims must come from singleton polynomial constraints")
    return used, len(tail)


def main_tables(g, tag, addresses, cols, lookup_bits):
    order, layers = stages(g)
    defs = {}
    inputs, pending = 8, []
    words = 0
    for i, stage in layers:
        name = tag + str(i)
        try:
            n = scalar(stage, "NUM_AT_POINT_EVALS")
            extra = scalar(stage, "NUM_EXTRA_EVALS") if "NUM_EXTRA_EVALS" in stage else 0
            require(0 < n <= n+extra <= addresses, "evaluation dimensions outside buffer")
            mapping, lookup, perm, targets = main_site(stage, i, inputs, n, extra)
            gates, arities, polynomials = gate_rows(function(g, f"layer_{i}_final_step_accumulator"), n)
            used, zeros = claim_rows(g, i, inputs, arities, polynomials, pending)
            cfg = mk(i, n, extra, inputs, used)
            inputs, pending = n + extra, targets
            words += EXT * (4 * MAIN_ROUNDS + inputs)
            expr = f"List.range {inputs}" if mapping == list(range(inputs)) else ls(mapping)
            defs[name] = f"def {name} : Main := " + mk(cfg, zeros, expr, gates, lookup, perm)
        except ValueError as exc:
            raise Mismatch(f"{name}: {exc}") from exc
    require(inputs == addresses and sum(cols)+2 <= inputs, "base claims vs addresses")
    spec = tag + "Spec"
    defs[spec] = f"def {spec} : Spec := " + mk(*cols, addresses, lookup_bits, ls(order), ls(defs))
    return defs, words


def signature(src, name, args, result, generics=None):
    if generics is None:
        generics = "I: NonDeterminismSource<BabyBearField>, E: ErrorCreator"
    head = function(src, name).split("{", 1)[0]
    same(head, f"fn {name}<{generics}>({args}){result}", name + " argument order")


def check_signatures(g, dispatch, w):
    """Check ordered bindings, including same-typed point and claim slices."""
    g_args = """
        external_challenges: &GKRExternalChallenges<BabyBearField, BabyBearExt6>,
        initial_transcript: &ConcreteInitialTranscript,
        ts: &mut ::verifier_common::structs::TranscriptState,
        nd_source: &mut I,
        claim_point: &mut LazyVec<BabyBearExt6, CLAIM_POINT_CAPACITY>,
        base_layer_claims: &mut LazyVec<BabyBearExt6, GKR_ADDRS>,"""
    g_result = "-> Result<ConcreteGKRVerifierOutput, E::Error>"
    signature(g, "verify_gkr", g_args, g_result)
    signature(dispatch, "verify_gkr", g_args.replace("ts:", "transcript_state:", 1), g_result)
    transcript = "initial_transcript:&ConcreteInitialTranscript,"
    ts = "ts:&mut TranscriptState,"
    base = "batching_challenge:BabyBearExt6,base_layer_claims:&[BabyBearExt6],"
    point = "z_initial:&[BabyBearExt6],"
    source = "nd_source:&mut I,"
    done = "->Result<(),E::Error>"
    signature(w, "verify_whir", transcript+ts+base+point+source, done)
    signature(dispatch, "verify_whir", transcript +
              "transcript_state:&mut ::verifier_common::structs::TranscriptState,"
              + "whir_" + base + "initial_claim_point:&[BabyBearExt6]," + source, done)
    buf = "hash_buf:&mut AlignedArray64<MaybeUninit<u32>,WHIR_HASH_BUF_SIZE>,"
    previous = "claim:BabyBearExt6,prev_oracle_cap:&[u32;WHIR_CAP_WORDS],"
    acc = ("accumulator:&mut ::verifier_common::whir::WhirAccumulator<"
           "BabyBearField,BabyBearExt6,MAX_POW_ENTRIES,WHIR_OOD_ENTRIES,>,")
    cap = "->Result<(BabyBearExt6,[u32;WHIR_CAP_WORDS]),E::Error>"
    for phase, args, result in (
        ("initial", transcript+ts+buf+base, cap),
        ("internal", ts+buf+previous+"round_idx:usize,", cap),
        ("final", ts+buf+previous, done),
    ):
        signature(w, f"verify_{phase}_whir_round", args+point+acc+source, result)
    samples = "".join(f"ood_{k}:&LazyVec<BabyBearExt6,MAX_OOD_SAMPLES>,"
                      for k in ("points", "values"))
    signature(w, "read_ood_samples", ts+"committed_oracle:usize," +
              samples.replace("&LazyVec", "&mut LazyVec")+source, "",
              "I:NonDeterminismSource<BabyBearField>")
    signature(w, "accumulate_ood_samples",
              acc.replace("MAX_POW_ENTRIES", "MAX_POW").replace("WHIR_OOD_ENTRIES", "MAX_OOD")
              + samples + "delinearization_challenge:BabyBearExt6,",
              "->(BabyBearExt6,BabyBearExt6)", "const MAX_POW:usize,const MAX_OOD:usize")


# A grammar of checked top-level Lean commands, with the table slots supplied
# by Rust. Restrict to the generated concrete syntax so expressions such as
# "list.reverse", extra projections and shadow declarations cannot silently
# match their numeric literals. No imported code is executed.
LEAN_COMMAND = re.compile(
    r"(?m)^(?:(?:private|protected|noncomputable|partial)\s+)*"
    r"(def|abbrev|theorem|structure|inductive|variable|namespace|end|open|"
    r"attribute|import|set_option|instance|example|#print)\s+([.\w']+)")


def commands(s):
    points = list(LEAN_COMMAND.finditer(s))
    result = {}
    for i, p in enumerate(points):
        if p[1] not in {"def", "abbrev", "structure", "inductive", "theorem"}:
            continue
        stop = points[i+1].start() if i+1 < len(points) else len(s)
        require(p[2] not in result, f"duplicate Lean declaration {p[2]}")
        result[p[2]] = s[p.start():stop].strip()
    return result


def compare_defs(actual, expected):
    for name, want in expected.items():
        require(name in actual, "missing Lean declaration " + name)
        same(actual[name], want, "Lean " + name)


def family_cases(signature, values):
    return (f"def Family.{signature}\n" +
            "\n".join(f" | .{tag} => {values[tag]}" for tag, _, _ in FAMILIES))


def dispatch(offsets, totals):
    return {
        "Family": "inductive Family where " + " ".join("| " + t for t, _, _ in FAMILIES)
                  + " deriving DecidableEq",
        "Family.kind": family_cases("kind : Family → Kind", {t: "." + k for t, k, _ in FAMILIES}),
        "Family.slot": family_cases("slot : Family → Fin 4",
                                    {t: i for i, (t, _, _) in enumerate(FAMILIES)}),
        "Family.spec": family_cases("spec : Family → Spec", {t: t+"Spec" for t, _, _ in FAMILIES}),
        "Family.whirOffset": family_cases("whirOffset : Family → Nat", offsets),
        "Family.fixedWords": family_cases("fixedWords : Family → Nat", totals),
        "Family.calls": family_cases("calls (body : Body) : Family → Calls",
                                     {t: "body."+field for t, _, field in FAMILIES}),
        "continuation": ("def continuation : Kind → Words → Batch → NC4.Sidecar.Plan Unit\n"
                         + "\n".join(f"| .{k} => reader .{t}" for t, k, _ in FAMILIES)
                         + "\n| _ => fun _ _ => .reject"),
    }


def round_checks(rows, batch, front):
    folds, _, ood, _, queries, widths, _, blocks, _ = zip(*rows)
    depths = [width-4 for width in widths]
    internal = max(depths[1:-1])
    capacity = [depths[0]] + [internal]*(len(rows)-2) + [depths[-1]]
    # This boundary is the model's policy for the 16-node caps. The Rust
    # sources in scope show which predicate is called and where its bit goes.
    multi = ["true" if q >= 32 else "false" for q in queries]
    work_count = 1 + sum(folds) + sum(x != 0 for x in ood) + len(rows)
    return {
        "tables": """theorem tables (f : Family) :
            f.spec.valid = true ∧ (Ledger.table .ff09 f.kind).work = f.spec.lookupBits :=
            by cases f <;> decide +kernel""",
        "capacity": ("def capacity (r : Round) := if r.folds = 1 then "
                     f"{capacity[0]} else if r.oodBits = 0 then {capacity[-1]} else {internal}"),
        "round_sizes": f"""theorem round_sizes :
            DenseWhir.schedule.map DenseWhir.Round.folds = {ls(folds)} ∧
            DenseWhir.schedule.map DenseWhir.Round.queries = {ls(queries)} ∧
            DenseWhir.schedule.map depth = {ls(depths)} ∧
            DenseWhir.schedule.map capacity = {ls(capacity)} ∧
            DenseWhir.schedule.map multi = {ls(multi)} ∧
            DenseWhir.schedule.map (fun r => 8*r.blocks) = {ls(DIGEST*b for b in blocks)}
            := by decide +kernel""",
        "widths": f"""theorem widths (f : Family) :
            (program f.spec).filterMap Op.bits = WorkStops.CPU.Widths.ff09 f.kind ∧
            ((program f.spec).filterMap Op.bits).length = {work_count} :=
            by cases f <;> decide +kernel""",
        "offsets": f"""theorem offsets (f : Family) :
            {front} + cost f.spec (gkrOps f.spec) = f.whirOffset ∧
            {front} + cost f.spec (program f.spec) = f.fixedWords :=
            by cases f <;> decide +kernel""",
        "Op.bits": f"""def Op.bits : Op → Option Nat
            | .batch => some {batch}
            | .foldWork n | .oodWork n => some n
            | .queries r => some r.queryBits
            | _ => none""",
        "State.finish": f"""def State.finish (s : State) : Bool :=
            match s.point with
            | [z] =>
              s.todo.isEmpty && s.coeffs.length == 2 && s.agreements.length == {queries[-1]} &&
              s.agreements.all (fun pair => equal (horner s.coeffs pair.1) pair.2) &&
              s.terms.length == {sum(queries[:-1]) + len(rows)-1} &&
              equal (DenseWhir.expected z s.scale s.terms s.coeffs) s.claim
            | _ => false""",
    }


def word_counts(c, rows, main_words, cols):
    """Fixed reads only. Never assign a fixed length to a sibling path."""
    cap = scalar(c, "CAP_SIZE") * DIGEST
    front = 3*cap + 2 + EXT*scalar(c, "GKR_EVALS")
    require(front == 1154, "registered prefix length")
    compression = sum(EXT*(4*rounds + 2*8) for _, rounds in COMPRESSION)
    offset = front + compression + main_words + 2  # batch work
    total = offset
    for i, (folds, _, ood, _, queries, *_) in enumerate(rows):
        total += folds * (3*EXT + 2)
        total += cap + 2 + EXT if ood else EXT*scalar(c, "FINAL_MONOMIALS_LEN")
        leaf = sum(cols)*2 if i == 0 else EXT*(1 << folds)
        total += 2 + queries*leaf
    return front, offset, total


def dense_schedule(s, rows, batch):
    decls = commands(s)
    fields = "folds foldBits oodBits queryBits queries width cosetBits blocks domainLog".split()
    compare_defs(decls, {
        "Round": "structure Round where " + " ".join(f"{f} : Nat" for f in fields),
        "schedule": "def schedule : List Round := " + ls(mk(*row) for row in rows),
        "Round.bits": """def Round.bits (r : Round) := List.replicate r.folds r.foldBits ++
            (if r.oodBits = 0 then [] else [r.oodBits]) ++ [r.queryBits]""",
        "widths": f"def widths := 0 :: {batch} :: schedule.flatMap Round.bits",
        "query": """def query (r : Round) (raw : Words) (i : Nat) :=
            let j := i*r.width
            let lo := (atWord raw (1+j/32)).toNat
            let hi := (atWord raw (2+j/32)).toNat
            ((lo + hi*2^32) / 2^(j%32)) % 2^r.width""",
        "revBits": """def revBits : Nat → Nat → Nat
            | 0,_ => 0 | k+1,n => (n%2)*2^k + revBits k (n/2)""",
        "tree": """def tree (r : Round) (i : Nat) :=
            revBits r.cosetBits i * 2^(r.width-r.cosetBits) + i / 2^r.cosetBits""",
        "Query": "structure Query where tree : Nat index : Nat input : Nat deriving DecidableEq",
        "ordered": """def ordered (r : Round) (raw : Words) : List Query :=
            let original := (List.range r.queries).map fun j =>
                let i := query r raw j
                Query.mk (tree r i) i j
            original.mergeSort (fun a b => decide
                (a.tree < b.tree ∨ (a.tree = b.tree ∧ a.input ≤ b.input)))""",
    })


def cpu_schedule(s, rows, batch):
    decls = commands(s)
    compare_defs(decls, {
        "Round": "structure Round where folds : Nat foldBits : Nat queryBits : Nat oodBits : Nat",
        "rounds": """def rounds : List Round → List Nat
          | [] => []
          | r :: rs =>
            let ood := (rs.head?.map Round.oodBits).getD 0
            (if r.foldBits = 0 then [] else List.replicate r.folds r.foldBits) ++
            (if ood = 0 then [] else [ood]) ++ [r.queryBits] ++ rounds rs""",
        "widths": "def widths (batch : Nat) (rs : List Round) := batch :: rounds rs",
    })
    # CPU stores the work of the current OOD sample on the *next* oracle.
    cpu = ls(mk(row[0], row[1], row[3], rows[i-1][2] if i else 0)
             for i, row in enumerate(rows))
    require("ff09" in decls, "missing CPU.Widths.ff09")
    head, *arms = decls["ff09"].split("|")
    same(head, "def ff09 : Schedule", "CPU ff09")
    for _, kind, _ in FAMILIES:
        matches = [a for a in arms if re.match(r"\s*\."+kind+r"\b", a)]
        require(len(matches) == 1, "missing or ambiguous CPU schedule " + kind)
        same(matches[0], f".{kind} => widths {batch} {cpu}", "CPU ff09 " + kind)


def gkr_schedule(s, rows, batch):
    count, (first, initial_rounds) = len(COMPRESSION), COMPRESSION[0]
    compare_defs(commands(s), {
        "schedule": f"def schedule := (List.range {count}).map fun j => ({first}-j,{initial_rounds}+j)"
    })


COMPANIONS = {
    "NativeWorkAppDenseWhir.lean": dense_schedule,
    "NativeWorkWidths.lean": cpu_schedule,
    "NativeUnifiedLayers.lean": gkr_schedule,
}


# Invariant Lean schema and execution grammar. The variable declarations
# (all data records, ordered dispatches, offsets, capacity, final counts
# and round vectors) are generated separately. Constraining consumers also
# catches changing a selector while leaving the referenced rows untouched.
READER_GRAMMAR = """
structure Main where
  cfg : Gkr.Config
  zeros : Nat
  layout : List Nat
  gates : List Gkr.Generated.Block
  lookup : List Gkr.Lookup.Check
  perm : List Gkr.Permutation.Check

structure Spec where
  memory : Nat
  witness : Nat
  setup : Nat
  addresses : Nat
  lookupBits : Nat
  lastOrder : List Nat
  mains : List Main

def Spec.cols (p : Spec) := p.memory + p.witness + p.setup

def permutationOK (n : Nat) (xs : List Nat) : Bool :=
  xs.length == n && (List.range n).all xs.contains

def Main.valid (m : Main) : Bool :=
  let c := m.cfg
  let n := c.regular + c.extra
  decide (c.used ≤ c.inputs) && permutationOK n m.layout &&
    m.gates.all (Gkr.Generated.Block.fits c.regular) &&
    (m.gates.map Gkr.Generated.Block.terms).sum == c.used + m.zeros &&
    m.lookup.all (Gkr.Lookup.fits n) && m.perm.all (Gkr.Permutation.fits n)

def Spec.valid (p : Spec) : Bool :=
  permutationOK 8 p.lastOrder && p.mains.all Main.valid &&
    p.mains.map (fun m => m.cfg.idx) == [3,2,1,0] &&
    (p.mains.map (fun m => m.cfg.inputs) ++ [p.addresses]) ==
      (8 :: p.mains.map (fun m => m.cfg.regular + m.cfg.extra)) &&
    decide (p.cols + 2 ≤ p.addresses)

structure Input where
  spec : Spec
  init : Initial
  evals : Words
  ctx : Gkr.Generated.Context

def lookupSeed (e : Words) (b : Batch) : Seed :=
  let p := b.init
  let s := Blake.hashes.hash (p.tops ++ e ++ p.setup ++ p.memory ++ p.witness)
  Gkr.proofSeed Blake.hashes s b.nonce

def incoming (f : Family) (e : Words) (b : Batch) : Input :=
  let s := lookupSeed e b
  let raw := List.ofFn s ++ List.ofFn (Blake.hashes.hash (List.ofFn s))
  ⟨f.spec,b.init,b.evals,⟨e,b.init.tops,((raw.drop 1).take 12).map reduceRaw⟩⟩

def firstSeed (e : Words) (b : Batch) : Seed :=
  Blake.hashes.chain (Blake.hashes.hash (List.ofFn (lookupSeed e b))) b.evals

def initialLayer (s : Seed) (xs : Words) : Gkr.Layer :=
  let d := Gkr.draw Blake.hashes s 4
  let raw := (d.1.take 30).map reduceRaw
  let pt := Ext.group 4 raw
  let weights := Ext.eqs pt
  let cs := (List.range 8).map fun i => dot (Ext.group 16 (xs.drop (96*i))) weights
  ⟨d.2,pt,cs,Ext.get raw 4⟩

def reduceOK (p : Spec) (i : Nat) (base : Elem) (req : Gkr.Request) (xs : Words) :=
  let ord := if i = 4 then p.lastOrder else List.range 8
  let a := fun (j : Nat) => Ext.get xs (2 * (ord[j]?.getD 0))
  let b := fun (j : Nat) => Ext.get xs (2 * (ord[j]?.getD 0) + 1)
  let cs := (List.range 8).map fun j =>
    if j = 2 ∨ j = 4 ∨ j = 6 then add (mul (a j) (b (j+1))) (mul (b j) (a (j+1)))
    else mul (a j) (b j)
  equal (mul (horner cs base) req.weight) req.claim

def reducedLayer (s : Seed) (pt : List Elem) (xs : Words) : Gkr.Layer :=
  let d := Gkr.draw Blake.hashes (Blake.hashes.chain s xs) 2
  let raw := (d.1.take 12).map reduceRaw
  let r := Ext.get raw 0
  let weights := Ext.eqs [r]
  let cs := (List.range 8).map fun j => dot (Ext.group 2 (xs.drop (12*j))) weights
  ⟨d.2,r :: pt,cs,Ext.get raw 1⟩

def gateValues (a : Input) (m : Main) (xs : Words) :=
  m.gates.reverse.flatMap (Gkr.Generated.Block.values a.ctx xs)

def mainOK (a : Input) (m : Main) (base : Elem) (req : Gkr.Request) (xs : Words) :=
  equal (mul (horner (gateValues a m xs) base) req.weight) req.claim

def cachedOK (a : Input) (m : Main) (pt cs : List Elem) : Bool :=
  Gkr.Lookup.verify m.lookup a.ctx.alpha cs &&
  Gkr.Permutation.verify m.perm a.ctx.external cs &&
  (m.cfg.idx != 0 ||
    (equal (Gkr.Generated.rangeCheck 16 pt) (cs[a.spec.cols]?.getD zero) &&
     equal (Gkr.Generated.rangeCheck 19 pt) (cs[a.spec.cols+1]?.getD zero)))

abbrev Hash := NC4.Sidecar.Digest

structure Route where
  count : Nat
  apply : Hash → Words → Option Whir.Saved

def ascend (multi : Bool) (capacity : Nat) (capWords : Words) (i j : Nat) :
    Nat → Nat → List Item → Route
  | 0, l, stack =>
    ⟨0,fun d _ =>
      if List.ofFn d = (capWords.drop ((i >>> l)*8)).take 8 then some ⟨stack,none⟩
      else none⟩
  | n+1, l, stack =>
    match (if multi then decideLevel i j l stack else Action.ask) with
    | .defer =>
      ⟨0,fun d _ => if stack.length < capacity then some ⟨⟨l,d⟩::stack,none⟩ else none⟩
    | .reuse left rest =>
      let after := ascend multi capacity capWords i j n (l+1) rest
      ⟨after.count,fun d xs => after.apply (Whir.parent left d) xs⟩
    | .ask =>
      let after := ascend multi capacity capWords i j n (l+1) stack
      ⟨after.count+1,fun d xs =>
        let other := NC4.Sidecar.Stack.decode (xs.take 8)
        let next := if (i >>> l) &&& 1 = 1 then Whir.parent other d else Whir.parent d other
        after.apply next (xs.drop 8)⟩

inductive Bank where
  | memory | witness | setup | later

abbrev Round := DenseWhir.Round

abbrev Query := DenseWhir.Query

def multi (r : Round) := decide (32 ≤ r.queries)

def depth (r : Round) := r.width - CAP_BITS

def route (r : Round) (capWords : Words) (i j : Nat) (s : Whir.Saved) :=
  if multi r && j == i then Route.mk 0 (fun d _ => some ⟨s.stack,some d⟩)
  else ascend (multi r) (capacity r) capWords i j (depth r) 0 s.stack

inductive Op where
  | cubic (layer pos used : Nat)
  | compress (layer : Nat)
  | regular (m : Main)
  | extra (m : Main)
  | batch
  | quadratic
  | foldWork (bits : Nat)
  | cap
  | oodWork (bits : Nat)
  | value
  | monomials
  | queries (r : Round)
  | data (r : Round) (k : Bank)
  | auth (r : Round) (k : Bank)

def Op.fixed (p : Spec) : Op → Nat
  | .cubic .. => CUBIC_WORDS
  | .compress _ => PAIR_WORDS
  | .regular m => 6*m.cfg.regular
  | .extra m => 6*m.cfg.extra
  | .batch | .foldWork _ | .oodWork _ | .queries _ => 2
  | .quadratic => QUAD_WORDS
  | .cap => CAP_WORDS
  | .value => 6
  | .monomials => MONO_WORDS
  | .data _ .memory => 2*p.memory
  | .data _ .witness => 2*p.witness
  | .data _ .setup => 2*p.setup
  | .data r .later => 6*2^r.folds
  | .auth .. => 0

def Op.fields : Op → Bool
  | .cubic .. | .compress _ | .regular _ | .extra _ | .quadratic
  | .value | .monomials | .data .. => true
  | _ => false

def compressionOps (z : Nat × Nat) : List Op :=
  (List.range z.2).map (fun j => Op.cubic z.1 j 8) ++ [.compress z.1]

def mainOps (m : Main) : List Op :=
  (List.range ROUNDS).map (fun j => Op.cubic m.cfg.idx j m.cfg.used) ++ [.regular m,.extra m]

def gkrOps (p : Spec) : List Op :=
  Gkr.schedule.flatMap compressionOps ++ p.mains.flatMap mainOps ++ [.batch]

def openOps (r : Round) : List Op :=
  let banks : List Bank := if r.folds = 1 then [.memory,.witness,.setup] else [.later]
  banks.flatMap fun k => [Op.data r k,.auth r k]

def roundOps (r : Round) : List Op :=
  (List.replicate r.folds [Op.quadratic,.foldWork r.foldBits]).flatten ++
  (if r.oodBits = 0 then [Op.monomials] else [.cap,.oodWork r.oodBits,.value]) ++
  [.queries r] ++ (List.replicate r.queries (openOps r)).flatten

def whirOps : List Op := DenseWhir.schedule.flatMap roundOps

def program (p : Spec) : List Op := gkrOps p ++ whirOps

def cost (p : Spec) (ops : List Op) := (ops.map (Op.fixed p)).sum

structure State where
  seed : Seed
  point : List Elem
  claims : List Elem
  base : Elem
  req : Gkr.Request := ⟨zero,Ext.one⟩
  fresh : List Elem := []
  pending : Words := []
  claim : Elem := zero
  gamma : List Elem := []
  scale : Elem := Ext.one
  terms : List DenseWhir.Term := []
  alphas : List Elem := []
  outside : Elem := zero
  weights : Array Elem := #[]
  priorCap : Words := []
  newCap : Words := []
  todo : List Query := []
  prev : Option Nat := none
  paths : Whir.Paths := {}
  data : Words := []
  coeffs : List Elem := []
  agreements : List (Elem × Elem) := []

def reset (l : Gkr.Layer) : State :=
  {seed := l.seed, point := l.point, claims := l.claims, base := l.base}

def start (e : Words) (b : Batch) := reset (initialLayer (firstSeed e b) b.evals)

def State.saved (s : State) : Bank → Whir.Saved
  | .memory | .later => s.paths.memory
  | .witness => s.paths.witness
  | .setup => s.paths.setup

def State.save (s : State) (v : Whir.Saved) : Bank → Whir.Paths
  | .memory | .later => {s.paths with memory := v}
  | .witness => {s.paths with witness := v}
  | .setup => {s.paths with setup := v}

def anchor (a : Input) (s : State) : Bank → Words
  | .memory => a.init.memory
  | .witness => a.init.witness
  | .setup => a.init.setup
  | .later => s.priorCap

def planPath (a : Input) (s : State) (r : Round) (k : Bank) : Route :=
  let i := (s.todo.head?.map DenseWhir.Query.tree).getD Whir.endIndex
  let j := (s.todo.tail.head?.map DenseWhir.Query.tree).getD Whir.endIndex
  route r (anchor a s k) i j (s.saved k)

def Op.siblings (a : Input) (s : State) : Op → Nat
  | .auth r k => (planPath a s r k).count
  | _ => 0

def Op.size (a : Input) (s : State) (o : Op) := o.fixed a.spec + 8*o.siblings a s

def cubicStep (s : State) (pos used : Nat) (xs : Words) : Option State := do
  let x::xs' := s.point | none
  let q := if pos = 0 then Gkr.Request.mk (horner (s.claims.take used) s.base) Ext.one else s.req
  guard (Gkr.roundOK q xs)
  let u := Gkr.step Blake.hashes s.seed x xs
  return {s with seed := u.1, point := xs', fresh := s.fresh ++ [u.2.1], req := u.2.2}

def proof (s : State) (bits : Nat) (xs : Words) : Option Seed := do
  let d := Gkr.proofSeed Blake.hashes s.seed xs
  guard (Whir.work bits d)
  return d

def folding (s : State) (bits : Nat) (xs : Words) : Option State := do
  let z::zs := s.point | none
  let d ← proof s bits xs
  let alpha := Whir.afterPow d
  return {s with seed := d, point := zs, alphas := s.alphas ++ [alpha],
                 claim := horner (Ext.group 3 s.pending) alpha,
                 scale := mul s.scale (Gkr.equalityFactor z alpha),
                 terms := s.terms.map (DenseWhir.advance alpha)}

def drawQueries (s : State) (r : Round) (xs : Words) : Option State := do
  let d ← proof s r.queryBits xs
  let draw := Gkr.draw Blake.hashes d r.blocks
  let qs := DenseWhir.ordered r draw.1
  let u := {s with seed := draw.2, todo := qs, prev := none, paths := {}, data := []}
  if r.oodBits = 0 then return u
  let next := Blake.hashes.hash (List.ofFn draw.2)
  let delta := Ext.get ((List.ofFn next).map reduceRaw) 0
  return {u with seed := next, terms := ⟨s.outside,delta⟩ :: s.terms,
                 weights := ((Whir.powers delta (r.queries+2)).drop 2).toArray,
                 claim := add s.claim (mul (Ext.get s.pending 0) delta)}

def foldBase (gamma : List Elem) (alpha : Elem) (i : Nat) (xs : Words) : Elem :=
  let lane := fun (j : Nat) =>
    dot gamma ((List.range gamma.length).map fun k => Whir.embed (atWord xs (2*k+j)))
  let a := lane 0
  let b := lane 1
  let ratio := mul alpha (Whir.ofNat (Whir.powBase Whir.generatorInv (2*i)))
  mul (add (add a b) (mul (sub a b) ratio)) Whir.half

def saveData (s : State) (r : Round) (k : Bank) (xs : Words) : Option State := do
  let q::_ := s.todo | none
  guard (!multi r || checkDuplicate q.tree s.prev (s.saved k).held (Whir.leafHash xs))
  return {s with pending := xs}

def authenticate (a : Input) (s : State) (r : Round) (k : Bank) (xs : Words) :
    Option State := do
  let q::qs := s.todo | none
  let saved ← (planPath a s r k).apply (Whir.leafHash s.pending) xs
  let u := {s with paths := s.save saved k, data := s.data ++ s.pending}
  match k with
  | .memory | .witness => return u
  | .setup | .later =>
    let folded := if r.folds = 1 then
        foldBase s.gamma (s.alphas.headD zero) q.index u.data
      else dot (Ext.group (2^r.folds) u.data) (DenseWhir.tensor s.alphas)
    let t := DenseWhir.power r q.index
    let v := {u with prev := some q.tree, todo := qs, data := []}
    if r.oodBits = 0 then
      return {v with agreements := s.agreements ++ [(t,folded)]}
    let weight ← s.weights[q.input]?
    return {v with terms := ⟨t,weight⟩ :: s.terms,
                   claim := add s.claim (mul folded weight)}

def advance (a : Input) (s : State) (o : Op) (xs : Words) : Option State := do
  match o with
  | .cubic _ j n => cubicStep s j n xs
  | .compress i =>
    guard (reduceOK a.spec i s.base s.req xs)
    return reset (reducedLayer s.seed s.fresh xs)
  | .regular m =>
    guard (mainOK a m s.base s.req xs)
    return {s with pending := xs}
  | .extra m =>
    let vals := s.pending ++ xs
    let seed := Blake.hashes.chain s.seed vals
    let cs := m.layout.map (Ext.get vals)
    guard (cachedOK a m s.fresh cs)
    return reset ⟨seed,s.fresh,cs,Ext.get ((List.ofFn seed).map reduceRaw) 0⟩
  | .batch =>
    let d ← proof s BATCH_BITS xs
    guard (Gkr.lookupOK a.evals)
    let gamma := Whir.powers (Whir.afterPow d) a.spec.cols
    return {s with seed := d, gamma, claim := dot (s.claims.take a.spec.cols) gamma}
  | .quadratic =>
    guard (equal s.claim (DenseWhir.endpoints xs))
    return {s with seed := Blake.hashes.chain s.seed xs, pending := xs}
  | .foldWork n => folding s n xs
  | .cap =>
    return {s with seed := Blake.hashes.chain s.seed xs, priorCap := s.newCap, newCap := xs}
  | .oodWork n =>
    let d ← proof s n xs
    return {s with seed := d, outside := Whir.afterPow d}
  | .value =>
    return {s with seed := Blake.hashes.chain s.seed xs, pending := xs}
  | .monomials =>
    return {s with seed := Blake.hashes.chain s.seed xs, priorCap := s.newCap,
                   coeffs := Ext.group 2 xs}
  | .queries r => drawQueries s r xs
  | .data r k => saveData s r k xs
  | .auth r k =>
    let t ← authenticate a s r k xs
    return if t.todo.isEmpty then {t with alphas := []} else t

def gather (b : Bool) (n : Nat) (k : Words → NC4.Sidecar.Plan Unit) : NC4.Sidecar.Plan Unit :=
  if b then readFields n k else readN n k

def resume (opt : Option State) (k : State → NC4.Sidecar.Plan Unit) : NC4.Sidecar.Plan Unit :=
  match opt with
  | none => .reject
  | some t => k t

def execute (a : Input) : List Op → State → NC4.Sidecar.Plan Unit
  | [], s => requireOK s.finish (.done ())
  | o::os, s =>
    gather o.fields (o.size a s) fun xs =>
    resume (advance a s o xs) fun t => execute a os t

def reader (f : Family) (e : Words) (b : Batch) :=
  execute (incoming f e b) (program f.spec) (start e b)

abbrev Logs := Nat → Option Standalone

def code (logs : Logs) : Code := ⟨continuation,logs⟩

def History (f : Family) (e : Words) (b : Batch) (ds : List Part) :=
  Reads (incoming f e b) (program f.spec) (start e b) ds

def Op.noPath : Op → Bool
  | .auth .. => false
  | _ => true

def unpack (ws : Words) : Batch × Words :=
  let afterSetup := ws.drop CAP_WORDS
  let afterMemory := afterSetup.drop CAP_WORDS
  let afterWitness := afterMemory.drop CAP_WORDS
  let afterNonce := afterWitness.drop 2
  (⟨⟨[],ws.take CAP_WORDS,afterSetup.take CAP_WORDS,afterMemory.take CAP_WORDS⟩,
     afterWitness.take 2,afterNonce.take EVAL_WORDS⟩,afterNonce.drop EVAL_WORDS)

"""


def reader_defs(c):
    derived = {
        "CUBIC_WORDS": 4 * EXT,
        "QUAD_WORDS": 3 * EXT,
        "PAIR_WORDS": 8 * 2 * EXT,
        "CAP_WORDS": DIGEST * scalar(c, "CAP_SIZE"),
        "CAP_BITS": scalar(c, "CAP_SIZE").bit_length() - 1,
        "MONO_WORDS": EXT * scalar(c, "FINAL_MONOMIALS_LEN"),
        "EVAL_WORDS": EXT * scalar(c, "GKR_EVALS"),
        "BATCH_BITS": scalar(c, "BATCHED_PROXIMITY_POW_BITS"),
        "ROUNDS": scalar(c, "GKR_ROUNDS"),
    }
    return commands(re.sub(r"\b[A-Z_]{3,}\b", lambda m: str(derived[m[0]]), READER_GRAMMAR))


def verify_family(tag, sources):
    mod, c, g, w = (clean(sources[n]) for n in ("mod", "constants", "gkr", "whir"))
    addresses = scalar(c, "GKR_ADDRS")
    cols = arr(c, "ORACLE_NUM_COLS")
    lookup_bits = scalar(c, "LOOKUP_CHALLENGES_POW_BITS")
    batch = scalar(c, "BATCHED_PROXIMITY_POW_BITS")
    require(len(cols) == 3 and min(cols) > 0, "expected three nonempty base banks")
    g, dispatch_impl = entry(mod, c, g, addresses)
    check_signatures(g, dispatch_impl, w)
    dim_helpers(g, sum(cols))
    tables, words = main_tables(g, tag, addresses, cols, lookup_bits)
    rows = whir_tables(c, w, cols)
    front, offset, total = word_counts(c, rows, words, cols)
    expected = {**tables, **reader_defs(c), **round_checks(rows, batch, front)}
    return expected, rows, batch, offset, total


def read_text(path):
    return path.read_text(encoding="utf-8")


def check(root, lean_path=None, require_schedules=False, read=read_text):
    """Compare the four generated directories with the selected Lean source.

    The optional reader allows the same checker to be used on materialized
    files or caller-supplied text. No fallback to a different Git revision.
    """
    root = Path(root)
    proofs = root / PROOFS
    lean = Path(lean_path) if lean_path is not None else proofs / LEAN_FILE
    source = clean(read(lean), lean=True)
    actual = commands(source)
    namespace = "Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReducedReader.Continuation"
    require(re.findall(r"(?m)^namespace[ \t]+(\S+)", source) == [namespace],
            "unexpected continuation namespace")
    required_imports = ("NativeWorkReducedRead", "NativeWorkAppDenseWhir", "NativeWorkWidths",
                        "NativeGateValues", "NativeWhirRound", "NativeUnifiedMain", "NC4Round")
    require(re.findall(r"(?m)^import[ \t]+(\S+)", source) == list(required_imports),
            "unexpected continuation imports")
    records = [name for name, d in actual.items()
               if re.match(r"def\s+\w+\s*:\s*(?:Main|Spec)\s*:=", d)]
    require(records == [tag + s for tag, _, _ in FAMILIES for s in ("3", "2", "1", "0", "Spec")],
            "unexpected Main/Spec declaration order or names")

    offsets, totals = {}, {}
    shared = None
    report = []
    for tag, kind, _ in FAMILIES:
        base = root / "verifier/src/generated" / kind / "native140"
        raw = {n: read(base / (n+".rs")) for n in ("mod", "constants", "gkr", "whir")}
        try:
            expected, rows, batch, offsets[tag], totals[tag] = verify_family(tag, raw)
            compare_defs(actual, expected)
            if shared is None:
                shared = (rows, batch)
            else:
                require(shared == (rows, batch), "WHIR schedule differs across families")
        except ValueError as exc:
            raise Mismatch(f"{kind}: {exc}") from exc
        report.append(f"{kind}: 4 layers, WHIR offset {offsets[tag]}, fixed words {totals[tag]}")
    compare_defs(actual, dispatch(offsets, totals))

    rows, batch = shared
    missing = []
    for filename, compare in COMPANIONS.items():
        path = proofs / filename
        try:
            companion = read(path)
        except FileNotFoundError:
            if require_schedules:
                raise
            missing.append(filename)
            continue
        try:
            compare(clean(companion, lean=True), rows, batch)
        except ValueError as exc:
            raise Mismatch(f"{filename}: {exc}") from exc
        report.append(f"compared {filename}")

    if "NativeWorkAppDenseWhir.lean" in missing:
        # round_sizes omits the three work operands and coset log. Check
        # those against explicit FF09 parameters in reduced source fixtures.
        # Widths/depths, folds, counts and draws were checked above. Each
        # domain is also checked as width + folds at its Rust use site.
        hidden = [(r[1], r[2], r[3], r[6]) for r in rows]
        require(hidden == [(7, 11, 21, 1), (19, 10, 18, 2), (19, 8, 17, 8),
                           (19, 7, 17, 10), (19, 5, 17, 12), (19, 0, 17, 13)],
                f"FF09 fold/OOD/query bits and coset log differ: {hidden}")
        report.append("used FF09 work/geometry parameters for missing DenseWhir projections")
    if missing:
        report.append("NOT compared (absent): " + ", ".join(missing))
    report.append("matched ordered continuation tables and six WHIR rounds: " + str(lean))
    return report


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("root", nargs="?", type=Path, help="materialized repository root")
    parser.add_argument("override", nargs="?", type=Path, help="optional continuation path")
    parser.add_argument("--repo-root", type=Path, help="alternative to positional ROOT")
    parser.add_argument("--lean", "--lean-file", type=Path, help="continuation path override")
    parser.add_argument("--require-schedules", action="store_true",
                        help="also require all three imported schedule modules under ROOT")
    args = parser.parse_args(argv)
    if args.repo_root and args.root and not args.lean and not args.override:
        # --repo-root ROOT LEAN uses the sole positional as the override.
        args.root, args.override = None, args.root
    if (args.root is None) == (args.repo_root is None):
        parser.error("give one repository root, as ROOT or --repo-root ROOT")
    if args.lean is not None and args.override is not None:
        parser.error("give only one continuation override")
    try:
        lines = check(args.root or args.repo_root, args.lean or args.override,
                      args.require_schedules)
    except (OSError, ValueError) as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        return 1
    print("\n".join(lines))
    return 0


if __name__ == "__main__":
    sys.exit(main())
