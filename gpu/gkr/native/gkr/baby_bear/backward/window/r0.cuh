#pragma once
#include "gkr/baby_bear/backward/window/window_geometry.cuh"
#include "gkr/backward/window/r0.cuh"

namespace airbender::gkr::backward {

// Block barriers keep selector warps on nearby records to reuse shared inputs.
constexpr u32 BWD_WINDOW_R0_REUSE_SCORE = 120;
constexpr u32 BWD_WINDOW_R0_REUSE_SINGLETONS = 16;

constexpr u16 BWD_WINDOW_R0_REQUIRED_SHAPE_BITS = BWD_WINDOW_SHAPE_BF_PROCEDURAL | BWD_WINDOW_SHAPE_E4_SINGLETON_CLASS_3 |
                                                  BWD_WINDOW_SHAPE_E4_SINGLETON_CLASS_5 | BWD_WINDOW_SHAPE_E4_FIXED_PAIR | BWD_WINDOW_SHAPE_E4_NEGATIVE_FACTOR |
                                                  BWD_WINDOW_SHAPE_E4_PAIR_CLASS_3 | BWD_WINDOW_SHAPE_E4_PAIR_CLASS_5;

struct alignas(4) bwd_window_instruction {
  u16 opcode;
  u16 factor;
  u16 source_a;
  u16 source_b;
};
static_assert(sizeof(bwd_window_instruction) == BWD_WINDOW_INSTRUCTION_WORDS * sizeof(u16), "window instruction width drift");
static_assert(alignof(bwd_window_instruction) == 4, "window instruction alignment drift");
static_assert(__builtin_offsetof(bwd_window_desc, program) % alignof(bwd_window_instruction) == 0, "the program stream must admit instruction-wide reads");

DEVICE_FORCEINLINE bwd_window_instruction bwd_window_read(const u16 *program, const u32 pc) {
  return reinterpret_cast<const bwd_window_instruction *>(program)[pc];
}

struct bwd_window_small_bf {
  static DEVICE_FORCEINLINE bf from_u32(const u32 value) { return bf::from_u32_unchecked(value); }
};

DEVICE_FORCEINLINE bwd_window_triplet<bf> bwd_window_bf_linear(const bwd_window_pair<bf> source) { return {{source.values[0], source.values[1], bf::ZERO()}}; }

DEVICE_FORCEINLINE bwd_window_pair<bf> bwd_window_bf_linear_pair(const bwd_window_desc &desc, const u16 opcode, const u16 source_a, const u32 row,
                                                                 const bwd_window_selector_pair selector) {
  if (opcode == BWD_WINDOW_OPCODE_LINEAR_BF_PROCEDURAL)
    return bwd_window_procedural_pair<bf, bwd_window_small_bf>(static_cast<u8>(source_a), row, selector);
  return bwd_window_pair_values(bwd_window_direct_bf(desc, source_a), row, selector);
}

DEVICE_FORCEINLINE bwd_window_triplet<bf> bwd_window_bf_term(const bwd_window_desc &desc, const u16 opcode, const u16 source_a, const u16 source_b,
                                                             const u32 row, const bwd_window_selector_pair selector) {
  const bool linear = opcode == BWD_WINDOW_OPCODE_LINEAR_BF || opcode == BWD_WINDOW_OPCODE_LINEAR_BF_PROCEDURAL;
  if (linear && selector.has_infinity())
    return {{bf::ZERO(), bf::ZERO(), bf::ZERO()}};
  if (opcode == BWD_WINDOW_OPCODE_LINEAR_BF)
    return bwd_window_bf_linear(bwd_window_pair_values(bwd_window_direct_bf(desc, source_a), row, selector));
  if (opcode == BWD_WINDOW_OPCODE_LINEAR_BF_PROCEDURAL)
    return bwd_window_bf_linear(bwd_window_procedural_pair<bf, bwd_window_small_bf>(static_cast<u8>(source_a), row, selector));
  if (opcode == BWD_WINDOW_OPCODE_PRODUCT_BF_BF_PROCEDURAL_B)
    return bwd_window_endpoint_product<bf, bf>(bwd_window_pair_values(bwd_window_direct_bf(desc, source_a), row, selector),
                                               bwd_window_procedural_pair<bf, bwd_window_small_bf>(static_cast<u8>(source_b), row, selector));
  if (opcode == BWD_WINDOW_OPCODE_PRODUCT_BF_BF_PROCEDURAL_AB)
    return bwd_window_endpoint_product<bf, bf>(bwd_window_procedural_pair<bf, bwd_window_small_bf>(static_cast<u8>(source_a), row, selector),
                                               bwd_window_procedural_pair<bf, bwd_window_small_bf>(static_cast<u8>(source_b), row, selector));
  return bwd_window_endpoint_product<bf, bf>(bwd_window_pair_values(bwd_window_direct_bf(desc, source_a), row, selector),
                                             bwd_window_pair_values(bwd_window_direct_bf(desc, source_b), row, selector));
}

struct bwd_window_outer_packed {
  e4 sums[3] = {e4::ZERO(), e4::ZERO(), e4::ZERO()};
};
DEVICE_FORCEINLINE void bwd_window_outer_add(bwd_window_outer_packed &outer, const e4 core, const bwd_window_triplet<bf> value) {
#pragma unroll
  for (unsigned i = 0; i < 3; ++i)
    outer.sums[i] = e4::fma(core, value.values[i], outer.sums[i]);
}
DEVICE_FORCEINLINE void bwd_window_outer_add_linear(bwd_window_outer_packed &outer, const e4 core, const bwd_window_pair<bf> value) {
#pragma unroll
  for (unsigned i = 0; i < 2; ++i)
    outer.sums[i] = e4::fma(core, value.values[i], outer.sums[i]);
}
DEVICE_FORCEINLINE void bwd_window_reduce_outer(const bwd_window_outer_packed &outer, e4 (&values)[3]) {
#pragma unroll
  for (unsigned i = 0; i < 3; ++i)
    values[i] = outer.sums[i];
}

template <bool MayHaveBanked, bool MayNegate>
DEVICE_FORCEINLINE bwd_window_pair<bf> bwd_window_scaled_endpoints(const bwd_window_desc &desc, const u16 factor, const bwd_window_pair<bf> a) {
  const u16 id = factor & BWD_WINDOW_ID_MASK;
  if (id == BWD_PROGRAM_IMMEDIATE_ONE)
    return a;
  if constexpr (MayNegate) {
    if (id == BWD_PROGRAM_IMMEDIATE_NEG_ONE)
      return {{bf::neg(a.values[0]), bf::neg(a.values[1])}};
  }
  if constexpr (MayHaveBanked) {
    const bf f = bf::from_reduced_raw_repr(desc.immediates[id - BWD_PROGRAM_IMMEDIATE_RESERVED]);
    return {{bf::mul(f, a.values[0]), bf::mul(f, a.values[1])}};
  }
  return a;
}

template <bool MayHaveBanked, bool MayNegate>
DEVICE_FORCEINLINE void bwd_window_accumulate_product_wide_sources(const bwd_window_desc &desc, const bwd_window_instruction instruction,
                                                                   const bwd_window_pair<bf> a, const bwd_window_pair<bf> b, u64 (&sums)[3]) {
  const auto scaled = bwd_window_scaled_endpoints<MayHaveBanked, MayNegate>(desc, instruction.factor, a);
  const bf s0 = scaled.values[0];
  const bf s1 = scaled.values[1];
  const bf delta_a = bf::sub(s1, s0);
  const bf delta_b = bf::sub(b.values[1], b.values[0]);
  sums[2] = mad_wide(delta_a.limb, delta_b.limb, sums[2]);
  sums[0] = mad_wide(s0.limb, b.values[0].limb, sums[0]);
  sums[1] = mad_wide(s1.limb, b.values[1].limb, sums[1]);
}

template <bool MayHaveBanked, bool MayNegate>
DEVICE_FORCEINLINE void bwd_window_accumulate_product_wide(const bwd_window_desc &desc, const bwd_window_instruction instruction, const u32 row,
                                                           const bwd_window_selector_pair selector, u64 (&sums)[3]) {
  if (instruction.opcode == BWD_WINDOW_OPCODE_PRODUCT_BF_BF_PROCEDURAL_B) {
    return bwd_window_accumulate_product_wide_sources<MayHaveBanked, MayNegate>(
        desc, instruction, bwd_window_pair_values(bwd_window_direct_bf(desc, instruction.source_a), row, selector),
        bwd_window_procedural_pair<bf, bwd_window_small_bf>(static_cast<u8>(instruction.source_b), row, selector), sums);
  }
  if (instruction.opcode == BWD_WINDOW_OPCODE_PRODUCT_BF_BF_PROCEDURAL_AB) {
    return bwd_window_accumulate_product_wide_sources<MayHaveBanked, MayNegate>(
        desc, instruction, bwd_window_procedural_pair<bf, bwd_window_small_bf>(static_cast<u8>(instruction.source_a), row, selector),
        bwd_window_procedural_pair<bf, bwd_window_small_bf>(static_cast<u8>(instruction.source_b), row, selector), sums);
  }
  return bwd_window_accumulate_product_wide_sources<MayHaveBanked, MayNegate>(
      desc, instruction, bwd_window_pair_values(bwd_window_direct_bf(desc, instruction.source_a), row, selector),
      bwd_window_pair_values(bwd_window_direct_bf(desc, instruction.source_b), row, selector), sums);
}

// Restore Montgomery form before starting the next accumulation segment.
DEVICE_FORCEINLINE void bwd_window_reduce_and_rebase_wide(u64 &sum) { sum = mul_wide(bf::red_wide(sum).limb, bf::MONT_R); }

template <bool MayHaveBanked, bool MayNegate>
DEVICE_FORCEINLINE void bwd_window_accumulate_linear_tail(const bwd_window_desc &desc, const bwd_window_instruction instruction, const u32 row,
                                                          const bwd_window_selector_pair selector, bwd_window_triplet<bf> &sum) {
  const bwd_window_pair<bf> pair = bwd_window_bf_linear_pair(desc, instruction.opcode, instruction.source_a, row, selector);
  const bwd_window_pair<bf> scaled = bwd_window_scaled_endpoints<MayHaveBanked, MayNegate>(desc, instruction.factor, pair);
  sum.values[0] = bf::add(sum.values[0], scaled.values[0]);
  sum.values[1] = bf::add(sum.values[1], scaled.values[1]);
}

// A group header names a shared E4 coefficient followed by product_prefix
// products and arity - product_prefix linear terms. The lowering rejects
// groups with exactly one product.
template <bool MayHaveBanked, bool MayReduce, bool LinearTails, bool MayNegate, bool PcEnd, bool NonEmptyProducts>
DEVICE_FORCEINLINE u32 bwd_window_execute_bf_atom(const bwd_window_desc &desc, const u16 *program, const bwd_window_instruction head, u32 pc, const u32 row,
                                                  const bwd_window_selector_pair selector, bwd_window_outer_packed &outer) {
  if (head.opcode != BWD_WINDOW_OPCODE_GROUP_BF) {
    const bool linear = head.opcode == BWD_WINDOW_OPCODE_LINEAR_BF || head.opcode == BWD_WINDOW_OPCODE_LINEAR_BF_PROCEDURAL;
    // Linear terms vanish on infinity selectors, including their coefficient loads.
    if (linear && selector.has_infinity())
      return pc;
    if constexpr (NonEmptyProducts) {
      if (linear) {
        bwd_window_outer_add_linear(outer, bwd_window_signed_coefficient<MayNegate>(head.factor),
                                    bwd_window_bf_linear_pair(desc, head.opcode, head.source_a, row, selector));
        return pc;
      }
    }
    bwd_window_outer_add(outer, bwd_window_signed_coefficient<MayNegate>(head.factor),
                         bwd_window_bf_term(desc, head.opcode, head.source_a, head.source_b, row, selector));
    return pc;
  }

  const u16 arity = head.source_a;
  const u16 product_prefix = head.source_b & BWD_WINDOW_ID_MASK;
  if constexpr (LinearTails) {
    // Linear-only groups vanish on infinity selectors.
    if (product_prefix == 0 && selector.has_infinity())
      return pc + arity;
  }
  const e4 core = bwd_window_coefficient(head.factor);
  bwd_window_triplet<bf> sum{{bf::ZERO(), bf::ZERO(), bf::ZERO()}};

  [[maybe_unused]] u16 member = 0;
  [[maybe_unused]] const u32 product_end = pc + product_prefix;
  [[maybe_unused]] const u32 atom_end = pc + arity;
  // Without linear tails or single-product prefixes, every nonempty group has
  // at least two products; the first read needs no runtime bound check.
  static_assert(!NonEmptyProducts || (PcEnd && !LinearTails), "NonEmptyProducts needs pc bounds and a tail-free shape");
  if (NonEmptyProducts || product_prefix >= 2) {
    u64 wide_sums[3]{0, 0, 0};
    if constexpr (NonEmptyProducts) {
#pragma unroll 1
      do {
        const bwd_window_instruction instruction = bwd_window_read(program, pc++);
        bwd_window_accumulate_product_wide<MayHaveBanked, MayNegate>(desc, instruction, row, selector, wide_sums);
        if constexpr (MayReduce) {
          if ((instruction.factor & BWD_WINDOW_FLAG) != 0) {
            bwd_window_reduce_and_rebase_wide(wide_sums[2]);
            bwd_window_reduce_and_rebase_wide(wide_sums[0]);
            bwd_window_reduce_and_rebase_wide(wide_sums[1]);
          }
        }
      } while (pc < product_end);
    } else {
#pragma unroll 1
      for (; PcEnd ? pc < product_end : member < product_prefix; ++member) {
        const bwd_window_instruction instruction = bwd_window_read(program, pc++);
        bwd_window_accumulate_product_wide<MayHaveBanked, MayNegate>(desc, instruction, row, selector, wide_sums);
        if constexpr (MayReduce) {
          if ((instruction.factor & BWD_WINDOW_FLAG) != 0) {
            bwd_window_reduce_and_rebase_wide(wide_sums[2]);
            bwd_window_reduce_and_rebase_wide(wide_sums[0]);
            bwd_window_reduce_and_rebase_wide(wide_sums[1]);
          }
        }
      }
    }
    sum.values[2] = bf::red_wide(wide_sums[2]);
    sum.values[0] = bf::red_wide(wide_sums[0]);
    sum.values[1] = bf::red_wide(wide_sums[1]);
  }

  if constexpr (LinearTails) {
    // Linear tail members vanish on infinity selectors.
    if (selector.has_infinity()) {
      if constexpr (PcEnd)
        pc = atom_end;
      else
        pc += arity - member;
    } else {
#pragma unroll 1
      for (; PcEnd ? pc < atom_end : member < arity; ++member) {
        const bwd_window_instruction instruction = bwd_window_read(program, pc++);
        bwd_window_accumulate_linear_tail<MayHaveBanked, MayNegate>(desc, instruction, row, selector, sum);
      }
    }
  }
  bwd_window_outer_add(outer, core, sum);
  return pc;
}

// The first basis element is one. Multiplying by the complete source
// keeps all six limbs without changing the instruction or bank encoding.
DEVICE_FORCEINLINE void bwd_window_accumulate_linear_wide(const bwd_window_desc &desc, const bwd_window_instruction instruction, const u32 row,
                                                          const bwd_window_selector_pair selector, bwd_window_outer_packed &outer) {
  if (selector.has_infinity())
    return;
  const auto source = bwd_window_pair_values(bwd_window_direct_e4(desc, instruction.source_a), row, selector);
  const e4 coefficient = bwd_window_coefficient(instruction.factor);
#pragma unroll
  for (unsigned i = 0; i < 2; ++i)
    outer.sums[i] = e4::fma(coefficient, source.values[i], outer.sums[i]);
}

template <typename T> DEVICE_FORCEINLINE bwd_window_pair<T> bwd_window_negate_pair(const bwd_window_pair<T> pair) {
  return {{T::neg(pair.values[0]), T::neg(pair.values[1])}};
}

DEVICE_FORCEINLINE bwd_window_triplet<e4> bwd_window_mixed_product(const bwd_window_desc &desc, const bwd_window_instruction instruction, const u32 row,
                                                                   const bwd_window_selector_pair selector) {
  auto bf_pair = bwd_window_pair_values(bwd_window_direct_bf(desc, instruction.source_a), row, selector);
  if ((instruction.factor & BWD_WINDOW_ID_MASK) == BWD_PROGRAM_IMMEDIATE_NEG_ONE)
    bf_pair = bwd_window_negate_pair(bf_pair);
  const auto e4_pair = bwd_window_pair_values(bwd_window_direct_e4(desc, instruction.source_b), row, selector);
  return bwd_window_endpoint_product<e4, bf>(e4_pair, bf_pair);
}

DEVICE_FORCEINLINE bwd_window_triplet<e4> bwd_window_full_product(const bwd_window_desc &desc, const bwd_window_instruction instruction, const u32 row,
                                                                  const bwd_window_selector_pair selector) {
  auto a = bwd_window_pair_values(bwd_window_direct_e4(desc, instruction.source_a), row, selector);
  const auto b = bwd_window_pair_values(bwd_window_direct_e4(desc, instruction.source_b), row, selector);
  if ((instruction.factor & BWD_WINDOW_ID_MASK) == BWD_PROGRAM_IMMEDIATE_NEG_ONE)
    a = bwd_window_negate_pair(a);
  return bwd_window_endpoint_product<e4, e4>(a, b);
}

// Scaling the E4 endpoints takes two quartic multiplies instead of scaling
// three product cells. Keeping the BF operand unscaled preserves mixed products.
DEVICE_FORCEINLINE void bwd_window_execute_singleton(const bwd_window_desc &desc, const bwd_window_instruction instruction, const u32 row,
                                                     const bwd_window_selector_pair selector, e4 (&values)[3]) {
  const e4 core = bwd_window_signed_coefficient<true>(instruction.factor);
  const bool mixed = instruction.opcode == BWD_WINDOW_OPCODE_PRODUCT_BF_E4;
  auto a = bwd_window_pair_values(bwd_window_direct_e4(desc, mixed ? instruction.source_b : instruction.source_a), row, selector);
#pragma unroll
  for (u32 i = 0; i < 2; ++i)
    a.values[i] = e4::mul(core, a.values[i]);
  const auto term = mixed ? bwd_window_endpoint_product<e4, bf>(a, bwd_window_pair_values(bwd_window_direct_bf(desc, instruction.source_a), row, selector))
                          : bwd_window_endpoint_product<e4, e4>(a, bwd_window_pair_values(bwd_window_direct_e4(desc, instruction.source_b), row, selector));
#pragma unroll
  for (u32 cell = 0; cell < 3; ++cell)
    values[cell] = e4::add(term.values[cell], values[cell]);
}

template <bool Mixed>
DEVICE_FORCEINLINE void bwd_window_execute_pair_members(const bwd_window_desc &desc, const bwd_window_instruction head, const bwd_window_instruction first,
                                                        const bwd_window_instruction second, const u32 row, const bwd_window_selector_pair selector,
                                                        e4 (&values)[3]) {
  bwd_window_triplet<e4> first_term;
  bwd_window_triplet<e4> second_term;
  if constexpr (Mixed) {
    first_term = bwd_window_mixed_product(desc, first, row, selector);
    second_term = bwd_window_mixed_product(desc, second, row, selector);
  } else {
    first_term = bwd_window_full_product(desc, first, row, selector);
    second_term = bwd_window_full_product(desc, second, row, selector);
  }
  const e4 core = bwd_window_coefficient(head.factor);
#pragma unroll
  for (u32 cell = 0; cell < 3; ++cell)
    values[cell] = e4::fma(core, e4::add(first_term.values[cell], second_term.values[cell]), values[cell]);
}

DEVICE_FORCEINLINE void bwd_window_execute_loaded_pair(const bwd_window_desc &desc, const bwd_window_instruction head, const bwd_window_instruction first,
                                                       const bwd_window_instruction second, const u32 row, const bwd_window_selector_pair selector,
                                                       e4 (&values)[3]) {
  if (first.opcode == BWD_WINDOW_OPCODE_PRODUCT_BF_E4)
    bwd_window_execute_pair_members<true>(desc, head, first, second, row, selector, values);
  else
    bwd_window_execute_pair_members<false>(desc, head, first, second, row, selector, values);
}

// Descriptor endpoints are block-uniform. Inactive rows must execute every
// barrier; only publication is masked.
template <u16 Shape>
DEVICE_FORCEINLINE void bwd_window_evaluate_selector(const bwd_window_desc &desc, const u32 row, const bwd_window_selector_pair selector, const u32 start,
                                                     const u32 (&ends)[4], e4 (&values)[3]) {
  static_assert((Shape & ~BWD_WINDOW_SHAPE_DEFINED_BITS) == 0, "undefined shape bits");
  static_assert((Shape & BWD_WINDOW_R0_REQUIRED_SHAPE_BITS) == BWD_WINDOW_R0_REQUIRED_SHAPE_BITS,
                "every compiled shape carries the unconditional sections; a narrower shape needs its guards restored");
  constexpr bool unit_groups = Shape == 0x771;
  constexpr bool linear_tails = (Shape & BWD_WINDOW_SHAPE_BF_LINEAR_TAIL) != 0;
  constexpr bool pc_end = unit_groups || linear_tails;
  const u16 *program = desc.program;
  bwd_window_outer_packed outer{};
  u32 pc = start;
  constexpr bool bf_may_have_banked = (Shape & BWD_WINDOW_SHAPE_BF_BANKED_IMMEDIATE) != 0;
  constexpr bool bf_may_reduce = (Shape & BWD_WINDOW_SHAPE_BF_INNER_REDUCTION) != 0;
  constexpr bool bf_may_negate = (Shape & BWD_WINDOW_SHAPE_BF_NEGATIVE_FACTOR) != 0;
  while (pc < ends[BWD_WINDOW_SECTION_BF]) {
    const bwd_window_instruction head = bwd_window_read(program, pc++);
    pc = bwd_window_execute_bf_atom<bf_may_have_banked, bf_may_reduce, linear_tails, bf_may_negate, pc_end, unit_groups>(desc, program, head, pc, row, selector,
                                                                                                                         outer);
  }
  while (pc < ends[BWD_WINDOW_SECTION_LINEAR_E4]) {
    const bwd_window_instruction instruction = bwd_window_read(program, pc++);
    bwd_window_accumulate_linear_wide(desc, instruction, row, selector, outer);
  }
  bwd_window_reduce_outer(outer, values);
  const u32 singleton_atoms = ends[BWD_WINDOW_SECTION_SINGLETON_E4] - ends[BWD_WINDOW_SECTION_LINEAR_E4];
  const u32 pair_atoms = (ends[BWD_WINDOW_SECTION_PAIR_E4] - ends[BWD_WINDOW_SECTION_SINGLETON_E4]) / 3;
  const bool synchronize =
      2 * singleton_atoms + 4 * pair_atoms >= BWD_WINDOW_R0_REUSE_SCORE || (pair_atoms == 0 && singleton_atoms >= BWD_WINDOW_R0_REUSE_SINGLETONS);
  if (synchronize)
    __syncthreads();
  while (pc < ends[BWD_WINDOW_SECTION_SINGLETON_E4]) {
    const bwd_window_instruction instruction = bwd_window_read(program, pc++);
    bwd_window_execute_singleton(desc, instruction, row, selector, values);
    if (synchronize && ((pc - start) & 15) == 0)
      __syncthreads();
  }
  if (synchronize)
    __syncthreads();
  while (pc < ends[BWD_WINDOW_SECTION_PAIR_E4]) {
    const bwd_window_instruction head = bwd_window_read(program, pc++);
    const bwd_window_instruction first = bwd_window_read(program, pc++);
    const bwd_window_instruction second = bwd_window_read(program, pc++);
    bwd_window_execute_loaded_pair(desc, head, first, second, row, selector, values);
    // Each pair advances pc by three, so this fires every 16 pair atoms.
    if (synchronize && ((pc - start) & 15) == 0)
      __syncthreads();
  }
}

template <u16 Shape>
DEVICE_FORCEINLINE void bwd_window_execute(const bwd_window_desc &desc, const u32 scalar_seed, const u32 start, const u32 (&ends)[4], const u32 part = 0) {
  const u32 lane = bwd_window_lane();
  const u32 row_tile = bwd_window_row_tile();
  const bwd_window_selector_pair selector = bwd_window_selector(bwd_window_selector_id());
  const u32 global_row = row_tile * BWD_WINDOW_ROWS_PER_TILE + lane;
  const bool active = global_row < (1u << desc.log_rows);
  const u32 row = active ? global_row : 0;
  e4 values[3]{e4::ZERO(), e4::ZERO(), e4::ZERO()};
  bwd_window_evaluate_selector<Shape>(desc, row, selector, start, ends, values);
  // A scalar term contributes only to finite Boolean cells; 0xffff means absent.
  if (part == 0 && !selector.has_infinity() && scalar_seed != 0xffffu) {
    const e4 scalar = bwd_window_coefficient(static_cast<u16>(scalar_seed));
    values[0] = e4::add(values[0], scalar);
    values[1] = e4::add(values[1], scalar);
  }
  // All nine selector warps use the same row's equality weight.
  __shared__ e4 equality_by_lane[BWD_WINDOW_ROWS_PER_TILE];
  if (bwd_window_selector_id() == 0)
    equality_by_lane[lane] = gkr_compute_eq_inline<e4>(desc.eq_low, desc.eq_sizes, row);
  __syncthreads();
  e4 *partials = desc.partials + static_cast<size_t>(part) * gridDim.x * BWD_WINDOW_TENSOR_CELLS;
  bwd_window_publish(partials, row_tile, lane, active, selector, equality_by_lane[lane], values);
}

} // namespace airbender::gkr::backward
