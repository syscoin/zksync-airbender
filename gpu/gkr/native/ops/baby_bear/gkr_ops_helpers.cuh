#pragma once
#include "ops/round_update_shared.cuh"

// Backward sumcheck round-update helpers.

#include "hash.cuh"

namespace airbender::gkr::ops {

using namespace ::airbender::hash;

// Port of prover::gkr::sumcheck::output_univariate_monomial_form_max_quadratic.
DEVICE_FORCEINLINE void compute_univariate_coeffs_max_quadratic(const e4 prev_challenge, const e4 prev_claim, const e4 e, const e4 c,
                                                                const e4 inv_prev_challenge, e4 out[4]) {
  shared::compute_univariate_coeffs_max_quadratic(prev_challenge, prev_claim, e, c, inv_prev_challenge, out);
}

// Horner evaluation of a degree-3 polynomial with 4 coefficients.
DEVICE_FORCEINLINE e4 eval_degree3_poly(const e4 coeffs[4], const e4 point) { return shared::eval_degree3_poly(coeffs, point); }

// eq(x, y) = x*y + (1-x)*(1-y).
DEVICE_FORCEINLINE e4 eq_poly(const e4 x, const e4 y) { return shared::eq_poly(x, y); }

// The new seed commits all four coefficients, including a possible partial block.
DEVICE_FORCEINLINE e4 commit_quadratic_and_draw_challenge(u32 *seed_io, const e4 coeffs[4]) {
  u32 t = 0;
  // Fixed block boundaries let NVCC scalarize both the coefficient and
  // message arrays, including the partial final block with six-word fields.
  constexpr unsigned words = 4 * BB_EXT_WORDS;
#pragma unroll
  for (unsigned base = 0; base < words; base += BLOCK_SIZE) {
    u32 block[BLOCK_SIZE] = {};
#pragma unroll
    for (unsigned i = 0; i < BLOCK_SIZE; ++i) {
      const unsigned k = base + i;
      if (k < words)
        block[i] = bf::into_raw_u32(coeffs[k / BB_EXT_WORDS].base_coefficient_from_flat_idx(k % BB_EXT_WORDS));
    }
    if (base + BLOCK_SIZE < words)
      compress<false>(seed_io, t, block, BLOCK_SIZE);
    else
      compress<true>(seed_io, t, block, words - base);
  }
  return challenge_from_words(seed_io);
}
struct quadratic_round_commit {
  DEVICE_FORCEINLINE e4 operator()(u32 *seed, const e4 *coeffs) const { return commit_quadratic_and_draw_challenge(seed, coeffs); }
};

// Called by one thread with device-resident state. The inverses may be
// computed cooperatively by the caller; the returned value is the new challenge.
DEVICE_FORCEINLINE e4 run_round_update_with_inverses(const e4 e_partial, const e4 c_partial, const e4 prev_coord, const e4 inv_eq, const e4 inv_prev_coord,
                                                     u32 *seed_io, e4 *claim_io, e4 *eq_prefactor_io, e4 *coeffs_out) {
  return ::airbender::gkr::ops::shared::run_round_update_with_inverses(e_partial, c_partial, prev_coord, inv_eq, inv_prev_coord, seed_io, claim_io,
                                                                       eq_prefactor_io, coeffs_out, quadratic_round_commit{});
}

DEVICE_FORCEINLINE void run_round_update_single_thread(const e4 e_partial, const e4 c_partial, const e4 prev_coord, u32 *seed_io, e4 *claim_io,
                                                       e4 *eq_prefactor_io, e4 *coeffs_out, e4 *challenge_out) {
  ::airbender::gkr::ops::shared::run_round_update_single_thread(e_partial, c_partial, prev_coord, seed_io, claim_io, eq_prefactor_io, coeffs_out, challenge_out,
                                                                quadratic_round_commit{});
}

// The commit half of a WHIR fold round: one thread consumes the three
// reductions and the running seed, writes the round's coefficients and the
// advanced seed, and leaves the post-commit seed in `state`. It draws no
// challenge, so `gpu_whir`'s PoW-gated folding step can draw it afterward.
DEVICE_FORCEINLINE void whir_fold_round_commit_inline(const e4 *reduction_output, u32 *seed_io, e4 *coeffs_out, u32 state[STATE_SIZE]) {
  // Derive constants: quart = 1/4, two_inv = 1/2 (Montgomery form).
  const bf two = bf::from_u32_unchecked(2);
  const bf four = bf::from_u32_unchecked(4);
  const bf two_inv_bf = bf::inv(two);
  const bf quart_bf = bf::inv(four);
  const e4 random_point = e4::from_scalar(two_inv_bf);
  const e4 ONE = e4::ONE();
  const e4 ZERO = e4::ZERO();

  // Load evals and scale the half-point evaluation by 1/4 (the host does
  // `values[2].mul_assign_by_base(&quart)`).
  const e4 eval_at_0 = reduction_output[0];
  const e4 eval_at_1 = reduction_output[1];
  const e4 eval_at_random = e4::mul(reduction_output[2], quart_bf);

  // Lagrange interpolant at x in {0, 1, random_point = 1/2}.
  //   coeffs_for_0      = [rp, -(1+rp), 1]
  //   coeffs_for_1      = [ 0,     -rp, 1]
  //   coeffs_for_random = [ 0,      -1, 1]
  e4 coeffs_for_0[3];
  coeffs_for_0[0] = random_point;
  coeffs_for_0[1] = e4::neg(e4::add(ONE, random_point));
  coeffs_for_0[2] = ONE;

  e4 coeffs_for_1[3];
  coeffs_for_1[0] = ZERO;
  coeffs_for_1[1] = e4::neg(random_point);
  coeffs_for_1[2] = ONE;

  e4 coeffs_for_random[3];
  coeffs_for_random[0] = ZERO;
  coeffs_for_random[1] = e4::neg(ONE);
  coeffs_for_random[2] = ONE;

  // Denominators:
  //   dens[0] = (0 - 1) * (0 - rp) = rp
  //   dens[1] = (1 - rp)
  //   dens[2] = rp * (rp - 1)
  e4 dens[3];
  dens[0] = random_point;
  dens[1] = e4::sub(ONE, random_point);
  dens[2] = e4::mul(random_point, e4::sub(random_point, ONE));

  // Three inversions (launched <<<1,1>>> — no parallelism to gain from a
  // batched Montgomery trick here, and explicit inv keeps the bookkeeping
  // obvious).
  dens[0] = e4::inv(dens[0]);
  dens[1] = e4::inv(dens[1]);
  dens[2] = e4::inv(dens[2]);

  // Accumulate interpolant coefficients.
  const e4 evals[3] = {eval_at_0, eval_at_1, eval_at_random};
  const e4 *coeff_tables[3] = {coeffs_for_0, coeffs_for_1, coeffs_for_random};
  e4 result[3] = {ZERO, ZERO, ZERO};
#pragma unroll
  for (unsigned j = 0; j < 3; j++) {
    const e4 eval_den = e4::mul(evals[j], dens[j]);
#pragma unroll
    for (unsigned i = 0; i < 3; i++) {
      result[i] = e4::add(result[i], e4::mul(eval_den, coeff_tables[j][i]));
    }
  }

#pragma unroll
  for (unsigned i = 0; i < 3; i++)
    coeffs_out[i] = result[i];

  u32 t = 0;
  absorb_e4_stream(seed_io, t, 3, [&](unsigned i) { return result[i]; });
#pragma unroll
  for (unsigned i = 0; i < STATE_SIZE; ++i)
    state[i] = seed_io[i];
}

// Body of `ab_whir_fold_round_update_kernel`: the commit above plus the plain
// fold challenge drawn from the first BB_EXT_WORDS words of the new seed. Also called from
// `gpu_whir`'s fused symbolic step kernel.
DEVICE_FORCEINLINE void whir_fold_round_update_inline(const e4 *reduction_output, u32 *seed_io, e4 *coeffs_out, e4 *challenge_out) {
  u32 state[STATE_SIZE];
  whir_fold_round_commit_inline(reduction_output, seed_io, coeffs_out, state);
  *challenge_out = challenge_from_words(state);
}

} // namespace airbender::gkr::ops
