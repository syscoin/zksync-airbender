#pragma once

#include "gkr/baby_bear/backward/window_dr/accumulator_bounds.cuh"

namespace airbender::gkr::backward {

// The packed-carry bounds for a quartic product table do not apply to Ext6.
struct dr_window_packed_carry_e4 {
  e4 sum = e4::ZERO();
  DEVICE_FORCEINLINE e4 reduce() const { return sum; }
};
DEVICE_FORCEINLINE void dr_window_accumulate_triplet(dr_window_packed_carry_e4 (&total)[3], const bwd_window_triplet<e4> value, const e4 coefficient) {
#pragma unroll
  for (unsigned i = 0; i < 3; ++i)
    total[i].sum = e4::fma(coefficient, value.values[i], total[i].sum);
}

} // namespace airbender::gkr::backward
