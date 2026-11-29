import PartThirteen007

/-! Kernel replay of a bounded group of independent branches. -/
open FrontierChecker
namespace RequireThirteen
set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s65 : valid (DivisorExclusions.keep [13]) 25 ⟨0, [28663,8191,4327,1951,127,73], 73, 28663⟩ = true := by
  exact join_segment [⟨0, [262111,28663,4327,1951,127,73], 78, 262111⟩, ⟨0, [524287,28663,8191,4327,1951,127,73], 92, 524287⟩]
    (all_cons_true s63 (all_cons_true s64 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s66 : valid (DivisorExclusions.keep [13]) 26 ⟨0, [8191,4327,3583,1951,127,73], 70, 8191⟩ = true := by
  exact join_segment [⟨0, [28663,8191,4327,1951,127,73], 73, 28663⟩]
    (all_cons_true s65 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s67 : valid (DivisorExclusions.keep [13]) 22 ⟨0, [524287,131071,28663,18541,15607,4327], 100, 524287⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s68 : valid (DivisorExclusions.keep [13]) 23 ⟨0, [131071,28663,18541,15607,4327], 81, 131071⟩ = true := by
  exact join_segment [⟨0, [524287,131071,28663,18541,15607,4327], 100, 524287⟩]
    (all_cons_true s67 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s69 : valid (DivisorExclusions.keep [13]) 24 ⟨0, [28663,18541,15607,4327], 64, 28663⟩ = true := by
  exact join_segment [⟨0, [131071,28663,18541,15607,4327], 81, 131071⟩]
    (all_cons_true s68 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s70 : valid (DivisorExclusions.keep [13]) 25 ⟨0, [18541,15607,4327,3583], 61, 18541⟩ = true := by
  exact join_segment [⟨0, [28663,18541,15607,4327], 64, 28663⟩]
    (all_cons_true s69 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s71 : valid (DivisorExclusions.keep [13]) 26 ⟨0, [15607,4327,3583,127,73], 60, 15607⟩ = true := by
  exact join_segment [⟨0, [18541,15607,4327,3583], 61, 18541⟩]
    (all_cons_true s70 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s72 : valid (DivisorExclusions.keep [13]) 27 ⟨0, [4327,3583,1951,127,73], 57, 4327⟩ = true := by
  exact join_segment [⟨0, [8191,4327,3583,1951,127,73], 70, 8191⟩, ⟨0, [15607,4327,3583,127,73], 60, 15607⟩]
    (all_cons_true s66 (all_cons_true s71 rfl)) (by decide +kernel)

end RequireThirteen
