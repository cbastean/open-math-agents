import PartThirteen006

/-! Kernel replay of a bounded group of independent branches. -/
open FrontierChecker
namespace RequireThirteen
set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s57 : valid (DivisorExclusions.keep [13]) 28 ⟨0, [1951,1783,1087,127,73], 54, 1951⟩ = true := by
  exact join_segment [⟨0, [8191,1951,1783,1087,127,73], 67, 8191⟩]
    (all_cons_true s56 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s58 : valid (DivisorExclusions.keep [13]) 29 ⟨0, [1783,1087,127,73,61], 49, 1783⟩ = true := by
  exact join_segment [⟨0, [1951,1783,1087,127,73], 54, 1951⟩]
    (all_cons_true s57 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s59 : valid (DivisorExclusions.keep [13]) 30 ⟨0, [1087,223,127,73,61], 46, 1087⟩ = true := by
  exact join_segment [⟨0, [1783,1087,127,73,61], 49, 1783⟩]
    (all_cons_true s58 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s60 : valid (DivisorExclusions.keep [13]) 31 ⟨0, [223,127,73,61,17], 40, 223⟩ = true := by
  exact join_segment [⟨0, [487,223,127,73,17], 43, 487⟩, ⟨0, [1087,223,127,73,61], 46, 1087⟩]
    (all_cons_true s34 (all_cons_true s59 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s61 : valid (DivisorExclusions.keep [13]) 22 ⟨0, [2526967,524287,262111,28663,1951,127], 100, 2526967⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s62 : valid (DivisorExclusions.keep [13]) 23 ⟨0, [524287,262111,28663,4327,1951,127,73], 97, 524287⟩ = true := by
  exact join_segment [⟨0, [2526967,524287,262111,28663,1951,127], 100, 2526967⟩]
    (all_cons_true s61 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s63 : valid (DivisorExclusions.keep [13]) 24 ⟨0, [262111,28663,4327,1951,127,73], 78, 262111⟩ = true := by
  exact join_segment [⟨0, [524287,262111,28663,4327,1951,127,73], 97, 524287⟩]
    (all_cons_true s62 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s64 : valid (DivisorExclusions.keep [13]) 24 ⟨0, [524287,28663,8191,4327,1951,127,73], 92, 524287⟩ = true := by decide +kernel

end RequireThirteen
