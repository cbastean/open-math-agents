import PartThirteen004

/-! Kernel replay of a bounded group of independent branches. -/
open FrontierChecker
namespace RequireThirteen
set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s41 : valid (DivisorExclusions.keep [13]) 21 ⟨0, [1048447,524287,249727,228223,131071,9343,1087,127], 131, 1048447⟩ = true := by
  exact join_segment [⟨0, [2096893,524287,249727,228223,131071,9343,1087,127], 132, 2096893⟩]
    (all_cons_true s40 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s42 : valid (DivisorExclusions.keep [13]) 22 ⟨0, [524287,249727,228223,131071,9343,8191,1087,127], 124, 524287⟩ = true := by
  exact join_segment [⟨0, [1048447,524287,249727,228223,131071,9343,1087,127], 131, 1048447⟩]
    (all_cons_true s41 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s43 : valid (DivisorExclusions.keep [13]) 23 ⟨0, [249727,228223,131071,9343,8191,1087,127], 105, 249727⟩ = true := by
  exact join_segment [⟨0, [524287,249727,228223,131071,9343,8191,1087,127], 124, 524287⟩]
    (all_cons_true s42 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s44 : valid (DivisorExclusions.keep [13]) 24 ⟨0, [228223,131071,9343,8191,1951,1087,127], 98, 228223⟩ = true := by
  exact join_segment [⟨0, [262111,228223,131071,9343,1951,1087,127], 103, 262111⟩, ⟨0, [249727,228223,131071,9343,8191,1087,127], 105, 249727⟩]
    (all_cons_true s38 (all_cons_true s43 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s45 : valid (DivisorExclusions.keep [13]) 24 ⟨0, [249727,131071,9343,8191,1783,1087,127], 98, 249727⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s46 : valid (DivisorExclusions.keep [13]) 25 ⟨0, [131071,9343,8191,1951,1783,1087,127], 91, 131071⟩ = true := by
  exact join_segment [⟨0, [228223,131071,9343,8191,1951,1087,127], 98, 228223⟩, ⟨0, [249727,131071,9343,8191,1783,1087,127], 98, 249727⟩]
    (all_cons_true s44 (all_cons_true s45 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s47 : valid (DivisorExclusions.keep [13]) 26 ⟨0, [9343,8191,1951,1783,1087,127], 74, 9343⟩ = true := by
  exact join_segment [⟨0, [131071,9343,8191,1951,1783,1087,127], 91, 131071⟩]
    (all_cons_true s46 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s48 : valid (DivisorExclusions.keep [13]) 23 ⟨0, [499423,228223,18541,8191,1087], 83, 499423⟩ = true := by decide +kernel

end RequireThirteen
