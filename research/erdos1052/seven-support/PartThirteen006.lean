import PartThirteen005

/-! Kernel replay of a bounded group of independent branches. -/
open FrontierChecker
namespace RequireThirteen
set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s49 : valid (DivisorExclusions.keep [13]) 24 ⟨0, [228223,18541,15607,8191,1087], 78, 228223⟩ = true := by
  exact join_segment [⟨0, [499423,228223,18541,8191,1087], 83, 499423⟩]
    (all_cons_true s48 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s50 : valid (DivisorExclusions.keep [13]) 24 ⟨0, [262111,18541,15607,1783,1087], 76, 262111⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s51 : valid (DivisorExclusions.keep [13]) 25 ⟨0, [18541,15607,8191,1783,1087], 71, 18541⟩ = true := by
  exact join_segment [⟨0, [228223,18541,15607,8191,1087], 78, 228223⟩, ⟨0, [262111,18541,15607,1783,1087], 76, 262111⟩]
    (all_cons_true s49 (all_cons_true s50 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s52 : valid (DivisorExclusions.keep [13]) 26 ⟨0, [15607,8191,1783,1087,127,73], 70, 15607⟩ = true := by
  exact join_segment [⟨0, [18541,15607,8191,1783,1087], 71, 18541⟩]
    (all_cons_true s51 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s53 : valid (DivisorExclusions.keep [13]) 24 ⟨0, [131071,18541,16381,1951,1783,1087], 86, 131071⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s54 : valid (DivisorExclusions.keep [13]) 25 ⟨0, [18541,16381,1951,1783,1087], 69, 18541⟩ = true := by
  exact join_segment [⟨0, [131071,18541,16381,1951,1783,1087], 86, 131071⟩]
    (all_cons_true s53 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s55 : valid (DivisorExclusions.keep [13]) 26 ⟨0, [16381,1951,1783,1087,127,73], 68, 16381⟩ = true := by
  exact join_segment [⟨0, [18541,16381,1951,1783,1087], 69, 18541⟩]
    (all_cons_true s54 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s56 : valid (DivisorExclusions.keep [13]) 27 ⟨0, [8191,1951,1783,1087,127,73], 67, 8191⟩ = true := by
  exact join_segment [⟨0, [9343,8191,1951,1783,1087,127], 74, 9343⟩, ⟨0, [15607,8191,1783,1087,127,73], 70, 15607⟩, ⟨0, [16381,1951,1783,1087,127,73], 68, 16381⟩]
    (all_cons_true s47 (all_cons_true s52 (all_cons_true s55 rfl))) (by decide +kernel)

end RequireThirteen
