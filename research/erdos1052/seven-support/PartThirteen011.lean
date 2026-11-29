import PartThirteen010

/-! Kernel replay of a bounded group of independent branches. -/
open FrontierChecker
namespace RequireThirteen
set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s89 : valid (DivisorExclusions.keep [13]) 26 ⟨0, [69247,16333,127,61], 52, 69247⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s90 : valid (DivisorExclusions.keep [13]) 27 ⟨0, [16333,541,127,61], 45, 16333⟩ = true := by
  exact join_segment [⟨0, [69247,16333,127,61], 52, 69247⟩]
    (all_cons_true s89 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s91 : valid (DivisorExclusions.keep [13]) 28 ⟨0, [8167,541,127,61], 44, 8167⟩ = true := by
  exact join_segment [⟨0, [16333,541,127,61], 45, 16333⟩]
    (all_cons_true s90 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s92 : valid (DivisorExclusions.keep [13]) 29 ⟨0, [1021,541,127,61], 41, 1021⟩ = true := by
  exact join_segment [⟨0, [8191,1021,541,127,61], 54, 8191⟩, ⟨0, [8167,541,127,61], 44, 8167⟩]
    (all_cons_true s88 (all_cons_true s91 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s93 : valid (DivisorExclusions.keep [13]) 29 ⟨0, [1777,541,73,61], 41, 1777⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s94 : valid (DivisorExclusions.keep [13]) 29 ⟨0, [853,541,127,73], 41, 853⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s95 : valid (DivisorExclusions.keep [13]) 30 ⟨0, [541,127,73,61,7], 40, 541⟩ = true := by
  exact join_segment [⟨0, [1951,541,127,73,7], 45, 1951⟩, ⟨0, [1021,541,127,61], 41, 1021⟩, ⟨0, [1777,541,73,61], 41, 1777⟩, ⟨0, [853,541,127,73], 41, 853⟩]
    (all_cons_true s78 (all_cons_true s92 (all_cons_true s93 (all_cons_true s94 rfl)))) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s96 : valid (DivisorExclusions.keep [13]) 29 ⟨0, [3583,487,271,127,73], 51, 3583⟩ = true := by decide +kernel

end RequireThirteen
