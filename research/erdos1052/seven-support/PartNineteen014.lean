import PartNineteen013

/-! Kernel replay of a bounded group of independent branches. -/
open FrontierChecker
namespace RequireNineteen
set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s113 : valid (DivisorExclusions.keep [19]) 25 ⟨0, [499711,131071,8191,2503,1663,1087,127], 97, 499711⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s114 : valid (DivisorExclusions.keep [19]) 26 ⟨0, [131071,8191,2503,1663,1087,127,61], 84, 131071⟩ = true := by
  exact join_segment [⟨0, [262111,131071,2503,1663,1087,127,61], 89, 262111⟩, ⟨0, [499711,131071,8191,2503,1663,1087,127], 97, 499711⟩]
    (all_cons_true s112 (all_cons_true s113 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s115 : valid (DivisorExclusions.keep [19]) 27 ⟨0, [8191,2503,1663,1087,127,61], 67, 8191⟩ = true := by
  exact join_segment [⟨0, [131071,8191,2503,1663,1087,127,61], 84, 131071⟩]
    (all_cons_true s114 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s116 : valid (DivisorExclusions.keep [19]) 28 ⟨0, [2503,1663,1087,127,61], 54, 2503⟩ = true := by
  exact join_segment [⟨0, [8191,2503,1663,1087,127,61], 67, 8191⟩]
    (all_cons_true s115 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s117 : valid (DivisorExclusions.keep [19]) 29 ⟨0, [1663,1087,313,127,61], 51, 1663⟩ = true := by
  exact join_segment [⟨0, [2503,1663,1087,127,61], 54, 2503⟩]
    (all_cons_true s116 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s118 : valid (DivisorExclusions.keep [19]) 25 ⟨0, [16381,15607,3301,1087,313], 67, 16381⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s119 : valid (DivisorExclusions.keep [19]) 26 ⟨0, [15607,8191,3301,1087,313], 66, 15607⟩ = true := by
  exact join_segment [⟨0, [16381,15607,3301,1087,313], 67, 16381⟩]
    (all_cons_true s118 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s120 : valid (DivisorExclusions.keep [19]) 27 ⟨0, [8191,3301,1951,1087,313], 63, 8191⟩ = true := by
  exact join_segment [⟨0, [15607,8191,3301,1087,313], 66, 15607⟩]
    (all_cons_true s119 rfl) (by decide +kernel)

end RequireNineteen
