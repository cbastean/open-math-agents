import PartNineteen014

/-! Kernel replay of a bounded group of independent branches. -/
open FrontierChecker
namespace RequireNineteen
set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s121 : valid (DivisorExclusions.keep [19]) 28 ⟨0, [3301,1951,1087,313], 50, 3301⟩ = true := by
  exact join_segment [⟨0, [8191,3301,1951,1087,313], 63, 8191⟩]
    (all_cons_true s120 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s122 : valid (DivisorExclusions.keep [19]) 29 ⟨0, [1951,1087,313,127,13], 49, 1951⟩ = true := by
  exact join_segment [⟨0, [3301,1951,1087,313], 50, 3301⟩]
    (all_cons_true s121 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s123 : valid (DivisorExclusions.keep [19]) 30 ⟨0, [1087,313,127,61,13], 44, 1087⟩ = true := by
  exact join_segment [⟨0, [1663,1087,313,127,61], 51, 1663⟩, ⟨0, [1951,1087,313,127,13], 49, 1951⟩]
    (all_cons_true s117 (all_cons_true s122 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s124 : valid (DivisorExclusions.keep [19]) 29 ⟨0, [524287,487,313,127,17,13], 60, 524287⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s125 : valid (DivisorExclusions.keep [19]) 30 ⟨0, [487,313,127,17,13], 41, 487⟩ = true := by
  exact join_segment [⟨0, [524287,487,313,127,17,13], 60, 524287⟩]
    (all_cons_true s124 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s126 : valid (DivisorExclusions.keep [19]) 30 ⟨0, [883,313,127,61], 40, 883⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s127 : valid (DivisorExclusions.keep [19]) 31 ⟨0, [313,127,61,17,13], 38, 313⟩ = true := by
  exact join_segment [⟨0, [1087,313,127,61,13], 44, 1087⟩, ⟨0, [487,313,127,17,13], 41, 487⟩, ⟨0, [883,313,127,61], 40, 883⟩]
    (all_cons_true s123 (all_cons_true s125 (all_cons_true s126 rfl))) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s128 : valid (DivisorExclusions.keep [19]) 25 ⟨0, [16381,15607,5023,1663,271,127], 75, 16381⟩ = true := by decide +kernel

end RequireNineteen
