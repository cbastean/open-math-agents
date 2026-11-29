import PartNineteen015

/-! Kernel replay of a bounded group of independent branches. -/
open FrontierChecker
namespace RequireNineteen
set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s129 : valid (DivisorExclusions.keep [19]) 26 ⟨0, [15607,8191,5023,1663,271,127], 74, 15607⟩ = true := by
  exact join_segment [⟨0, [16381,15607,5023,1663,271,127], 75, 16381⟩]
    (all_cons_true s128 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s130 : valid (DivisorExclusions.keep [19]) 27 ⟨0, [8191,5023,1951,1663,271,127], 71, 8191⟩ = true := by
  exact join_segment [⟨0, [15607,8191,5023,1663,271,127], 74, 15607⟩]
    (all_cons_true s129 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s131 : valid (DivisorExclusions.keep [19]) 28 ⟨0, [5023,1951,1663,271,127], 58, 5023⟩ = true := by
  exact join_segment [⟨0, [8191,5023,1951,1663,271,127], 71, 8191⟩]
    (all_cons_true s130 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s132 : valid (DivisorExclusions.keep [19]) 29 ⟨0, [1951,1663,271,157,127], 53, 1951⟩ = true := by
  exact join_segment [⟨0, [5023,1951,1663,271,127], 58, 5023⟩]
    (all_cons_true s131 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s133 : valid (DivisorExclusions.keep [19]) 30 ⟨0, [1663,271,157,127,61], 48, 1663⟩ = true := by
  exact join_segment [⟨0, [1951,1663,271,157,127], 53, 1951⟩]
    (all_cons_true s132 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s134 : valid (DivisorExclusions.keep [19]) 31 ⟨0, [271,157,127,61,13], 41, 271⟩ = true := by
  exact join_segment [⟨0, [1663,271,157,127,61], 48, 1663⟩]
    (all_cons_true s133 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s135 : valid (DivisorExclusions.keep [19]) 32 ⟨0, [157,127,61,17,13], 37, 157⟩ = true := by
  exact join_segment [⟨0, [313,127,61,17,13], 38, 313⟩, ⟨0, [271,157,127,61,13], 41, 271⟩]
    (all_cons_true s127 (all_cons_true s134 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s136 : valid (DivisorExclusions.keep [19]) 33 ⟨0, [127,79,61,17,13], 36, 127⟩ = true := by
  exact join_segment [⟨0, [157,127,61,17,13], 37, 157⟩]
    (all_cons_true s135 rfl) (by decide +kernel)

end RequireNineteen
