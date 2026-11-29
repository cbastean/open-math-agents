import PartNineteen026

/-! Kernel replay of a bounded group of independent branches. -/
open FrontierChecker
namespace RequireNineteen
set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s217 : valid (DivisorExclusions.keep [19]) 27 ⟨0, [991,823,541,313,127], 53, 991⟩ = true := by
  exact join_segment [⟨0, [2503,991,823,541,127], 56, 2503⟩]
    (all_cons_true s216 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s218 : valid (DivisorExclusions.keep [19]) 28 ⟨0, [823,541,313,127,31], 48, 823⟩ = true := by
  exact join_segment [⟨0, [991,823,541,313,127], 53, 991⟩]
    (all_cons_true s217 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s219 : valid (DivisorExclusions.keep [19]) 29 ⟨0, [541,313,127,103,31], 45, 541⟩ = true := by
  exact join_segment [⟨0, [823,541,313,127,31], 48, 823⟩]
    (all_cons_true s218 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s220 : valid (DivisorExclusions.keep [19]) 30 ⟨0, [313,271,127,103,31], 44, 313⟩ = true := by
  exact join_segment [⟨0, [541,313,127,103,31], 45, 541⟩]
    (all_cons_true s219 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s221 : valid (DivisorExclusions.keep [19]) 31 ⟨0, [271,157,127,103,31], 43, 271⟩ = true := by
  exact join_segment [⟨0, [313,271,127,103,31], 44, 313⟩]
    (all_cons_true s220 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s222 : valid (DivisorExclusions.keep [19]) 32 ⟨0, [157,127,103,31,17], 39, 157⟩ = true := by
  exact join_segment [⟨0, [271,157,127,103,31], 43, 271⟩]
    (all_cons_true s221 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s223 : valid (DivisorExclusions.keep [19]) 33 ⟨0, [127,103,79,31,17], 38, 127⟩ = true := by
  exact join_segment [⟨0, [157,127,103,31,17], 39, 157⟩]
    (all_cons_true s222 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s224 : valid (DivisorExclusions.keep [19]) 34 ⟨0, [103,79,31,17], 31, 103⟩ = true := by
  exact join_segment [⟨0, [127,103,79,31,17], 38, 127⟩]
    (all_cons_true s223 rfl) (by decide +kernel)

end RequireNineteen
