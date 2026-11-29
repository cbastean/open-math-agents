import PartNineteen028

/-! Kernel replay of a bounded group of independent branches. -/
open FrontierChecker
namespace RequireNineteen
set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s233 : valid (DivisorExclusions.keep [19]) 39 ⟨2, [7,5], 17, 7⟩ = true := by
  exact join_segment [⟨2, [13,5], 18, 13⟩]
    (all_cons_true s232 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s234 : valid (DivisorExclusions.keep [19]) 40 ⟨2, [5], 14, 5⟩ = true := by
  exact join_segment [⟨2, [7,5], 17, 7⟩]
    (all_cons_true s233 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem exhaustive : valid (DivisorExclusions.keep [19]) 41 ⟨3, [], 13, 3⟩ = true := by
  exact join_segment [⟨2, [5], 14, 5⟩]
    (all_cons_true s234 rfl) (by decide +kernel)

end RequireNineteen
#print axioms RequireNineteen.exhaustive
