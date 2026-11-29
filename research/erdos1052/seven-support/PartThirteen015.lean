import PartThirteen014

/-! Kernel replay of a bounded group of independent branches. -/
open FrontierChecker
namespace RequireThirteen
set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s121 : valid (DivisorExclusions.keep [13]) 35 ⟨1, [41,37,31], 26, 41⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s122 : valid (DivisorExclusions.keep [13]) 35 ⟨1, [47,37,31,7], 29, 47⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s123 : valid (DivisorExclusions.keep [13]) 36 ⟨2, [37,31,7], 25, 37⟩ = true := by
  exact join_segment [⟨1, [41,37,31], 26, 41⟩, ⟨1, [47,37,31,7], 29, 47⟩]
    (all_cons_true s121 (all_cons_true s122 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s124 : valid (DivisorExclusions.keep [13]) 37 ⟨2, [31,19,7], 24, 31⟩ = true := by
  exact join_segment [⟨2, [37,31,7], 25, 37⟩]
    (all_cons_true s123 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s125 : valid (DivisorExclusions.keep [13]) 38 ⟨2, [19,7], 19, 19⟩ = true := by
  exact join_segment [⟨2, [31,19,7], 24, 31⟩]
    (all_cons_true s124 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s126 : valid (DivisorExclusions.keep [13]) 39 ⟨2, [7,5], 17, 7⟩ = true := by
  exact join_segment [⟨0, [17,7,5], 18, 17⟩, ⟨2, [19,7], 19, 19⟩]
    (all_cons_true s120 (all_cons_true s125 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s127 : valid (DivisorExclusions.keep [13]) 40 ⟨2, [5], 14, 5⟩ = true := by
  exact join_segment [⟨2, [7,5], 17, 7⟩]
    (all_cons_true s126 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem exhaustive : valid (DivisorExclusions.keep [13]) 41 ⟨3, [], 13, 3⟩ = true := by
  exact join_segment [⟨2, [5], 14, 5⟩]
    (all_cons_true s127 rfl) (by decide +kernel)

end RequireThirteen
#print axioms RequireThirteen.exhaustive
