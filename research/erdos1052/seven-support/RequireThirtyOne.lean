import DivisorExclusions
import Segments

/-! Kernel certificate for an excluded prime configuration. -/

open FrontierChecker

namespace RequireThirtyOne

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s1 : valid (DivisorExclusions.keep [31]) 29 ⟨0, [6007,191,127,103,73], 49, 6007⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s2 : valid (DivisorExclusions.keep [31]) 30 ⟨0, [751,191,127,103,73], 46, 751⟩ = true := by
  exact join_segment [⟨0, [6007,191,127,103,73], 49, 6007⟩]
    (all_cons_true s1 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s3 : valid (DivisorExclusions.keep [31]) 31 ⟨0, [191,127,103,73,47], 42, 191⟩ = true := by
  exact join_segment [⟨0, [751,191,127,103,73], 46, 751⟩]
    (all_cons_true s2 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s4 : valid (DivisorExclusions.keep [31]) 30 ⟨0, [751,383,127,103,73], 47, 751⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s5 : valid (DivisorExclusions.keep [31]) 31 ⟨0, [383,127,103,73,47], 43, 383⟩ = true := by
  exact join_segment [⟨0, [751,383,127,103,73], 47, 751⟩]
    (all_cons_true s4 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s6 : valid (DivisorExclusions.keep [31]) 32 ⟨1, [127,103,73,47], 36, 127⟩ = true := by
  exact join_segment [⟨0, [191,127,103,73,47], 42, 191⟩, ⟨0, [383,127,103,73,47], 43, 383⟩]
    (all_cons_true s3 (all_cons_true s5 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s7 : valid (DivisorExclusions.keep [31]) 33 ⟨1, [103,73,47], 29, 103⟩ = true := by
  exact join_segment [⟨1, [127,103,73,47], 36, 127⟩]
    (all_cons_true s6 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s8 : valid (DivisorExclusions.keep [31]) 34 ⟨1, [73,47,13], 26, 73⟩ = true := by
  exact join_segment [⟨1, [103,73,47], 29, 103⟩]
    (all_cons_true s7 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s9 : valid (DivisorExclusions.keep [31]) 35 ⟨1, [47,37,13], 25, 47⟩ = true := by
  exact join_segment [⟨1, [73,47,13], 26, 73⟩]
    (all_cons_true s8 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s10 : valid (DivisorExclusions.keep [31]) 36 ⟨2, [37,13], 21, 37⟩ = true := by
  exact join_segment [⟨1, [47,37,13], 25, 47⟩]
    (all_cons_true s9 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s11 : valid (DivisorExclusions.keep [31]) 37 ⟨2, [19,13], 20, 19⟩ = true := by
  exact join_segment [⟨2, [37,13], 21, 37⟩]
    (all_cons_true s10 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s12 : valid (DivisorExclusions.keep [31]) 35 ⟨0, [103,19,17], 24, 103⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s13 : valid (DivisorExclusions.keep [31]) 36 ⟨0, [19,17,13], 21, 19⟩ = true := by
  exact join_segment [⟨0, [103,19,17], 24, 103⟩]
    (all_cons_true s12 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s14 : valid (DivisorExclusions.keep [31]) 37 ⟨0, [17,13,5], 19, 17⟩ = true := by
  exact join_segment [⟨0, [19,17,13], 21, 19⟩]
    (all_cons_true s13 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s15 : valid (DivisorExclusions.keep [31]) 38 ⟨2, [13,5], 18, 13⟩ = true := by
  exact join_segment [⟨2, [19,13], 20, 19⟩, ⟨0, [17,13,5], 19, 17⟩]
    (all_cons_true s11 (all_cons_true s14 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s16 : valid (DivisorExclusions.keep [31]) 39 ⟨2, [7,5], 17, 7⟩ = true := by
  exact join_segment [⟨2, [13,5], 18, 13⟩]
    (all_cons_true s15 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s17 : valid (DivisorExclusions.keep [31]) 40 ⟨2, [5], 14, 5⟩ = true := by
  exact join_segment [⟨2, [7,5], 17, 7⟩]
    (all_cons_true s16 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem exhaustive : valid (DivisorExclusions.keep [31]) 41 ⟨3, [], 13, 3⟩ = true := by
  exact join_segment [⟨2, [5], 14, 5⟩]
    (all_cons_true s17 rfl) (by decide +kernel)

end RequireThirtyOne

#print axioms RequireThirtyOne.exhaustive
