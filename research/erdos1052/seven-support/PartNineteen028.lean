import PartNineteen027

/-! Kernel replay of a bounded group of independent branches. -/
open FrontierChecker
namespace RequireNineteen
set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s225 : valid (DivisorExclusions.keep [19]) 35 ⟨0, [79,31,17,13], 28, 79⟩ = true := by
  exact join_segment [⟨0, [103,79,31,17], 31, 103⟩]
    (all_cons_true s224 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s226 : valid (DivisorExclusions.keep [19]) 36 ⟨0, [31,17,13,5], 24, 31⟩ = true := by
  exact join_segment [⟨0, [61,17,13,5], 25, 61⟩, ⟨0, [67,31,13,5], 26, 67⟩, ⟨0, [79,31,17,13], 28, 79⟩]
    (all_cons_true s140 (all_cons_true s215 (all_cons_true s225 rfl))) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s227 : valid (DivisorExclusions.keep [19]) 37 ⟨0, [17,13,5], 19, 17⟩ = true := by
  exact join_segment [⟨0, [31,17,13,5], 24, 31⟩]
    (all_cons_true s226 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s228 : valid (DivisorExclusions.keep [19]) 35 ⟨1, [61,47,13,5], 28, 61⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s229 : valid (DivisorExclusions.keep [19]) 36 ⟨1, [47,31,13,5], 27, 47⟩ = true := by
  exact join_segment [⟨1, [61,47,13,5], 28, 61⟩]
    (all_cons_true s228 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s230 : valid (DivisorExclusions.keep [19]) 36 ⟨2, [61,13,5], 24, 61⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s231 : valid (DivisorExclusions.keep [19]) 37 ⟨2, [31,13,5], 23, 31⟩ = true := by
  exact join_segment [⟨1, [47,31,13,5], 27, 47⟩, ⟨2, [61,13,5], 24, 61⟩]
    (all_cons_true s229 (all_cons_true s230 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s232 : valid (DivisorExclusions.keep [19]) 38 ⟨2, [13,5], 18, 13⟩ = true := by
  exact join_segment [⟨0, [17,13,5], 19, 17⟩, ⟨2, [31,13,5], 23, 31⟩]
    (all_cons_true s227 (all_cons_true s231 rfl)) (by decide +kernel)

end RequireNineteen
