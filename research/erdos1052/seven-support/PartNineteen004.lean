import PartNineteen003

/-! Kernel replay of a bounded group of independent branches. -/
open FrontierChecker
namespace RequireNineteen
set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s33 : valid (DivisorExclusions.keep [19]) 25 ⟨0, [524287,131071,50263,40063,16381,17], 94, 524287⟩ = true := by
  exact join_segment [⟨0, [1048573,131071,50263,40063,16381,17], 95, 1048573⟩]
    (all_cons_true s32 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s34 : valid (DivisorExclusions.keep [19]) 26 ⟨0, [131071,50263,40063,16381,17], 75, 131071⟩ = true := by
  exact join_segment [⟨0, [524287,131071,50263,40063,16381,17], 94, 524287⟩]
    (all_cons_true s33 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s35 : valid (DivisorExclusions.keep [19]) 27 ⟨0, [50263,40063,16381,17], 58, 50263⟩ = true := by
  exact join_segment [⟨0, [131071,50263,40063,16381,17], 75, 131071⟩]
    (all_cons_true s34 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s36 : valid (DivisorExclusions.keep [19]) 28 ⟨0, [40063,16381,103,61,17], 55, 40063⟩ = true := by
  exact join_segment [⟨0, [50263,40063,16381,17], 58, 50263⟩]
    (all_cons_true s35 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s37 : valid (DivisorExclusions.keep [19]) 27 ⟨0, [131071,21283,16381,103,61], 67, 131071⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s38 : valid (DivisorExclusions.keep [19]) 28 ⟨0, [21283,16381,103,61], 50, 21283⟩ = true := by
  exact join_segment [⟨0, [131071,21283,16381,103,61], 67, 131071⟩]
    (all_cons_true s37 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s39 : valid (DivisorExclusions.keep [19]) 29 ⟨0, [16381,313,103,61,17], 48, 16381⟩ = true := by
  exact join_segment [⟨0, [40063,16381,103,61,17], 55, 40063⟩, ⟨0, [21283,16381,103,61], 50, 21283⟩]
    (all_cons_true s36 (all_cons_true s38 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s40 : valid (DivisorExclusions.keep [19]) 30 ⟨0, [8191,313,103,61,17], 47, 8191⟩ = true := by
  exact join_segment [⟨0, [13183,8191,313,61,17], 54, 13183⟩, ⟨0, [16381,313,103,61,17], 48, 16381⟩]
    (all_cons_true s31 (all_cons_true s39 rfl)) (by decide +kernel)

end RequireNineteen
