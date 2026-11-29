import PartNineteen002

/-! Kernel replay of a bounded group of independent branches. -/
open FrontierChecker
namespace RequireNineteen
set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s25 : valid (DivisorExclusions.keep [19]) 26 ⟨0, [524287,131071,40063,13183,8191,61,17], 97, 524287⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s26 : valid (DivisorExclusions.keep [19]) 27 ⟨0, [131071,40063,13183,8191,61,17], 78, 131071⟩ = true := by
  exact join_segment [⟨0, [262111,131071,40063,13183,61,17], 83, 262111⟩, ⟨0, [499711,131071,40063,13183,8191,17], 91, 499711⟩, ⟨0, [524287,131071,40063,13183,8191,61,17], 97, 524287⟩]
    (all_cons_true s20 (all_cons_true s24 (all_cons_true s25 rfl))) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s27 : valid (DivisorExclusions.keep [19]) 27 ⟨0, [262111,40063,13183,61,17], 66, 262111⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s28 : valid (DivisorExclusions.keep [19]) 28 ⟨0, [40063,13183,8191,61,17], 61, 40063⟩ = true := by
  exact join_segment [⟨0, [131071,40063,13183,8191,61,17], 78, 131071⟩, ⟨0, [262111,40063,13183,61,17], 66, 262111⟩]
    (all_cons_true s26 (all_cons_true s27 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s29 : valid (DivisorExclusions.keep [19]) 27 ⟨0, [262111,31231,13183,313,17], 68, 262111⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s30 : valid (DivisorExclusions.keep [19]) 28 ⟨0, [31231,13183,8191,313,17], 63, 31231⟩ = true := by
  exact join_segment [⟨0, [262111,31231,13183,313,17], 68, 262111⟩]
    (all_cons_true s29 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s31 : valid (DivisorExclusions.keep [19]) 29 ⟨0, [13183,8191,313,61,17], 54, 13183⟩ = true := by
  exact join_segment [⟨0, [40063,13183,8191,61,17], 61, 40063⟩, ⟨0, [31231,13183,8191,313,17], 63, 31231⟩]
    (all_cons_true s28 (all_cons_true s30 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s32 : valid (DivisorExclusions.keep [19]) 24 ⟨0, [1048573,131071,50263,40063,16381,17], 95, 1048573⟩ = true := by decide +kernel

end RequireNineteen
