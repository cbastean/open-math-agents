import PartThirteen002

/-! Kernel replay of a bounded group of independent branches. -/
open FrontierChecker
namespace RequireThirteen
set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s25 : valid (DivisorExclusions.keep [13]) 26 ⟨0, [1048447,524287,15583,223,127,73,17], 87, 1048447⟩ = true := by
  exact join_segment [⟨0, [1994623,1048447,524287,223,127,73,17], 94, 1994623⟩]
    (all_cons_true s24 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s26 : valid (DivisorExclusions.keep [13]) 26 ⟨0, [1114111,524287,15583,8191,223,127,73], 96, 1114111⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s27 : valid (DivisorExclusions.keep [13]) 27 ⟨0, [524287,15583,8191,223,127,73,17], 80, 524287⟩ = true := by
  exact join_segment [⟨0, [1048447,524287,15583,223,127,73,17], 87, 1048447⟩, ⟨0, [1114111,524287,15583,8191,223,127,73], 96, 1114111⟩]
    (all_cons_true s25 (all_cons_true s26 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s28 : valid (DivisorExclusions.keep [13]) 28 ⟨0, [15583,8191,223,127,73,17], 61, 15583⟩ = true := by
  exact join_segment [⟨0, [524287,15583,8191,223,127,73,17], 80, 524287⟩]
    (all_cons_true s27 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s29 : valid (DivisorExclusions.keep [13]) 27 ⟨0, [217201,16381,127,73,17], 58, 217201⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s30 : valid (DivisorExclusions.keep [13]) 28 ⟨0, [16381,487,223,127,73,17], 57, 16381⟩ = true := by
  exact join_segment [⟨0, [217201,16381,127,73,17], 58, 217201⟩]
    (all_cons_true s29 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s31 : valid (DivisorExclusions.keep [13]) 27 ⟨0, [131071,34543,8191,487,223,73], 77, 131071⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s32 : valid (DivisorExclusions.keep [13]) 28 ⟨0, [34543,8191,487,223,73], 60, 34543⟩ = true := by
  exact join_segment [⟨0, [131071,34543,8191,487,223,73], 77, 131071⟩]
    (all_cons_true s31 rfl) (by decide +kernel)

end RequireThirteen
