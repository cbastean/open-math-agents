import PartThirteen001

/-! Kernel replay of a bounded group of independent branches. -/
open FrontierChecker
namespace RequireThirteen
set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s17 : valid (DivisorExclusions.keep [13]) 27 ⟨0, [131071,18541,8191,487,223,17], 74, 131071⟩ = true := by
  exact join_segment [⟨0, [217201,131071,18541,8191,17], 75, 217201⟩, ⟨0, [262111,131071,18541,487,223,17], 79, 262111⟩, ⟨0, [524287,131071,18541,8191,487,223,17], 93, 524287⟩]
    (all_cons_true s7 (all_cons_true s13 (all_cons_true s16 rfl))) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s18 : valid (DivisorExclusions.keep [13]) 25 ⟨0, [524221,217201,18541,17], 64, 524221⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s19 : valid (DivisorExclusions.keep [13]) 26 ⟨0, [262111,217201,18541,17], 63, 262111⟩ = true := by
  exact join_segment [⟨0, [524221,217201,18541,17], 64, 524221⟩]
    (all_cons_true s18 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s20 : valid (DivisorExclusions.keep [13]) 27 ⟨0, [217201,18541,8191,17], 58, 217201⟩ = true := by
  exact join_segment [⟨0, [262111,217201,18541,17], 63, 262111⟩]
    (all_cons_true s19 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s21 : valid (DivisorExclusions.keep [13]) 28 ⟨0, [18541,8191,487,223,17], 57, 18541⟩ = true := by
  exact join_segment [⟨0, [131071,18541,8191,487,223,17], 74, 131071⟩, ⟨0, [217201,18541,8191,17], 58, 217201⟩]
    (all_cons_true s17 (all_cons_true s20 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s22 : valid (DivisorExclusions.keep [13]) 23 ⟨0, [16777183,2096893,1994623,223,127,73,17], 100, 16777183⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s23 : valid (DivisorExclusions.keep [13]) 24 ⟨0, [2096893,1994623,524287,223,127,73,17], 95, 2096893⟩ = true := by
  exact join_segment [⟨0, [16777183,2096893,1994623,223,127,73,17], 100, 16777183⟩]
    (all_cons_true s22 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s24 : valid (DivisorExclusions.keep [13]) 25 ⟨0, [1994623,1048447,524287,223,127,73,17], 94, 1994623⟩ = true := by
  exact join_segment [⟨0, [2096893,1994623,524287,223,127,73,17], 95, 2096893⟩]
    (all_cons_true s23 rfl) (by decide +kernel)

end RequireThirteen
