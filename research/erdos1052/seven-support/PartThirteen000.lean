import DivisorExclusions
import Segments

/-! Kernel replay of a bounded group of independent branches. -/
open FrontierChecker
namespace RequireThirteen
set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s1 : valid (DivisorExclusions.keep [13]) 23 ⟨0, [35647231,16777183,217201,131071,18541], 107, 35647231⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s2 : valid (DivisorExclusions.keep [13]) 24 ⟨0, [16777183,217201,131071,18541,8191,17], 99, 16777183⟩ = true := by
  exact join_segment [⟨0, [35647231,16777183,217201,131071,18541], 107, 35647231⟩]
    (all_cons_true s1 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s3 : valid (DivisorExclusions.keep [13]) 25 ⟨0, [524287,217201,131071,18541,8191,17], 94, 524287⟩ = true := by
  exact join_segment [⟨0, [16777183,217201,131071,18541,8191,17], 99, 16777183⟩]
    (all_cons_true s2 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s4 : valid (DivisorExclusions.keep [13]) 24 ⟨0, [2096893,217201,131071,18541,17], 83, 2096893⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s5 : valid (DivisorExclusions.keep [13]) 25 ⟨0, [1048447,217201,131071,18541,17], 82, 1048447⟩ = true := by
  exact join_segment [⟨0, [2096893,217201,131071,18541,17], 83, 2096893⟩]
    (all_cons_true s4 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s6 : valid (DivisorExclusions.keep [13]) 25 ⟨0, [1114111,217201,131071,18541,8191], 91, 1114111⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s7 : valid (DivisorExclusions.keep [13]) 26 ⟨0, [217201,131071,18541,8191,17], 75, 217201⟩ = true := by
  exact join_segment [⟨0, [524287,217201,131071,18541,8191,17], 94, 524287⟩, ⟨0, [1048447,217201,131071,18541,17], 82, 1048447⟩, ⟨0, [1114111,217201,131071,18541,8191], 91, 1114111⟩]
    (all_cons_true s3 (all_cons_true s5 (all_cons_true s6 rfl))) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s8 : valid (DivisorExclusions.keep [13]) 23 ⟨0, [4194271,2373247,524287,262111,487,223,17], 110, 4194271⟩ = true := by decide +kernel

end RequireThirteen
