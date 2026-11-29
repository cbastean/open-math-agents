import PartThirteen000

/-! Kernel replay of a bounded group of independent branches. -/
open FrontierChecker
namespace RequireThirteen
set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s9 : valid (DivisorExclusions.keep [13]) 24 ⟨0, [2373247,524287,262111,131071,487,223,17], 105, 2373247⟩ = true := by
  exact join_segment [⟨0, [4194271,2373247,524287,262111,487,223,17], 110, 4194271⟩]
    (all_cons_true s8 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s10 : valid (DivisorExclusions.keep [13]) 25 ⟨0, [524287,262111,131071,18541,487,223,17], 98, 524287⟩ = true := by
  exact join_segment [⟨0, [2373247,524287,262111,131071,487,223,17], 105, 2373247⟩]
    (all_cons_true s9 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s11 : valid (DivisorExclusions.keep [13]) 24 ⟨0, [2373247,524221,131071,487,223,17], 87, 2373247⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s12 : valid (DivisorExclusions.keep [13]) 25 ⟨0, [524221,131071,18541,487,223,17], 80, 524221⟩ = true := by
  exact join_segment [⟨0, [2373247,524221,131071,487,223,17], 87, 2373247⟩]
    (all_cons_true s11 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s13 : valid (DivisorExclusions.keep [13]) 26 ⟨0, [262111,131071,18541,487,223,17], 79, 262111⟩ = true := by
  exact join_segment [⟨0, [524287,262111,131071,18541,487,223,17], 98, 524287⟩, ⟨0, [524221,131071,18541,487,223,17], 80, 524221⟩]
    (all_cons_true s10 (all_cons_true s12 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s14 : valid (DivisorExclusions.keep [13]) 24 ⟨0, [1048573,1048447,131071,18541,487,223,17], 101, 1048573⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s15 : valid (DivisorExclusions.keep [13]) 25 ⟨0, [1048447,524287,131071,18541,487,223,17], 100, 1048447⟩ = true := by
  exact join_segment [⟨0, [1048573,1048447,131071,18541,487,223,17], 101, 1048573⟩]
    (all_cons_true s14 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s16 : valid (DivisorExclusions.keep [13]) 26 ⟨0, [524287,131071,18541,8191,487,223,17], 93, 524287⟩ = true := by
  exact join_segment [⟨0, [1048447,524287,131071,18541,487,223,17], 100, 1048447⟩]
    (all_cons_true s15 rfl) (by decide +kernel)

end RequireThirteen
