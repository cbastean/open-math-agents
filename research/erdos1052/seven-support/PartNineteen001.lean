import PartNineteen000

/-! Kernel replay of a bounded group of independent branches. -/
open FrontierChecker
namespace RequireNineteen
set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s9 : valid (DivisorExclusions.keep [19]) 22 ⟨0, [4194271,2228221,524287,262111,40063,13183,61], 124, 4194271⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s10 : valid (DivisorExclusions.keep [19]) 23 ⟨0, [2228221,524287,262111,131071,40063,13183,61], 119, 2228221⟩ = true := by
  exact join_segment [⟨0, [4194271,2228221,524287,262111,40063,13183,61], 124, 4194271⟩]
    (all_cons_true s9 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s11 : valid (DivisorExclusions.keep [19]) 24 ⟨0, [1114111,524287,262111,131071,40063,13183,61], 118, 1114111⟩ = true := by
  exact join_segment [⟨0, [2228221,524287,262111,131071,40063,13183,61], 119, 2228221⟩]
    (all_cons_true s10 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s12 : valid (DivisorExclusions.keep [19]) 23 ⟨0, [1114111,1048573,262111,131071,40063,13183,61], 119, 1114111⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s13 : valid (DivisorExclusions.keep [19]) 24 ⟨0, [1048573,262111,131071,40063,13183,61,17], 103, 1048573⟩ = true := by
  exact join_segment [⟨0, [1114111,1048573,262111,131071,40063,13183,61], 119, 1114111⟩]
    (all_cons_true s12 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s14 : valid (DivisorExclusions.keep [19]) 25 ⟨0, [524287,262111,131071,40063,13183,61,17], 102, 524287⟩ = true := by
  exact join_segment [⟨0, [1114111,524287,262111,131071,40063,13183,61], 118, 1114111⟩, ⟨0, [1048573,262111,131071,40063,13183,61,17], 103, 1048573⟩]
    (all_cons_true s11 (all_cons_true s13 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s15 : valid (DivisorExclusions.keep [19]) 23 ⟨0, [4194271,524287,499711,262111,40063,13183,17], 120, 4194271⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s16 : valid (DivisorExclusions.keep [19]) 23 ⟨0, [5128063,524287,499711,262111,131071,13183,17], 122, 5128063⟩ = true := by decide +kernel

end RequireNineteen
