import PartNineteen001

/-! Kernel replay of a bounded group of independent branches. -/
open FrontierChecker
namespace RequireNineteen
set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s17 : valid (DivisorExclusions.keep [19]) 24 ⟨0, [524287,499711,262111,131071,40063,13183,17], 115, 524287⟩ = true := by
  exact join_segment [⟨0, [4194271,524287,499711,262111,40063,13183,17], 120, 4194271⟩, ⟨0, [5128063,524287,499711,262111,131071,13183,17], 122, 5128063⟩]
    (all_cons_true s15 (all_cons_true s16 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s18 : valid (DivisorExclusions.keep [19]) 24 ⟨0, [524221,499711,131071,40063,13183,17], 97, 524221⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s19 : valid (DivisorExclusions.keep [19]) 25 ⟨0, [499711,262111,131071,40063,13183,17], 96, 499711⟩ = true := by
  exact join_segment [⟨0, [524287,499711,262111,131071,40063,13183,17], 115, 524287⟩, ⟨0, [524221,499711,131071,40063,13183,17], 97, 524221⟩]
    (all_cons_true s17 (all_cons_true s18 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s20 : valid (DivisorExclusions.keep [19]) 26 ⟨0, [262111,131071,40063,13183,61,17], 83, 262111⟩ = true := by
  exact join_segment [⟨0, [524221,131071,40063,13183,61,17], 84, 524221⟩, ⟨0, [524287,262111,131071,40063,13183,61,17], 102, 524287⟩, ⟨0, [499711,262111,131071,40063,13183,17], 96, 499711⟩]
    (all_cons_true s8 (all_cons_true s14 (all_cons_true s19 rfl))) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s21 : valid (DivisorExclusions.keep [19]) 23 ⟨0, [1048573,1048447,499711,131071,40063,13183,17], 118, 1048573⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s22 : valid (DivisorExclusions.keep [19]) 24 ⟨0, [1048447,524287,499711,131071,40063,13183,17], 117, 1048447⟩ = true := by
  exact join_segment [⟨0, [1048573,1048447,499711,131071,40063,13183,17], 118, 1048573⟩]
    (all_cons_true s21 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s23 : valid (DivisorExclusions.keep [19]) 25 ⟨0, [524287,499711,131071,40063,13183,8191,17], 110, 524287⟩ = true := by
  exact join_segment [⟨0, [1048447,524287,499711,131071,40063,13183,17], 117, 1048447⟩]
    (all_cons_true s22 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s24 : valid (DivisorExclusions.keep [19]) 26 ⟨0, [499711,131071,40063,13183,8191,17], 91, 499711⟩ = true := by
  exact join_segment [⟨0, [524287,499711,131071,40063,13183,8191,17], 110, 524287⟩]
    (all_cons_true s23 rfl) (by decide +kernel)

end RequireNineteen
