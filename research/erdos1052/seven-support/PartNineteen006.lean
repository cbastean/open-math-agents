import PartNineteen005

/-! Kernel replay of a bounded group of independent branches. -/
open FrontierChecker
namespace RequireNineteen
set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s49 : valid (DivisorExclusions.keep [19]) 29 ⟨0, [5023,1087,487,103], 47, 5023⟩ = true := by
  exact join_segment [⟨0, [8191,5023,1087,487,103], 60, 8191⟩]
    (all_cons_true s48 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s50 : valid (DivisorExclusions.keep [19]) 30 ⟨0, [1087,487,157,103], 42, 1087⟩ = true := by
  exact join_segment [⟨0, [5023,1087,487,103], 47, 5023⟩]
    (all_cons_true s49 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s51 : valid (DivisorExclusions.keep [19]) 31 ⟨0, [487,157,103,17], 36, 487⟩ = true := by
  exact join_segment [⟨0, [823,487,157,17], 39, 823⟩, ⟨0, [1087,487,157,103], 42, 1087⟩]
    (all_cons_true s46 (all_cons_true s50 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s52 : valid (DivisorExclusions.keep [19]) 32 ⟨0, [157,103,61,17], 33, 157⟩ = true := by
  exact join_segment [⟨0, [313,103,61,17], 34, 313⟩, ⟨0, [487,157,103,17], 36, 487⟩]
    (all_cons_true s41 (all_cons_true s51 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s53 : valid (DivisorExclusions.keep [19]) 22 ⟨0, [1048573,524221,499423,131071,823,127,79,17], 111, 1048573⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s54 : valid (DivisorExclusions.keep [19]) 22 ⟨0, [1114111,524287,524221,499423,131071,823,127,79], 126, 1114111⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s55 : valid (DivisorExclusions.keep [19]) 23 ⟨0, [524287,524221,499423,131071,823,127,79,17], 110, 524287⟩ = true := by
  exact join_segment [⟨0, [1048573,524221,499423,131071,823,127,79,17], 111, 1048573⟩, ⟨0, [1114111,524287,524221,499423,131071,823,127,79], 126, 1114111⟩]
    (all_cons_true s53 (all_cons_true s54 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s56 : valid (DivisorExclusions.keep [19]) 24 ⟨0, [524221,499423,131071,823,127,79,17], 91, 524221⟩ = true := by
  exact join_segment [⟨0, [524287,524221,499423,131071,823,127,79,17], 110, 524287⟩]
    (all_cons_true s55 rfl) (by decide +kernel)

end RequireNineteen
