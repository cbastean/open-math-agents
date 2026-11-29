import PartNineteen006

/-! Kernel replay of a bounded group of independent branches. -/
open FrontierChecker
namespace RequireNineteen
set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s57 : valid (DivisorExclusions.keep [19]) 23 ⟨0, [1048573,499423,262111,131071,823,127,79,17], 110, 1048573⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s58 : valid (DivisorExclusions.keep [19]) 24 ⟨0, [524287,499423,262111,131071,823,127,79,17], 109, 524287⟩ = true := by
  exact join_segment [⟨0, [1048573,499423,262111,131071,823,127,79,17], 110, 1048573⟩]
    (all_cons_true s57 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s59 : valid (DivisorExclusions.keep [19]) 25 ⟨0, [499423,262111,131071,823,127,79,17], 90, 499423⟩ = true := by
  exact join_segment [⟨0, [524221,499423,131071,823,127,79,17], 91, 524221⟩, ⟨0, [524287,499423,262111,131071,823,127,79,17], 109, 524287⟩]
    (all_cons_true s56 (all_cons_true s58 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s60 : valid (DivisorExclusions.keep [19]) 23 ⟨0, [1048573,524221,131071,15607,823,127,79,17], 106, 1048573⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s61 : valid (DivisorExclusions.keep [19]) 24 ⟨0, [524287,524221,131071,15607,823,127,79,17], 105, 524287⟩ = true := by
  exact join_segment [⟨0, [1048573,524221,131071,15607,823,127,79,17], 106, 1048573⟩]
    (all_cons_true s60 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s62 : valid (DivisorExclusions.keep [19]) 25 ⟨0, [524221,131071,15607,823,127,79,17], 86, 524221⟩ = true := by
  exact join_segment [⟨0, [524287,524221,131071,15607,823,127,79,17], 105, 524287⟩]
    (all_cons_true s61 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s63 : valid (DivisorExclusions.keep [19]) 26 ⟨0, [262111,131071,15607,823,127,79,17], 85, 262111⟩ = true := by
  exact join_segment [⟨0, [499423,262111,131071,823,127,79,17], 90, 499423⟩, ⟨0, [524221,131071,15607,823,127,79,17], 86, 524221⟩]
    (all_cons_true s59 (all_cons_true s62 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s64 : valid (DivisorExclusions.keep [19]) 24 ⟨0, [1048447,524287,499423,131071,823,127,79,17], 111, 1048447⟩ = true := by decide +kernel

end RequireNineteen
