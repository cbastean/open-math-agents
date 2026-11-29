import PartNineteen010

/-! Kernel replay of a bounded group of independent branches. -/
open FrontierChecker
namespace RequireNineteen
set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s89 : valid (DivisorExclusions.keep [19]) 24 ⟨0, [499423,276343,131071,10111,823], 86, 499423⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s90 : valid (DivisorExclusions.keep [19]) 25 ⟨0, [276343,131071,15607,10111,823], 81, 276343⟩ = true := by
  exact join_segment [⟨0, [499423,276343,131071,10111,823], 86, 499423⟩]
    (all_cons_true s89 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s91 : valid (DivisorExclusions.keep [19]) 26 ⟨0, [131071,34543,15607,10111,823], 78, 131071⟩ = true := by
  exact join_segment [⟨0, [276343,131071,15607,10111,823], 81, 276343⟩]
    (all_cons_true s90 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s92 : valid (DivisorExclusions.keep [19]) 27 ⟨0, [34543,15607,10111,823], 61, 34543⟩ = true := by
  exact join_segment [⟨0, [131071,34543,15607,10111,823], 78, 131071⟩]
    (all_cons_true s91 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s93 : valid (DivisorExclusions.keep [19]) 28 ⟨0, [15607,10111,823,127,17], 57, 15607⟩ = true := by
  exact join_segment [⟨0, [34543,15607,10111,823], 61, 34543⟩]
    (all_cons_true s92 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s94 : valid (DivisorExclusions.keep [19]) 29 ⟨0, [10111,1951,823,127,17], 54, 10111⟩ = true := by
  exact join_segment [⟨0, [15607,10111,823,127,17], 57, 15607⟩]
    (all_cons_true s93 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s95 : valid (DivisorExclusions.keep [19]) 30 ⟨0, [1951,823,127,79,17], 47, 1951⟩ = true := by
  exact join_segment [⟨0, [8191,1951,823,127,79,17], 60, 8191⟩, ⟨0, [10111,1951,823,127,17], 54, 10111⟩]
    (all_cons_true s88 (all_cons_true s94 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s96 : valid (DivisorExclusions.keep [19]) 31 ⟨0, [823,127,79,61,17], 42, 823⟩ = true := by
  exact join_segment [⟨0, [1951,823,127,79,17], 47, 1951⟩]
    (all_cons_true s95 rfl) (by decide +kernel)

end RequireNineteen
