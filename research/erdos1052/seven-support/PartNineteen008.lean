import PartNineteen007

/-! Kernel replay of a bounded group of independent branches. -/
open FrontierChecker
namespace RequireNineteen
set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s65 : valid (DivisorExclusions.keep [19]) 24 ⟨0, [552703,524287,499423,131071,8191,823,79], 112, 552703⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s66 : valid (DivisorExclusions.keep [19]) 25 ⟨0, [524287,499423,131071,8191,823,127,79,17], 104, 524287⟩ = true := by
  exact join_segment [⟨0, [1048447,524287,499423,131071,823,127,79,17], 111, 1048447⟩, ⟨0, [552703,524287,499423,131071,8191,823,79], 112, 552703⟩]
    (all_cons_true s64 (all_cons_true s65 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s67 : valid (DivisorExclusions.keep [19]) 26 ⟨0, [499423,131071,8191,823,127,79,17], 85, 499423⟩ = true := by
  exact join_segment [⟨0, [524287,499423,131071,8191,823,127,79,17], 104, 524287⟩]
    (all_cons_true s66 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s68 : valid (DivisorExclusions.keep [19]) 26 ⟨0, [524287,131071,15607,8191,823,127,79,17], 99, 524287⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s69 : valid (DivisorExclusions.keep [19]) 27 ⟨0, [131071,15607,8191,823,127,79,17], 80, 131071⟩ = true := by
  exact join_segment [⟨0, [262111,131071,15607,823,127,79,17], 85, 262111⟩, ⟨0, [499423,131071,8191,823,127,79,17], 85, 499423⟩, ⟨0, [524287,131071,15607,8191,823,127,79,17], 99, 524287⟩]
    (all_cons_true s63 (all_cons_true s67 (all_cons_true s68 rfl))) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s70 : valid (DivisorExclusions.keep [19]) 25 ⟨0, [499423,262111,80263,823,17], 76, 499423⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s71 : valid (DivisorExclusions.keep [19]) 26 ⟨0, [262111,80263,15607,823,17], 71, 262111⟩ = true := by
  exact join_segment [⟨0, [499423,262111,80263,823,17], 76, 499423⟩]
    (all_cons_true s70 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s72 : valid (DivisorExclusions.keep [19]) 26 ⟨0, [499423,80263,8191,823,17], 71, 499423⟩ = true := by decide +kernel

end RequireNineteen
