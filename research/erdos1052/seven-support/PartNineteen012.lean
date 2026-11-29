import PartNineteen011

/-! Kernel replay of a bounded group of independent branches. -/
open FrontierChecker
namespace RequireNineteen
set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s97 : valid (DivisorExclusions.keep [19]) 31 ⟨0, [1087,127,103,79,61], 45, 1087⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s98 : valid (DivisorExclusions.keep [19]) 32 ⟨0, [127,103,79,61,17], 39, 127⟩ = true := by
  exact join_segment [⟨0, [823,127,79,61,17], 42, 823⟩, ⟨0, [1087,127,103,79,61], 45, 1087⟩]
    (all_cons_true s96 (all_cons_true s97 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s99 : valid (DivisorExclusions.keep [19]) 32 ⟨0, [271,103,79,61], 36, 271⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s100 : valid (DivisorExclusions.keep [19]) 33 ⟨0, [103,79,61,17], 32, 103⟩ = true := by
  exact join_segment [⟨0, [157,103,61,17], 33, 157⟩, ⟨0, [127,103,79,61,17], 39, 127⟩, ⟨0, [271,103,79,61], 36, 271⟩]
    (all_cons_true s52 (all_cons_true s98 (all_cons_true s99 rfl))) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s101 : valid (DivisorExclusions.keep [19]) 20 ⟨0, [7995391,4194271,3405823,1048573,262111,2503,1087,127], 142, 7995391⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s102 : valid (DivisorExclusions.keep [19]) 21 ⟨0, [4194271,3405823,1048573,262111,2503,1087,127,61], 125, 4194271⟩ = true := by
  exact join_segment [⟨0, [7995391,4194271,3405823,1048573,262111,2503,1087,127], 142, 7995391⟩]
    (all_cons_true s101 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s103 : valid (DivisorExclusions.keep [19]) 22 ⟨0, [3405823,1048573,262111,131071,2503,1087,127,61], 120, 3405823⟩ = true := by
  exact join_segment [⟨0, [4194271,3405823,1048573,262111,2503,1087,127,61], 125, 4194271⟩]
    (all_cons_true s102 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s104 : valid (DivisorExclusions.keep [19]) 20 ⟨0, [67108351,7995391,1689607,1048573,262111,2503,1087], 138, 67108351⟩ = true := by decide +kernel

end RequireNineteen
