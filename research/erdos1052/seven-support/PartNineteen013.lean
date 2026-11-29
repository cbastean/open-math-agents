import PartNineteen012

/-! Kernel replay of a bounded group of independent branches. -/
open FrontierChecker
namespace RequireNineteen
set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s105 : valid (DivisorExclusions.keep [19]) 21 ⟨0, [7995391,1689607,1048573,262111,131071,2503,1087], 129, 7995391⟩ = true := by
  exact join_segment [⟨0, [67108351,7995391,1689607,1048573,262111,2503,1087], 138, 67108351⟩]
    (all_cons_true s104 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s106 : valid (DivisorExclusions.keep [19]) 22 ⟨0, [1689607,1048573,262111,131071,2503,1087,61], 112, 1689607⟩ = true := by
  exact join_segment [⟨0, [7995391,1689607,1048573,262111,131071,2503,1087], 129, 7995391⟩]
    (all_cons_true s105 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s107 : valid (DivisorExclusions.keep [19]) 22 ⟨0, [4194271,1048573,262111,2503,1663,1087,127,61], 114, 4194271⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s108 : valid (DivisorExclusions.keep [19]) 23 ⟨0, [1048573,262111,131071,2503,1663,1087,127,61], 109, 1048573⟩ = true := by
  exact join_segment [⟨0, [3405823,1048573,262111,131071,2503,1087,127,61], 120, 3405823⟩, ⟨0, [1689607,1048573,262111,131071,2503,1087,61], 112, 1689607⟩, ⟨0, [4194271,1048573,262111,2503,1663,1087,127,61], 114, 4194271⟩]
    (all_cons_true s103 (all_cons_true s106 (all_cons_true s107 rfl))) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s109 : valid (DivisorExclusions.keep [19]) 23 ⟨0, [1221463,524287,262111,131071,1663,1087,127], 111, 1221463⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s110 : valid (DivisorExclusions.keep [19]) 24 ⟨0, [524287,262111,131071,2503,1663,1087,127,61], 108, 524287⟩ = true := by
  exact join_segment [⟨0, [1048573,262111,131071,2503,1663,1087,127,61], 109, 1048573⟩, ⟨0, [1221463,524287,262111,131071,1663,1087,127], 111, 1221463⟩]
    (all_cons_true s108 (all_cons_true s109 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s111 : valid (DivisorExclusions.keep [19]) 24 ⟨0, [524221,131071,2503,1663,1087,127,61], 90, 524221⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s112 : valid (DivisorExclusions.keep [19]) 25 ⟨0, [262111,131071,2503,1663,1087,127,61], 89, 262111⟩ = true := by
  exact join_segment [⟨0, [524287,262111,131071,2503,1663,1087,127,61], 108, 524287⟩, ⟨0, [524221,131071,2503,1663,1087,127,61], 90, 524221⟩]
    (all_cons_true s110 (all_cons_true s111 rfl)) (by decide +kernel)

end RequireNineteen
