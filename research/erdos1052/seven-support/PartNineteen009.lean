import PartNineteen008

/-! Kernel replay of a bounded group of independent branches. -/
open FrontierChecker
namespace RequireNineteen
set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s73 : valid (DivisorExclusions.keep [19]) 26 ⟨0, [131071,80263,15607,8191,823,17], 83, 131071⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s74 : valid (DivisorExclusions.keep [19]) 27 ⟨0, [80263,15607,8191,823,17], 66, 80263⟩ = true := by
  exact join_segment [⟨0, [262111,80263,15607,823,17], 71, 262111⟩, ⟨0, [499423,80263,8191,823,17], 71, 499423⟩, ⟨0, [131071,80263,15607,8191,823,17], 83, 131071⟩]
    (all_cons_true s71 (all_cons_true s72 (all_cons_true s73 rfl))) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s75 : valid (DivisorExclusions.keep [19]) 28 ⟨0, [15607,8191,823,127,79,17], 63, 15607⟩ = true := by
  exact join_segment [⟨0, [131071,15607,8191,823,127,79,17], 80, 131071⟩, ⟨0, [80263,15607,8191,823,17], 66, 80263⟩]
    (all_cons_true s69 (all_cons_true s74 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s76 : valid (DivisorExclusions.keep [19]) 22 ⟨0, [3995647,1114111,1048573,131071,80263,16381,823], 128, 3995647⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s77 : valid (DivisorExclusions.keep [19]) 23 ⟨0, [1114111,1048573,131071,80263,16381,1951,823], 117, 1114111⟩ = true := by
  exact join_segment [⟨0, [3995647,1114111,1048573,131071,80263,16381,823], 128, 3995647⟩]
    (all_cons_true s76 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s78 : valid (DivisorExclusions.keep [19]) 24 ⟨0, [1048573,131071,80263,16381,1951,823,17], 101, 1048573⟩ = true := by
  exact join_segment [⟨0, [1114111,1048573,131071,80263,16381,1951,823], 117, 1114111⟩]
    (all_cons_true s77 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s79 : valid (DivisorExclusions.keep [19]) 23 ⟨0, [1685503,1114111,524287,131071,80263,16381,1951], 127, 1685503⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s80 : valid (DivisorExclusions.keep [19]) 24 ⟨0, [1114111,524287,131071,80263,16381,1951,823], 116, 1114111⟩ = true := by
  exact join_segment [⟨0, [1685503,1114111,524287,131071,80263,16381,1951], 127, 1685503⟩]
    (all_cons_true s79 rfl) (by decide +kernel)

end RequireNineteen
