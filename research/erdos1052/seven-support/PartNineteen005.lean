import PartNineteen004

/-! Kernel replay of a bounded group of independent branches. -/
open FrontierChecker
namespace RequireNineteen
set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s41 : valid (DivisorExclusions.keep [19]) 31 ⟨0, [313,103,61,17], 34, 313⟩ = true := by
  exact join_segment [⟨0, [8191,313,103,61,17], 47, 8191⟩]
    (all_cons_true s40 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s42 : valid (DivisorExclusions.keep [19]) 26 ⟨0, [262111,131071,42703,823,487], 78, 262111⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s43 : valid (DivisorExclusions.keep [19]) 27 ⟨0, [131071,42703,8191,823,487], 73, 131071⟩ = true := by
  exact join_segment [⟨0, [262111,131071,42703,823,487], 78, 262111⟩]
    (all_cons_true s42 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s44 : valid (DivisorExclusions.keep [19]) 28 ⟨0, [42703,8191,823,487], 56, 42703⟩ = true := by
  exact join_segment [⟨0, [131071,42703,8191,823,487], 73, 131071⟩]
    (all_cons_true s43 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s45 : valid (DivisorExclusions.keep [19]) 29 ⟨0, [8191,823,487,157,17], 52, 8191⟩ = true := by
  exact join_segment [⟨0, [42703,8191,823,487], 56, 42703⟩]
    (all_cons_true s44 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s46 : valid (DivisorExclusions.keep [19]) 30 ⟨0, [823,487,157,17], 39, 823⟩ = true := by
  exact join_segment [⟨0, [8191,823,487,157,17], 52, 8191⟩]
    (all_cons_true s45 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s47 : valid (DivisorExclusions.keep [19]) 27 ⟨0, [15583,8191,5023,1087,103], 65, 15583⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s48 : valid (DivisorExclusions.keep [19]) 28 ⟨0, [8191,5023,1087,487,103], 60, 8191⟩ = true := by
  exact join_segment [⟨0, [15583,8191,5023,1087,103], 65, 15583⟩]
    (all_cons_true s47 rfl) (by decide +kernel)

end RequireNineteen
