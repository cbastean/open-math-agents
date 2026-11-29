import PartNineteen020

/-! Kernel replay of a bounded group of independent branches. -/
open FrontierChecker
namespace RequireNineteen
set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s169 : valid (DivisorExclusions.keep [19]) 26 ⟨0, [20023,16381,991,103,67], 60, 20023⟩ = true := by
  exact join_segment [⟨0, [34303,20023,16381,991,103], 69, 34303⟩]
    (all_cons_true s168 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s170 : valid (DivisorExclusions.keep [19]) 27 ⟨0, [16381,2503,991,103,67], 57, 16381⟩ = true := by
  exact join_segment [⟨0, [20023,16381,991,103,67], 60, 20023⟩]
    (all_cons_true s169 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s171 : valid (DivisorExclusions.keep [19]) 27 ⟨0, [13183,8191,2503,991,67], 63, 13183⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s172 : valid (DivisorExclusions.keep [19]) 28 ⟨0, [8191,2503,991,103,67], 56, 8191⟩ = true := by
  exact join_segment [⟨0, [16381,2503,991,103,67], 57, 16381⟩, ⟨0, [13183,8191,2503,991,67], 63, 13183⟩]
    (all_cons_true s170 (all_cons_true s171 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s173 : valid (DivisorExclusions.keep [19]) 25 ⟨0, [131071,55207,8191,7927,2503], 79, 131071⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s174 : valid (DivisorExclusions.keep [19]) 26 ⟨0, [55207,8191,7927,2503], 62, 55207⟩ = true := by
  exact join_segment [⟨0, [131071,55207,8191,7927,2503], 79, 131071⟩]
    (all_cons_true s173 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s175 : valid (DivisorExclusions.keep [19]) 27 ⟨0, [8191,7927,2503,103,67], 59, 8191⟩ = true := by
  exact join_segment [⟨0, [55207,8191,7927,2503], 62, 55207⟩]
    (all_cons_true s174 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s176 : valid (DivisorExclusions.keep [19]) 28 ⟨0, [7927,2503,103,67], 46, 7927⟩ = true := by
  exact join_segment [⟨0, [8191,7927,2503,103,67], 59, 8191⟩]
    (all_cons_true s175 rfl) (by decide +kernel)

end RequireNineteen
