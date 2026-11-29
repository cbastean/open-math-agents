import PartNineteen021

/-! Kernel replay of a bounded group of independent branches. -/
open FrontierChecker
namespace RequireNineteen
set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s177 : valid (DivisorExclusions.keep [19]) 29 ⟨0, [2503,991,103,67], 43, 2503⟩ = true := by
  exact join_segment [⟨0, [8191,2503,991,103,67], 56, 8191⟩, ⟨0, [7927,2503,103,67], 46, 7927⟩]
    (all_cons_true s172 (all_cons_true s176 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s178 : valid (DivisorExclusions.keep [19]) 27 ⟨0, [13183,8191,2143,991,313], 65, 13183⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s179 : valid (DivisorExclusions.keep [19]) 28 ⟨0, [8191,2143,991,313,103], 58, 8191⟩ = true := by
  exact join_segment [⟨0, [13183,8191,2143,991,313], 65, 13183⟩]
    (all_cons_true s178 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s180 : valid (DivisorExclusions.keep [19]) 29 ⟨0, [2143,991,313,103], 45, 2143⟩ = true := by
  exact join_segment [⟨0, [8191,2143,991,313,103], 58, 8191⟩]
    (all_cons_true s179 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s181 : valid (DivisorExclusions.keep [19]) 30 ⟨0, [991,313,103,67], 40, 991⟩ = true := by
  exact join_segment [⟨0, [2503,991,103,67], 43, 2503⟩, ⟨0, [2143,991,313,103], 45, 2143⟩]
    (all_cons_true s177 (all_cons_true s180 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s182 : valid (DivisorExclusions.keep [19]) 31 ⟨0, [313,103,67,31], 35, 313⟩ = true := by
  exact join_segment [⟨0, [823,313,67,31], 38, 823⟩, ⟨0, [991,313,103,67], 40, 991⟩]
    (all_cons_true s161 (all_cons_true s181 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s183 : valid (DivisorExclusions.keep [19]) 32 ⟨0, [157,103,67,31], 34, 157⟩ = true := by
  exact join_segment [⟨0, [313,103,67,31], 35, 313⟩]
    (all_cons_true s182 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s184 : valid (DivisorExclusions.keep [19]) 18 ⟨0, [67108351,33548287,8123383,1048573,110281,631,127], 136, 67108351⟩ = true := by decide +kernel

end RequireNineteen
