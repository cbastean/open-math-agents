import PartNineteen025

/-! Kernel replay of a bounded group of independent branches. -/
open FrontierChecker
namespace RequireNineteen
set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s209 : valid (DivisorExclusions.keep [19]) 29 ⟨0, [2143,991,631,127,103], 53, 2143⟩ = true := by
  exact join_segment [⟨0, [7927,2143,631,127,103], 56, 7927⟩]
    (all_cons_true s208 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s210 : valid (DivisorExclusions.keep [19]) 30 ⟨0, [991,631,127,103,67], 48, 991⟩ = true := by
  exact join_segment [⟨0, [2143,991,631,127,103], 53, 2143⟩]
    (all_cons_true s209 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s211 : valid (DivisorExclusions.keep [19]) 31 ⟨0, [631,127,103,67,31], 43, 631⟩ = true := by
  exact join_segment [⟨0, [823,631,127,67,31], 46, 823⟩, ⟨0, [991,631,127,103,67], 48, 991⟩]
    (all_cons_true s200 (all_cons_true s210 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s212 : valid (DivisorExclusions.keep [19]) 32 ⟨0, [127,103,79,67,31], 40, 127⟩ = true := by
  exact join_segment [⟨0, [631,127,103,67,31], 43, 631⟩]
    (all_cons_true s211 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s213 : valid (DivisorExclusions.keep [19]) 33 ⟨0, [103,79,67,31], 33, 103⟩ = true := by
  exact join_segment [⟨0, [157,103,67,31], 34, 157⟩, ⟨0, [127,103,79,67,31], 40, 127⟩]
    (all_cons_true s183 (all_cons_true s212 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s214 : valid (DivisorExclusions.keep [19]) 34 ⟨0, [79,67,31,13], 30, 79⟩ = true := by
  exact join_segment [⟨0, [103,79,67,31], 33, 103⟩]
    (all_cons_true s213 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s215 : valid (DivisorExclusions.keep [19]) 35 ⟨0, [67,31,13,5], 26, 67⟩ = true := by
  exact join_segment [⟨0, [79,67,31,13], 30, 79⟩]
    (all_cons_true s214 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s216 : valid (DivisorExclusions.keep [19]) 26 ⟨0, [2503,991,823,541,127], 56, 2503⟩ = true := by decide +kernel

end RequireNineteen
