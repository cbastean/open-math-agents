import PartNineteen023

/-! Kernel replay of a bounded group of independent branches. -/
open FrontierChecker
namespace RequireNineteen
set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s193 : valid (DivisorExclusions.keep [19]) 24 ⟨0, [131071,110281,16381,7933,631,127], 86, 131071⟩ = true := by
  exact join_segment [⟨0, [524287,131071,110281,16381,7933,631,127], 105, 524287⟩]
    (all_cons_true s192 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s194 : valid (DivisorExclusions.keep [19]) 25 ⟨0, [110281,16381,7933,631,127], 69, 110281⟩ = true := by
  exact join_segment [⟨0, [131071,110281,16381,7933,631,127], 86, 131071⟩]
    (all_cons_true s193 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s195 : valid (DivisorExclusions.keep [19]) 25 ⟨0, [131071,16381,7933,823,631,127,67], 85, 131071⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s196 : valid (DivisorExclusions.keep [19]) 26 ⟨0, [16381,7933,823,631,127,67], 68, 16381⟩ = true := by
  exact join_segment [⟨0, [110281,16381,7933,631,127], 69, 110281⟩, ⟨0, [131071,16381,7933,823,631,127,67], 85, 131071⟩]
    (all_cons_true s194 (all_cons_true s195 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s197 : valid (DivisorExclusions.keep [19]) 27 ⟨0, [8191,7933,823,631,127,67], 67, 8191⟩ = true := by
  exact join_segment [⟨0, [16381,7933,823,631,127,67], 68, 16381⟩]
    (all_cons_true s196 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s198 : valid (DivisorExclusions.keep [19]) 28 ⟨0, [7933,823,631,127,67], 54, 7933⟩ = true := by
  exact join_segment [⟨0, [8191,7933,823,631,127,67], 67, 8191⟩]
    (all_cons_true s197 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s199 : valid (DivisorExclusions.keep [19]) 29 ⟨0, [3967,823,631,127,67], 53, 3967⟩ = true := by
  exact join_segment [⟨0, [7933,823,631,127,67], 54, 7933⟩]
    (all_cons_true s198 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s200 : valid (DivisorExclusions.keep [19]) 30 ⟨0, [823,631,127,67,31], 46, 823⟩ = true := by
  exact join_segment [⟨0, [3967,823,631,127,67], 53, 3967⟩]
    (all_cons_true s199 rfl) (by decide +kernel)

end RequireNineteen
