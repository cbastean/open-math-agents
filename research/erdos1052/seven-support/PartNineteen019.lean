import PartNineteen018

/-! Kernel replay of a bounded group of independent branches. -/
open FrontierChecker
namespace RequireNineteen
set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s153 : valid (DivisorExclusions.keep [19]) 24 ⟨0, [524287,131071,41941,16381,3967,823], 96, 524287⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s154 : valid (DivisorExclusions.keep [19]) 25 ⟨0, [131071,41941,16381,3967,823], 77, 131071⟩ = true := by
  exact join_segment [⟨0, [524287,131071,41941,16381,3967,823], 96, 524287⟩]
    (all_cons_true s153 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s155 : valid (DivisorExclusions.keep [19]) 26 ⟨0, [41941,16381,3967,823], 60, 41941⟩ = true := by
  exact join_segment [⟨0, [131071,41941,16381,3967,823], 77, 131071⟩]
    (all_cons_true s154 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s156 : valid (DivisorExclusions.keep [19]) 25 ⟨0, [131071,40063,16381,3967,823,67], 83, 131071⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s157 : valid (DivisorExclusions.keep [19]) 26 ⟨0, [40063,16381,3967,823,67], 66, 40063⟩ = true := by
  exact join_segment [⟨0, [131071,40063,16381,3967,823,67], 83, 131071⟩]
    (all_cons_true s156 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s158 : valid (DivisorExclusions.keep [19]) 27 ⟨0, [16381,3967,823,313,67], 59, 16381⟩ = true := by
  exact join_segment [⟨0, [41941,16381,3967,823], 60, 41941⟩, ⟨0, [40063,16381,3967,823,67], 66, 40063⟩]
    (all_cons_true s155 (all_cons_true s157 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s159 : valid (DivisorExclusions.keep [19]) 28 ⟨0, [8191,3967,823,313,67], 58, 8191⟩ = true := by
  exact join_segment [⟨0, [16381,3967,823,313,67], 59, 16381⟩]
    (all_cons_true s158 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s160 : valid (DivisorExclusions.keep [19]) 29 ⟨0, [3967,823,313,67], 45, 3967⟩ = true := by
  exact join_segment [⟨0, [8191,3967,823,313,67], 58, 8191⟩]
    (all_cons_true s159 rfl) (by decide +kernel)

end RequireNineteen
