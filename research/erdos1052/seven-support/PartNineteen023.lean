import PartNineteen022

/-! Kernel replay of a bounded group of independent branches. -/
open FrontierChecker
namespace RequireNineteen
set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s185 : valid (DivisorExclusions.keep [19]) 19 ⟨0, [33548287,8123383,1048573,131071,110281,631,127], 127, 33548287⟩ = true := by
  exact join_segment [⟨0, [67108351,33548287,8123383,1048573,110281,631,127], 136, 67108351⟩]
    (all_cons_true s184 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s186 : valid (DivisorExclusions.keep [19]) 18 ⟨0, [67108351,56463871,8123383,1048573,16381,631,127], 134, 67108351⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s187 : valid (DivisorExclusions.keep [19]) 19 ⟨0, [56463871,8123383,1048573,131071,16381,631,127], 125, 56463871⟩ = true := by
  exact join_segment [⟨0, [67108351,56463871,8123383,1048573,16381,631,127], 134, 67108351⟩]
    (all_cons_true s186 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s188 : valid (DivisorExclusions.keep [19]) 20 ⟨0, [8123383,1048573,131071,110281,16381,631,127], 116, 8123383⟩ = true := by
  exact join_segment [⟨0, [33548287,8123383,1048573,131071,110281,631,127], 127, 33548287⟩, ⟨0, [56463871,8123383,1048573,131071,16381,631,127], 125, 56463871⟩]
    (all_cons_true s185 (all_cons_true s187 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s189 : valid (DivisorExclusions.keep [19]) 21 ⟨0, [1048573,1015423,131071,110281,16381,631,127], 113, 1048573⟩ = true := by
  exact join_segment [⟨0, [8123383,1048573,131071,110281,16381,631,127], 116, 8123383⟩]
    (all_cons_true s188 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s190 : valid (DivisorExclusions.keep [19]) 22 ⟨0, [1015423,524287,131071,110281,16381,631,127], 112, 1015423⟩ = true := by
  exact join_segment [⟨0, [1048573,1015423,131071,110281,16381,631,127], 113, 1048573⟩]
    (all_cons_true s189 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s191 : valid (DivisorExclusions.keep [19]) 22 ⟨0, [882247,524287,131071,16381,7933,631,127], 108, 882247⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s192 : valid (DivisorExclusions.keep [19]) 23 ⟨0, [524287,131071,110281,16381,7933,631,127], 105, 524287⟩ = true := by
  exact join_segment [⟨0, [1015423,524287,131071,110281,16381,631,127], 112, 1015423⟩, ⟨0, [882247,524287,131071,16381,7933,631,127], 108, 882247⟩]
    (all_cons_true s190 (all_cons_true s191 rfl)) (by decide +kernel)

end RequireNineteen
