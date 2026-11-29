import PartNineteen019

/-! Kernel replay of a bounded group of independent branches. -/
open FrontierChecker
namespace RequireNineteen
set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s161 : valid (DivisorExclusions.keep [19]) 30 ⟨0, [823,313,67,31], 38, 823⟩ = true := by
  exact join_segment [⟨0, [2503,823,67,31], 41, 2503⟩, ⟨0, [3967,823,313,67], 45, 3967⟩]
    (all_cons_true s152 (all_cons_true s160 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s162 : valid (DivisorExclusions.keep [19]) 21 ⟨0, [2029567,524287,274423,131071,20023,16381,103], 119, 2029567⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s163 : valid (DivisorExclusions.keep [19]) 21 ⟨0, [2195383,524287,131071,20023,16381,991,103], 111, 2195383⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s164 : valid (DivisorExclusions.keep [19]) 22 ⟨0, [524287,274423,131071,20023,16381,991,103], 108, 524287⟩ = true := by
  exact join_segment [⟨0, [2029567,524287,274423,131071,20023,16381,103], 119, 2029567⟩, ⟨0, [2195383,524287,131071,20023,16381,991,103], 111, 2195383⟩]
    (all_cons_true s162 (all_cons_true s163 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s165 : valid (DivisorExclusions.keep [19]) 23 ⟨0, [274423,131071,20023,16381,991,103], 89, 274423⟩ = true := by
  exact join_segment [⟨0, [524287,274423,131071,20023,16381,991,103], 108, 524287⟩]
    (all_cons_true s164 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s166 : valid (DivisorExclusions.keep [19]) 24 ⟨0, [131071,34303,20023,16381,991,103], 86, 131071⟩ = true := by
  exact join_segment [⟨0, [274423,131071,20023,16381,991,103], 89, 274423⟩]
    (all_cons_true s165 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s167 : valid (DivisorExclusions.keep [19]) 24 ⟨0, [160183,34303,16381,991,103], 72, 160183⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s168 : valid (DivisorExclusions.keep [19]) 25 ⟨0, [34303,20023,16381,991,103], 69, 34303⟩ = true := by
  exact join_segment [⟨0, [131071,34303,20023,16381,991,103], 86, 131071⟩, ⟨0, [160183,34303,16381,991,103], 72, 160183⟩]
    (all_cons_true s166 (all_cons_true s167 rfl)) (by decide +kernel)

end RequireNineteen
