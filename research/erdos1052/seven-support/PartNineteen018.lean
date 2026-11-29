import PartNineteen017

/-! Kernel replay of a bounded group of independent branches. -/
open FrontierChecker
namespace RequireNineteen
set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s145 : valid (DivisorExclusions.keep [19]) 27 ⟨0, [131071,20023,823,67,31], 61, 131071⟩ = true := by
  exact join_segment [⟨0, [160183,131071,823,67,31], 64, 160183⟩]
    (all_cons_true s144 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s146 : valid (DivisorExclusions.keep [19]) 24 ⟨0, [1048573,131071,110281,20023,31], 82, 1048573⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s147 : valid (DivisorExclusions.keep [19]) 25 ⟨0, [524287,131071,110281,20023,31], 81, 524287⟩ = true := by
  exact join_segment [⟨0, [1048573,131071,110281,20023,31], 82, 1048573⟩]
    (all_cons_true s146 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s148 : valid (DivisorExclusions.keep [19]) 26 ⟨0, [131071,110281,20023,31], 62, 131071⟩ = true := by
  exact join_segment [⟨0, [524287,131071,110281,20023,31], 81, 524287⟩]
    (all_cons_true s147 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s149 : valid (DivisorExclusions.keep [19]) 27 ⟨0, [110281,20023,31], 45, 110281⟩ = true := by
  exact join_segment [⟨0, [131071,110281,20023,31], 62, 131071⟩]
    (all_cons_true s148 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s150 : valid (DivisorExclusions.keep [19]) 27 ⟨0, [160183,823,67,31], 47, 160183⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s151 : valid (DivisorExclusions.keep [19]) 28 ⟨0, [20023,823,67,31], 44, 20023⟩ = true := by
  exact join_segment [⟨0, [131071,20023,823,67,31], 61, 131071⟩, ⟨0, [110281,20023,31], 45, 110281⟩, ⟨0, [160183,823,67,31], 47, 160183⟩]
    (all_cons_true s145 (all_cons_true s149 (all_cons_true s150 rfl))) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s152 : valid (DivisorExclusions.keep [19]) 29 ⟨0, [2503,823,67,31], 41, 2503⟩ = true := by
  exact join_segment [⟨0, [20023,823,67,31], 44, 20023⟩]
    (all_cons_true s151 rfl) (by decide +kernel)

end RequireNineteen
