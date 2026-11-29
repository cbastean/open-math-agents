import PartNineteen016

/-! Kernel replay of a bounded group of independent branches. -/
open FrontierChecker
namespace RequireNineteen
set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s137 : valid (DivisorExclusions.keep [19]) 34 ⟨0, [79,61,17,13], 29, 79⟩ = true := by
  exact join_segment [⟨0, [103,79,61,17], 32, 103⟩, ⟨0, [127,79,61,17,13], 36, 127⟩]
    (all_cons_true s100 (all_cons_true s136 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s138 : valid (DivisorExclusions.keep [19]) 33 ⟨0, [79,67,61,13], 31, 79⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s139 : valid (DivisorExclusions.keep [19]) 34 ⟨0, [67,61,13,5], 27, 67⟩ = true := by
  exact join_segment [⟨0, [79,67,61,13], 31, 79⟩]
    (all_cons_true s138 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s140 : valid (DivisorExclusions.keep [19]) 35 ⟨0, [61,17,13,5], 25, 61⟩ = true := by
  exact join_segment [⟨0, [79,61,17,13], 29, 79⟩, ⟨0, [67,61,13,5], 27, 67⟩]
    (all_cons_true s137 (all_cons_true s139 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s141 : valid (DivisorExclusions.keep [19]) 23 ⟨0, [4194271,524287,253951,160183,823,67], 101, 4194271⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s142 : valid (DivisorExclusions.keep [19]) 24 ⟨0, [524287,253951,160183,131071,823,67], 96, 524287⟩ = true := by
  exact join_segment [⟨0, [4194271,524287,253951,160183,823,67], 101, 4194271⟩]
    (all_cons_true s141 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s143 : valid (DivisorExclusions.keep [19]) 25 ⟨0, [253951,160183,131071,823,67], 77, 253951⟩ = true := by
  exact join_segment [⟨0, [524287,253951,160183,131071,823,67], 96, 524287⟩]
    (all_cons_true s142 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s144 : valid (DivisorExclusions.keep [19]) 26 ⟨0, [160183,131071,823,67,31], 64, 160183⟩ = true := by
  exact join_segment [⟨0, [253951,160183,131071,823,67], 77, 253951⟩]
    (all_cons_true s143 rfl) (by decide +kernel)

end RequireNineteen
