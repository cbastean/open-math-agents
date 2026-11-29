import DivisorExclusions
import Segments

/-! Kernel replay of a bounded group of independent branches. -/
open FrontierChecker
namespace RequireNineteen
set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s1 : valid (DivisorExclusions.keep [19]) 22 ⟨0, [16777183,4194271,524221,40063,13183,61,17], 113, 16777183⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s2 : valid (DivisorExclusions.keep [19]) 23 ⟨0, [4194271,524287,524221,40063,13183,61,17], 108, 4194271⟩ = true := by
  exact join_segment [⟨0, [16777183,4194271,524221,40063,13183,61,17], 113, 16777183⟩]
    (all_cons_true s1 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s3 : valid (DivisorExclusions.keep [19]) 22 ⟨0, [7995391,5128063,524287,524221,131071,13183,17], 127, 7995391⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s4 : valid (DivisorExclusions.keep [19]) 23 ⟨0, [5128063,524287,524221,131071,13183,61,17], 110, 5128063⟩ = true := by
  exact join_segment [⟨0, [7995391,5128063,524287,524221,131071,13183,17], 127, 7995391⟩]
    (all_cons_true s3 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s5 : valid (DivisorExclusions.keep [19]) 23 ⟨0, [7995391,524287,524221,131071,40063,13183,17], 120, 7995391⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s6 : valid (DivisorExclusions.keep [19]) 24 ⟨0, [524287,524221,131071,40063,13183,61,17], 103, 524287⟩ = true := by
  exact join_segment [⟨0, [4194271,524287,524221,40063,13183,61,17], 108, 4194271⟩, ⟨0, [5128063,524287,524221,131071,13183,61,17], 110, 5128063⟩, ⟨0, [7995391,524287,524221,131071,40063,13183,17], 120, 7995391⟩]
    (all_cons_true s2 (all_cons_true s4 (all_cons_true s5 rfl))) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s7 : valid (DivisorExclusions.keep [19]) 24 ⟨0, [1114111,524221,131071,40063,13183,61], 100, 1114111⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s8 : valid (DivisorExclusions.keep [19]) 25 ⟨0, [524221,131071,40063,13183,61,17], 84, 524221⟩ = true := by
  exact join_segment [⟨0, [524287,524221,131071,40063,13183,61,17], 103, 524287⟩, ⟨0, [1114111,524221,131071,40063,13183,61], 100, 1114111⟩]
    (all_cons_true s6 (all_cons_true s7 rfl)) (by decide +kernel)

end RequireNineteen
