import HotMain0043
import HotMain0068
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s3284 : ShapeChecker.valid (HotList128.window) (fun _ => true) 35 ⟨2, [61,19,13], 26, 61⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [71,61,19,13], 29, 71⟩, ⟨2, [103,61,19], 29, 103⟩]
    (all_cons_true s3281 (all_cons_true s3283 rfl)) (by decide +kernel)

theorem s3302 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [40063,13183,8191,61,17], 61, 40063⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,40063,13183,8191,61,17], 78, 131071⟩]
    (all_cons_true s3301 rfl) (by decide +kernel)

theorem s3324 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [8191,1951,823,127,79,17], 60, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [15607,8191,823,127,79,17], 63, 15607⟩, ⟨0, [16381,1951,823,127,79,17], 61, 16381⟩]
    (all_cons_true s3318 (all_cons_true s3323 rfl)) (by decide +kernel)

theorem s3334 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [8191,2503,1663,1087,127,61], 67, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,8191,2503,1663,1087,127,61], 84, 131071⟩]
    (all_cons_true s3333 rfl) (by decide +kernel)

theorem s3360 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [8191,2503,991,103,67], 56, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16381,2503,991,103,67], 57, 16381⟩]
    (all_cons_true s3359 rfl) (by decide +kernel)

theorem s3370 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [131071,110281,16381,7933,631,127], 86, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,131071,110281,16381,7933,631,127], 105, 524287⟩]
    (all_cons_true s3369 rfl) (by decide +kernel)

theorem s3400 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [487,223,127,73,17], 43, 487⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,487,223,127,73,17], 56, 8191⟩]
    (all_cons_true s3399 rfl) (by decide +kernel)

theorem s3408 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [1951,1783,1087,127,73], 54, 1951⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,1951,1783,1087,127,73], 67, 8191⟩]
    (all_cons_true s3407 rfl) (by decide +kernel)

theorem s3417 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [1951,541,127,73,7], 45, 1951⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [3583,1951,541,127,73], 54, 3583⟩]
    (all_cons_true s3416 rfl) (by decide +kernel)

end SevenSegments
