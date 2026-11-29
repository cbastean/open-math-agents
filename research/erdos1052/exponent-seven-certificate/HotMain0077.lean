import HotMain0026
import HotMain0042
import HotMain0062
import HotMain0072
import HotMain0073
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s3213 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [8191,6007,907,103,61], 57, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [29023,8191,6007,103,61], 62, 29023⟩, ⟨0, [31231,8191,6007,907,103], 66, 31231⟩]
    (all_cons_true s3210 (all_cons_true s3212 rfl)) (by decide +kernel)

theorem s3227 : ShapeChecker.valid (HotList128.window) (fun _ => true) 32 ⟨0, [191,103,61,47,19], 39, 191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [607,191,103,61,47], 44, 607⟩, ⟨0, [823,191,61,47,19], 42, 823⟩]
    (all_cons_true s3225 (all_cons_true s3226 rfl)) (by decide +kernel)

theorem s3234 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [751,617,607,487], 46, 751⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6007,617,607,487], 49, 6007⟩]
    (all_cons_true s3233 rfl) (by decide +kernel)

theorem s3261 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [28927,8191,127,61,47,13], 59, 28927⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,28927,8191,127,61,47,13], 76, 131071⟩, ⟨0, [101503,28927,8191,127,47], 66, 101503⟩, ⟨0, [57853,8191,127,61,47,13], 60, 57853⟩, ⟨0, [262111,28927,127,61,47,13], 64, 262111⟩]
    (all_cons_true s3257 (all_cons_true s3258 (all_cons_true s3259 (all_cons_true s3260 rfl)))) (by decide +kernel)

theorem s3274 : ShapeChecker.valid (HotList128.window) (fun _ => true) 33 ⟨1, [127,103,47,31,19], 39, 127⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [151,127,103,47,31], 42, 151⟩]
    (all_cons_true s3273 rfl) (by decide +kernel)

theorem s3303 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [13183,8191,313,61,17], 54, 13183⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [40063,13183,8191,61,17], 61, 40063⟩]
    (all_cons_true s3302 rfl) (by decide +kernel)

theorem s3325 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [1951,823,127,79,17], 47, 1951⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,1951,823,127,79,17], 60, 8191⟩]
    (all_cons_true s3324 rfl) (by decide +kernel)

theorem s3335 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [2503,1663,1087,127,61], 54, 2503⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,2503,1663,1087,127,61], 67, 8191⟩]
    (all_cons_true s3334 rfl) (by decide +kernel)

theorem s3361 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [2503,991,103,67], 43, 2503⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,2503,991,103,67], 56, 8191⟩]
    (all_cons_true s3360 rfl) (by decide +kernel)

theorem s3371 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [110281,16381,7933,631,127], 69, 110281⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,110281,16381,7933,631,127], 86, 131071⟩]
    (all_cons_true s3370 rfl) (by decide +kernel)

theorem s3409 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [1783,1087,127,73,61], 49, 1783⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1951,1783,1087,127,73], 54, 1951⟩]
    (all_cons_true s3408 rfl) (by decide +kernel)

theorem s3423 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [541,127,73,61,7], 40, 541⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1951,541,127,73,7], 45, 1951⟩, ⟨0, [1021,541,127,61], 41, 1021⟩]
    (all_cons_true s3417 (all_cons_true s3422 rfl)) (by decide +kernel)

end SevenSegments
