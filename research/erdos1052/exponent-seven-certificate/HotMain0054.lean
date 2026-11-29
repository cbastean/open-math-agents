import HotMain0027
import HotMain0042
import HotMain0043
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s3221 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [19423,13183,8191,191,61,47], 69, 19423⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [31231,19423,13183,8191,191,47], 78, 31231⟩]
    (all_cons_true s3220 rfl) (by decide +kernel)

theorem s3230 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [15583,9871,8191,6007,607], 71, 15583⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [19423,15583,9871,8191,6007], 76, 19423⟩]
    (all_cons_true s3229 rfl) (by decide +kernel)

theorem s3243 : ShapeChecker.valid (HotList128.window) (fun _ => true) 32 ⟨0, [281,103,61,19], 34, 281⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [607,281,103,61], 39, 607⟩]
    (all_cons_true s3242 rfl) (by decide +kernel)

theorem s3247 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [524221,499711,131071,28927,127,47,13], 95, 524221⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,524221,499711,131071,28927,127,47,13], 114, 524287⟩]
    (all_cons_true s3246 rfl) (by decide +kernel)

theorem s3251 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [524221,131071,28927,127,61,47,13], 82, 524221⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,524221,131071,28927,127,61,47,13], 101, 524287⟩]
    (all_cons_true s3250 rfl) (by decide +kernel)

theorem s3255 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [366973,131071,28927,8191,127,13], 83, 366973⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,366973,131071,28927,8191,127,13], 102, 524287⟩]
    (all_cons_true s3254 rfl) (by decide +kernel)

theorem s3270 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [823,751,191,151,127,31], 55, 823⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [991,823,751,191,151,127], 60, 991⟩]
    (all_cons_true s3269 rfl) (by decide +kernel)

theorem s3279 : ShapeChecker.valid (HotList128.window) (fun _ => true) 32 ⟨0, [127,103,71,61,19], 39, 127⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [283,127,103,61,19], 41, 283⟩]
    (all_cons_true s3278 rfl) (by decide +kernel)

theorem s3288 : ShapeChecker.valid (HotList128.window) (fun _ => true) 34 ⟨1, [73,47,13], 26, 73⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [103,73,47], 29, 103⟩]
    (all_cons_true s3287 rfl) (by decide +kernel)

theorem s3294 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [524221,131071,40063,13183,61,17], 84, 524221⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,524221,131071,40063,13183,61,17], 103, 524287⟩]
    (all_cons_true s3293 rfl) (by decide +kernel)

theorem s3313 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [262111,131071,15607,823,127,79,17], 85, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [499423,262111,131071,823,127,79,17], 90, 499423⟩]
    (all_cons_true s3312 rfl) (by decide +kernel)

theorem s3321 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [131071,80263,16381,1951,823,17], 81, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,131071,80263,16381,1951,823,17], 100, 524287⟩]
    (all_cons_true s3320 rfl) (by decide +kernel)

theorem s3331 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [524287,262111,131071,2503,1663,1087,127,61], 108, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,262111,131071,2503,1663,1087,127,61], 109, 1048573⟩]
    (all_cons_true s3330 rfl) (by decide +kernel)

theorem s3348 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [20023,823,67,31], 44, 20023⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,20023,823,67,31], 61, 131071⟩, ⟨0, [110281,20023,31], 45, 110281⟩]
    (all_cons_true s3346 (all_cons_true s3347 rfl)) (by decide +kernel)

theorem s3352 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [8191,3967,823,313,67], 58, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16381,3967,823,313,67], 59, 16381⟩]
    (all_cons_true s3351 rfl) (by decide +kernel)

theorem s3357 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [34303,20023,16381,991,103], 69, 34303⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,34303,20023,16381,991,103], 86, 131071⟩]
    (all_cons_true s3356 rfl) (by decide +kernel)

theorem s3367 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [1048573,1015423,131071,110281,16381,631,127], 113, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8123383,1048573,131071,110281,16381,631,127], 116, 8123383⟩]
    (all_cons_true s3366 rfl) (by decide +kernel)

theorem s3379 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [991,631,127,103,67], 48, 991⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [2143,991,631,127,103], 53, 2143⟩]
    (all_cons_true s3378 rfl) (by decide +kernel)

theorem s3393 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [131071,18541,8191,487,223,17], 74, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [217201,131071,18541,8191,17], 75, 217201⟩, ⟨0, [262111,131071,18541,487,223,17], 79, 262111⟩]
    (all_cons_true s3390 (all_cons_true s3392 rfl)) (by decide +kernel)

theorem s3397 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [15583,8191,223,127,73,17], 61, 15583⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,15583,8191,223,127,73,17], 80, 524287⟩]
    (all_cons_true s3396 rfl) (by decide +kernel)

theorem s3403 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [131071,9343,8191,1951,1783,1087,127], 91, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [228223,131071,9343,8191,1951,1087,127], 98, 228223⟩]
    (all_cons_true s3402 rfl) (by decide +kernel)

theorem s3414 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [8191,4327,3583,1951,127,73], 70, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [28663,8191,4327,1951,127,73], 73, 28663⟩]
    (all_cons_true s3413 rfl) (by decide +kernel)

theorem s3421 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [8191,1021,541,127,61], 54, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16381,1021,541,127,61], 55, 16381⟩, ⟨0, [15493,8191,1021,541], 55, 15493⟩]
    (all_cons_true s3419 (all_cons_true s3420 rfl)) (by decide +kernel)

theorem s3429 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [223,127,67,61,37], 41, 223⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1783,127,67,61,37], 44, 1783⟩]
    (all_cons_true s3428 rfl) (by decide +kernel)

end SevenSegments
