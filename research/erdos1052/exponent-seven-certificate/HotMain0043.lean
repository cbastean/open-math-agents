import HotMain0026
import HotMain0027
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s3237 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨1, [751,607,487,103], 45, 751⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [823,751,607,487], 48, 823⟩]
    (all_cons_true s3236 rfl) (by decide +kernel)

theorem s3242 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [607,281,103,61], 39, 607⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [823,607,281,61], 42, 823⟩]
    (all_cons_true s3241 rfl) (by decide +kernel)

theorem s3246 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [524287,524221,499711,131071,28927,127,47,13], 114, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [925663,524287,524221,499711,131071,127,47,13], 119, 925663⟩]
    (all_cons_true s3245 rfl) (by decide +kernel)

theorem s3250 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [524287,524221,131071,28927,127,61,47,13], 101, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [625663,524287,524221,131071,28927,127,61], 111, 625663⟩]
    (all_cons_true s3249 rfl) (by decide +kernel)

theorem s3254 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [524287,366973,131071,28927,8191,127,13], 102, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,524287,366973,131071,28927,127,13], 109, 1048447⟩]
    (all_cons_true s3253 rfl) (by decide +kernel)

theorem s3263 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [31231,8191,127,113,47,13], 60, 31231⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,31231,8191,127,113,47,13], 77, 131071⟩]
    (all_cons_true s3262 rfl) (by decide +kernel)

theorem s3269 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [991,823,751,191,151,127], 60, 991⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,991,823,751,191,151,127], 73, 8191⟩]
    (all_cons_true s3268 rfl) (by decide +kernel)

theorem s3278 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [283,127,103,61,19], 41, 283⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [607,283,127,103,61], 46, 607⟩]
    (all_cons_true s3277 rfl) (by decide +kernel)

theorem s3283 : ShapeChecker.valid (HotList128.window) (fun _ => true) 34 ⟨2, [103,61,19], 29, 103⟩ = true := by
  exact ShapeChecker.join_segment [⟨2, [127,103,61,19], 36, 127⟩]
    (all_cons_true s3282 rfl) (by decide +kernel)

theorem s3287 : ShapeChecker.valid (HotList128.window) (fun _ => true) 33 ⟨1, [103,73,47], 29, 103⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [127,103,73,47], 36, 127⟩]
    (all_cons_true s3286 rfl) (by decide +kernel)

theorem s3293 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [524287,524221,131071,40063,13183,61,17], 103, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4194271,524287,524221,40063,13183,61,17], 108, 4194271⟩]
    (all_cons_true s3292 rfl) (by decide +kernel)

theorem s3296 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [524287,262111,131071,40063,13183,61,17], 102, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1114111,524287,262111,131071,40063,13183,61], 118, 1114111⟩]
    (all_cons_true s3295 rfl) (by decide +kernel)

theorem s3298 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [499711,262111,131071,40063,13183,17], 96, 499711⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,499711,262111,131071,40063,13183,17], 115, 524287⟩]
    (all_cons_true s3297 rfl) (by decide +kernel)

theorem s3305 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [16381,313,103,61,17], 48, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [40063,16381,103,61,17], 55, 40063⟩]
    (all_cons_true s3304 rfl) (by decide +kernel)

theorem s3309 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [487,157,103,17], 36, 487⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [823,487,157,17], 39, 823⟩]
    (all_cons_true s3308 rfl) (by decide +kernel)

theorem s3312 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [499423,262111,131071,823,127,79,17], 90, 499423⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524221,499423,131071,823,127,79,17], 91, 524221⟩]
    (all_cons_true s3311 rfl) (by decide +kernel)

theorem s3317 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [80263,15607,8191,823,17], 66, 80263⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [262111,80263,15607,823,17], 71, 262111⟩]
    (all_cons_true s3316 rfl) (by decide +kernel)

theorem s3320 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [524287,131071,80263,16381,1951,823,17], 100, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,131071,80263,16381,1951,823,17], 101, 1048573⟩]
    (all_cons_true s3319 rfl) (by decide +kernel)

theorem s3330 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [1048573,262111,131071,2503,1663,1087,127,61], 109, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [3405823,1048573,262111,131071,2503,1087,127,61], 120, 3405823⟩]
    (all_cons_true s3329 rfl) (by decide +kernel)

theorem s3346 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [131071,20023,823,67,31], 61, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [160183,131071,823,67,31], 64, 160183⟩]
    (all_cons_true s3345 rfl) (by decide +kernel)

theorem s3351 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [16381,3967,823,313,67], 59, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [41941,16381,3967,823], 60, 41941⟩]
    (all_cons_true s3350 rfl) (by decide +kernel)

theorem s3356 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [131071,34303,20023,16381,991,103], 86, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [274423,131071,20023,16381,991,103], 89, 274423⟩]
    (all_cons_true s3355 rfl) (by decide +kernel)

theorem s3366 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [8123383,1048573,131071,110281,16381,631,127], 116, 8123383⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [33548287,8123383,1048573,131071,110281,631,127], 127, 33548287⟩]
    (all_cons_true s3365 rfl) (by decide +kernel)

theorem s3378 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [2143,991,631,127,103], 53, 2143⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [7927,2143,631,127,103], 56, 7927⟩]
    (all_cons_true s3377 rfl) (by decide +kernel)

theorem s3390 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [217201,131071,18541,8191,17], 75, 217201⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,217201,131071,18541,8191,17], 94, 524287⟩]
    (all_cons_true s3389 rfl) (by decide +kernel)

theorem s3392 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [262111,131071,18541,487,223,17], 79, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,262111,131071,18541,487,223,17], 98, 524287⟩]
    (all_cons_true s3391 rfl) (by decide +kernel)

theorem s3396 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [524287,15583,8191,223,127,73,17], 80, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,524287,15583,223,127,73,17], 87, 1048447⟩]
    (all_cons_true s3395 rfl) (by decide +kernel)

theorem s3402 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [228223,131071,9343,8191,1951,1087,127], 98, 228223⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [262111,228223,131071,9343,1951,1087,127], 103, 262111⟩]
    (all_cons_true s3401 rfl) (by decide +kernel)

theorem s3406 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [15607,8191,1783,1087,127,73], 70, 15607⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [18541,15607,8191,1783,1087], 71, 18541⟩]
    (all_cons_true s3405 rfl) (by decide +kernel)

theorem s3413 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [28663,8191,4327,1951,127,73], 73, 28663⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [262111,28663,4327,1951,127,73], 78, 262111⟩]
    (all_cons_true s3412 rfl) (by decide +kernel)

theorem s3419 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [16381,1021,541,127,61], 55, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [69247,16381,1021,127,61], 62, 69247⟩]
    (all_cons_true s3418 rfl) (by decide +kernel)

theorem s3428 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [1783,127,67,61,37], 44, 1783⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [2143,1783,127,61,37], 49, 2143⟩]
    (all_cons_true s3427 rfl) (by decide +kernel)

end SevenSegments
