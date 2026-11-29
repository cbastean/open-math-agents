import HotMain0025
import HotMain0026
import HotMain0027
import HotMain0043
import HotMain0053
import HotMain0054
import HotMain0062
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s3154 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [131071,16381,6143,4831,103,61,47], 83, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [210943,131071,16381,6143,4831,61,47], 94, 210943⟩, ⟨0, [154591,131071,16381,6143,103,61,47], 88, 154591⟩, ⟨0, [499711,131071,16381,6143,4831,103,47], 96, 499711⟩]
    (all_cons_true s3146 (all_cons_true s3152 (all_cons_true s3153 rfl))) (by decide +kernel)

theorem s3167 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [131071,24571,8191,4831,103,61,47], 84, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [154591,131071,24571,8191,103,61,47], 89, 154591⟩]
    (all_cons_true s3166 rfl) (by decide +kernel)

theorem s3181 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [154591,131071,79087,8191,61,47], 84, 154591⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [262111,154591,131071,79087,61,47], 89, 262111⟩, ⟨0, [499711,154591,131071,79087,8191,47], 97, 499711⟩, ⟨0, [183487,154591,131071,79087,8191], 90, 183487⟩]
    (all_cons_true s3178 (all_cons_true s3179 (all_cons_true s3180 rfl))) (by decide +kernel)

theorem s3192 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨1, [8191,4831,103,61,47], 54, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [9661,8191,103,61,47], 55, 9661⟩, ⟨1, [11467,8191,4831,103], 56, 11467⟩]
    (all_cons_true s3190 (all_cons_true s3191 rfl)) (by decide +kernel)

theorem s3209 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [131071,29023,8191,6007,103,61], 79, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [262111,131071,29023,6007,103,61], 84, 262111⟩, ⟨0, [210943,131071,29023,8191,6007,61], 90, 210943⟩]
    (all_cons_true s3204 (all_cons_true s3208 rfl)) (by decide +kernel)

theorem s3224 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [8191,607,191,103,61,47], 57, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [13183,8191,607,191,61,47], 64, 13183⟩, ⟨0, [11467,8191,607,191,103], 59, 11467⟩]
    (all_cons_true s3222 (all_cons_true s3223 rfl)) (by decide +kernel)

theorem s3232 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [8191,6007,617,607,487], 62, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [9871,8191,6007,607,487], 66, 9871⟩]
    (all_cons_true s3231 rfl) (by decide +kernel)

theorem s3252 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [262111,131071,28927,127,61,47,13], 81, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [499711,262111,131071,28927,127,47,13], 94, 499711⟩, ⟨0, [524221,131071,28927,127,61,47,13], 82, 524221⟩]
    (all_cons_true s3248 (all_cons_true s3251 rfl)) (by decide +kernel)

theorem s3272 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [191,151,127,103,47,31], 48, 191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [751,191,151,127,103,31], 52, 751⟩]
    (all_cons_true s3271 rfl) (by decide +kernel)

theorem s3281 : ShapeChecker.valid (HotList128.window) (fun _ => true) 34 ⟨0, [71,61,19,13], 29, 71⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [103,71,61,19], 32, 103⟩]
    (all_cons_true s3280 rfl) (by decide +kernel)

theorem s3290 : ShapeChecker.valid (HotList128.window) (fun _ => true) 36 ⟨2, [37,13], 21, 37⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [47,37,13], 25, 47⟩]
    (all_cons_true s3289 rfl) (by decide +kernel)

theorem s3301 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [131071,40063,13183,8191,61,17], 78, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [262111,131071,40063,13183,61,17], 83, 262111⟩, ⟨0, [499711,131071,40063,13183,8191,17], 91, 499711⟩]
    (all_cons_true s3299 (all_cons_true s3300 rfl)) (by decide +kernel)

theorem s3318 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [15607,8191,823,127,79,17], 63, 15607⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,15607,8191,823,127,79,17], 80, 131071⟩, ⟨0, [80263,15607,8191,823,17], 66, 80263⟩]
    (all_cons_true s3315 (all_cons_true s3317 rfl)) (by decide +kernel)

theorem s3323 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [16381,1951,823,127,79,17], 61, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [80263,16381,1951,823,17], 64, 80263⟩]
    (all_cons_true s3322 rfl) (by decide +kernel)

theorem s3333 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [131071,8191,2503,1663,1087,127,61], 84, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [262111,131071,2503,1663,1087,127,61], 89, 262111⟩]
    (all_cons_true s3332 rfl) (by decide +kernel)

theorem s3354 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [823,313,67,31], 38, 823⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [2503,823,67,31], 41, 2503⟩, ⟨0, [3967,823,313,67], 45, 3967⟩]
    (all_cons_true s3349 (all_cons_true s3353 rfl)) (by decide +kernel)

theorem s3359 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [16381,2503,991,103,67], 57, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [20023,16381,991,103,67], 60, 20023⟩]
    (all_cons_true s3358 rfl) (by decide +kernel)

theorem s3369 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [524287,131071,110281,16381,7933,631,127], 105, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1015423,524287,131071,110281,16381,631,127], 112, 1015423⟩]
    (all_cons_true s3368 rfl) (by decide +kernel)

theorem s3399 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [8191,487,223,127,73,17], 56, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [18541,8191,487,223,17], 57, 18541⟩, ⟨0, [15583,8191,223,127,73,17], 61, 15583⟩, ⟨0, [16381,487,223,127,73,17], 57, 16381⟩]
    (all_cons_true s3394 (all_cons_true s3397 (all_cons_true s3398 rfl))) (by decide +kernel)

theorem s3407 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [8191,1951,1783,1087,127,73], 67, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [9343,8191,1951,1783,1087,127], 74, 9343⟩, ⟨0, [15607,8191,1783,1087,127,73], 70, 15607⟩]
    (all_cons_true s3404 (all_cons_true s3406 rfl)) (by decide +kernel)

theorem s3416 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [3583,1951,541,127,73], 54, 3583⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4327,3583,1951,127,73], 57, 4327⟩]
    (all_cons_true s3415 rfl) (by decide +kernel)

theorem s3431 : ShapeChecker.valid (HotList128.window) (fun _ => true) 33 ⟨0, [67,61,37,7], 29, 67⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [127,67,61,37,7], 36, 127⟩]
    (all_cons_true s3430 rfl) (by decide +kernel)

end SevenSegments
