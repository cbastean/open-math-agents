import HotMain0025
import HotMain0026
import HotMain0042
import HotMain0043
import HotMain0053
import HotMain0054
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s3113 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [1685503,524287,131071,16381,6121,6007,1951,19], 120, 1685503⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4194271,1685503,524287,16381,6121,6007,1951,19], 125, 4194271⟩, ⟨0, [3995647,1685503,524287,131071,16381,6121,6007,19], 131, 3995647⟩]
    (all_cons_true s3111 (all_cons_true s3112 rfl)) (by decide +kernel)

theorem s3118 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [1048573,131071,16381,6121,6007,1951,823,19], 110, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [67108351,1048573,16381,6121,6007,1951,823,19], 119, 67108351⟩]
    (all_cons_true s3117 rfl) (by decide +kernel)

theorem s3130 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [24481,15607,8191,823,751,19], 74, 24481⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [28537,24481,15607,8191,823], 75, 28537⟩]
    (all_cons_true s3129 rfl) (by decide +kernel)

theorem s3146 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [210943,131071,16381,6143,4831,61,47], 94, 210943⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,210943,131071,16381,6143,4831,61,47], 113, 524287⟩, ⟨0, [499711,210943,131071,16381,6143,4831,47], 107, 499711⟩]
    (all_cons_true s3144 (all_cons_true s3145 rfl)) (by decide +kernel)

theorem s3158 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [154591,16381,6143,103,61,47], 71, 154591⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [210943,154591,16381,6143,61,47], 82, 210943⟩]
    (all_cons_true s3157 rfl) (by decide +kernel)

theorem s3166 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [154591,131071,24571,8191,103,61,47], 89, 154591⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [183487,154591,131071,24571,8191,103], 95, 183487⟩, ⟨0, [210943,154591,131071,24571,8191,61,47], 100, 210943⟩, ⟨0, [262111,154591,131071,24571,103,61,47], 94, 262111⟩]
    (all_cons_true s3162 (all_cons_true s3164 (all_cons_true s3165 rfl))) (by decide +kernel)

theorem s3178 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [262111,154591,131071,79087,61,47], 89, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524221,154591,131071,79087,61,47], 90, 524221⟩, ⟨0, [499711,262111,154591,131071,79087,47], 102, 499711⟩]
    (all_cons_true s3176 (all_cons_true s3177 rfl)) (by decide +kernel)

theorem s3190 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [9661,8191,103,61,47], 55, 9661⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [13183,9661,8191,61,47], 62, 13183⟩, ⟨1, [16381,9661,103,61,47], 56, 16381⟩]
    (all_cons_true s3188 (all_cons_true s3189 rfl)) (by decide +kernel)

theorem s3204 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [262111,131071,29023,6007,103,61], 84, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524221,131071,29023,6007,103,61], 85, 524221⟩]
    (all_cons_true s3203 rfl) (by decide +kernel)

theorem s3208 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [210943,131071,29023,8191,6007,61], 90, 210943⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,210943,131071,29023,8191,6007,61], 109, 524287⟩]
    (all_cons_true s3207 rfl) (by decide +kernel)

theorem s3222 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [13183,8191,607,191,61,47], 64, 13183⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [19423,13183,8191,191,61,47], 69, 19423⟩]
    (all_cons_true s3221 rfl) (by decide +kernel)

theorem s3231 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [9871,8191,6007,607,487], 66, 9871⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [15583,9871,8191,6007,607], 71, 15583⟩]
    (all_cons_true s3230 rfl) (by decide +kernel)

theorem s3248 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [499711,262111,131071,28927,127,47,13], 94, 499711⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524221,499711,131071,28927,127,47,13], 95, 524221⟩]
    (all_cons_true s3247 rfl) (by decide +kernel)

theorem s3256 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [183487,131071,28927,8191,127,13], 82, 183487⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [366973,131071,28927,8191,127,13], 83, 366973⟩]
    (all_cons_true s3255 rfl) (by decide +kernel)

theorem s3271 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [751,191,151,127,103,31], 52, 751⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [823,751,191,151,127,31], 55, 823⟩]
    (all_cons_true s3270 rfl) (by decide +kernel)

theorem s3280 : ShapeChecker.valid (HotList128.window) (fun _ => true) 33 ⟨0, [103,71,61,19], 32, 103⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [127,103,71,61,19], 39, 127⟩]
    (all_cons_true s3279 rfl) (by decide +kernel)

theorem s3289 : ShapeChecker.valid (HotList128.window) (fun _ => true) 35 ⟨1, [47,37,13], 25, 47⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [73,47,13], 26, 73⟩]
    (all_cons_true s3288 rfl) (by decide +kernel)

theorem s3299 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [262111,131071,40063,13183,61,17], 83, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524221,131071,40063,13183,61,17], 84, 524221⟩, ⟨0, [524287,262111,131071,40063,13183,61,17], 102, 524287⟩, ⟨0, [499711,262111,131071,40063,13183,17], 96, 499711⟩]
    (all_cons_true s3294 (all_cons_true s3296 (all_cons_true s3298 rfl))) (by decide +kernel)

theorem s3315 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [131071,15607,8191,823,127,79,17], 80, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [262111,131071,15607,823,127,79,17], 85, 262111⟩, ⟨0, [499423,131071,8191,823,127,79,17], 85, 499423⟩]
    (all_cons_true s3313 (all_cons_true s3314 rfl)) (by decide +kernel)

theorem s3322 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [80263,16381,1951,823,17], 64, 80263⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,80263,16381,1951,823,17], 81, 131071⟩]
    (all_cons_true s3321 rfl) (by decide +kernel)

theorem s3332 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [262111,131071,2503,1663,1087,127,61], 89, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,262111,131071,2503,1663,1087,127,61], 108, 524287⟩]
    (all_cons_true s3331 rfl) (by decide +kernel)

theorem s3349 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [2503,823,67,31], 41, 2503⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [20023,823,67,31], 44, 20023⟩]
    (all_cons_true s3348 rfl) (by decide +kernel)

theorem s3353 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [3967,823,313,67], 45, 3967⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,3967,823,313,67], 58, 8191⟩]
    (all_cons_true s3352 rfl) (by decide +kernel)

theorem s3358 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [20023,16381,991,103,67], 60, 20023⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [34303,20023,16381,991,103], 69, 34303⟩]
    (all_cons_true s3357 rfl) (by decide +kernel)

theorem s3368 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [1015423,524287,131071,110281,16381,631,127], 112, 1015423⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,1015423,131071,110281,16381,631,127], 113, 1048573⟩]
    (all_cons_true s3367 rfl) (by decide +kernel)

theorem s3394 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [18541,8191,487,223,17], 57, 18541⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,18541,8191,487,223,17], 74, 131071⟩]
    (all_cons_true s3393 rfl) (by decide +kernel)

theorem s3404 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [9343,8191,1951,1783,1087,127], 74, 9343⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,9343,8191,1951,1783,1087,127], 91, 131071⟩]
    (all_cons_true s3403 rfl) (by decide +kernel)

theorem s3415 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [4327,3583,1951,127,73], 57, 4327⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,4327,3583,1951,127,73], 70, 8191⟩]
    (all_cons_true s3414 rfl) (by decide +kernel)

theorem s3422 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [1021,541,127,61], 41, 1021⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,1021,541,127,61], 54, 8191⟩]
    (all_cons_true s3421 rfl) (by decide +kernel)

theorem s3430 : ShapeChecker.valid (HotList128.window) (fun _ => true) 32 ⟨0, [127,67,61,37,7], 36, 127⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [223,127,67,61,37], 41, 223⟩]
    (all_cons_true s3429 rfl) (by decide +kernel)

end SevenSegments
