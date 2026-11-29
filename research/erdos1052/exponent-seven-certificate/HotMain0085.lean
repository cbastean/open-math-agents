import HotMain0020
import HotMain0026
import HotMain0027
import HotMain0039
import HotMain0040
import HotMain0043
import HotMain0051
import HotMain0060
import HotMain0061
import HotMain0066
import HotMain0068
import HotMain0071
import HotMain0072
import HotMain0080
import HotMain0082
import HotMain0083
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s2450 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨1, [487,151,127,47,13], 43, 487⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6143,487,151,127,47,13], 54, 6143⟩, ⟨1, [4831,487,127,47,13], 48, 4831⟩, ⟨0, [7247,487,127,47,13], 47, 7247⟩, ⟨1, [8191,487,151,127,47,13], 56, 8191⟩, ⟨0, [5843,151,127,47,13], 45, 5843⟩, ⟨1, [3301,487,151,47], 44, 3301⟩]
    (all_cons_true s2402 (all_cons_true s2422 (all_cons_true s2441 (all_cons_true s2445 (all_cons_true s2448 (all_cons_true s2449 rfl)))))) (by decide +kernel)

theorem s2469 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [4831,563,127,61,13], 47, 4831⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,4831,563,127,61,13], 60, 8191⟩, ⟨0, [6343,4831,563,127], 50, 6343⟩]
    (all_cons_true s2466 (all_cons_true s2468 rfl)) (by decide +kernel)

theorem s2509 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [1663,1523,151,61,47], 49, 1663⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1951,1663,1523,151,47], 54, 1951⟩]
    (all_cons_true s2508 rfl) (by decide +kernel)

theorem s2587 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [1048573,1048447,131071,19423,1663,751,191,127,61], 121, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1270531,1048573,1048447,131071,19423,751,127,61], 123, 1270531⟩]
    (all_cons_true s2586 rfl) (by decide +kernel)

theorem s2671 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [19423,15607,8191,751,191,127,13], 78, 19423⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [39727,19423,15607,8191,751,127], 82, 39727⟩, ⟨0, [131071,19423,15607,8191,751,191,127,13], 95, 131071⟩]
    (all_cons_true s2668 (all_cons_true s2670 rfl)) (by decide +kernel)

theorem s2714 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [487,191,127,47,19,13], 46, 487⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [751,487,191,127,19,13], 50, 751⟩, ⟨0, [607,487,191,127,47,13], 51, 607⟩]
    (all_cons_true s2702 (all_cons_true s2713 rfl)) (by decide +kernel)

theorem s2754 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [12241,751,607,487,127,13], 61, 12241⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [15583,12241,751,607,127,13], 66, 15583⟩]
    (all_cons_true s2753 rfl) (by decide +kernel)

theorem s2844 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [24481,15607,8191,1663,1213,751,127], 88, 24481⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,24481,15607,8191,1663,1213,751,127], 105, 131071⟩, ⟨0, [262111,24481,15607,1663,1213,751,127], 93, 262111⟩]
    (all_cons_true s2837 (all_cons_true s2843 rfl)) (by decide +kernel)

theorem s2893 : ShapeChecker.valid (HotList128.window) (fun _ => true) 32 ⟨0, [227,127,61,47,13], 39, 227⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [487,227,127,47,13], 42, 487⟩]
    (all_cons_true s2892 rfl) (by decide +kernel)

theorem s2947 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [19423,12241,8191,6007,103,61], 75, 19423⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,19423,12241,8191,6007,103,61], 92, 131071⟩, ⟨0, [97927,19423,8191,6007,103,61], 78, 97927⟩, ⟨0, [155383,12241,8191,6007,103,61], 78, 155383⟩]
    (all_cons_true s2934 (all_cons_true s2940 (all_cons_true s2946 rfl))) (by decide +kernel)

theorem s2985 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [15607,8191,6007,1531,607,103], 75, 15607⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [19423,15607,8191,6007,1531,103], 80, 19423⟩]
    (all_cons_true s2984 rfl) (by decide +kernel)

theorem s2997 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [16381,6007,1951,1531,607,103], 73, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [19423,16381,6007,1951,1531,103], 78, 19423⟩]
    (all_cons_true s2996 rfl) (by decide +kernel)

theorem s3100 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [3061,751,487,103,19], 50, 3061⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,3061,751,487,103,19], 63, 8191⟩]
    (all_cons_true s3099 rfl) (by decide +kernel)

theorem s3126 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [6007,3061,1951,823,19], 58, 6007⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6121,6007,1951,823,19], 59, 6121⟩]
    (all_cons_true s3125 rfl) (by decide +kernel)

theorem s3193 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨1, [4831,103,61,47], 41, 4831⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6143,4831,103,61,47], 52, 6143⟩, ⟨0, [4943,4831,61,47], 45, 4943⟩, ⟨1, [8191,4831,103,61,47], 54, 8191⟩]
    (all_cons_true s3173 (all_cons_true s3185 (all_cons_true s3192 rfl))) (by decide +kernel)

theorem s3217 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [751,227,103,61], 39, 751⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [907,751,103,61], 41, 907⟩, ⟨0, [823,751,227,61], 42, 823⟩]
    (all_cons_true s3215 (all_cons_true s3216 rfl)) (by decide +kernel)

theorem s3240 : ShapeChecker.valid (HotList128.window) (fun _ => true) 32 ⟨1, [487,103,47,19], 36, 487⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [607,487,103,47], 41, 607⟩, ⟨0, [563,487,103,19], 38, 563⟩]
    (all_cons_true s3238 (all_cons_true s3239 rfl)) (by decide +kernel)

theorem s3266 : ShapeChecker.valid (HotList128.window) (fun _ => true) 33 ⟨0, [113,61,47,13], 31, 113⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [127,113,61,47,13], 38, 127⟩]
    (all_cons_true s3265 rfl) (by decide +kernel)

theorem s3310 : ShapeChecker.valid (HotList128.window) (fun _ => true) 32 ⟨0, [157,103,61,17], 33, 157⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [313,103,61,17], 34, 313⟩, ⟨0, [487,157,103,17], 36, 487⟩]
    (all_cons_true s3307 (all_cons_true s3309 rfl)) (by decide +kernel)

theorem s3340 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [313,127,61,17,13], 38, 313⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1087,313,127,61,13], 44, 1087⟩, ⟨0, [487,313,127,17,13], 41, 487⟩]
    (all_cons_true s3338 (all_cons_true s3339 rfl)) (by decide +kernel)

theorem s3364 : ShapeChecker.valid (HotList128.window) (fun _ => true) 32 ⟨0, [157,103,67,31], 34, 157⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [313,103,67,31], 35, 313⟩]
    (all_cons_true s3363 rfl) (by decide +kernel)

theorem s3374 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [7933,823,631,127,67], 54, 7933⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,7933,823,631,127,67], 67, 8191⟩]
    (all_cons_true s3373 rfl) (by decide +kernel)

theorem s3425 : ShapeChecker.valid (HotList128.window) (fun _ => true) 32 ⟨0, [127,73,61,17,7], 35, 127⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [223,127,73,61,17], 40, 223⟩, ⟨0, [271,127,73,61,7], 39, 271⟩]
    (all_cons_true s3411 (all_cons_true s3424 rfl)) (by decide +kernel)

end SevenSegments
