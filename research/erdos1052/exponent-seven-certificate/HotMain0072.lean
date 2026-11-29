import HotMain0021
import HotMain0022
import HotMain0023
import HotMain0025
import HotMain0041
import HotMain0042
import HotMain0051
import HotMain0052
import HotMain0053
import HotMain0061
import HotMain0062
import HotMain0066
import HotMain0067
import HotMain0068
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s2505 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [8191,6091,4831,1951,1663,47], 74, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [9661,8191,6091,1951,1663,47], 75, 9661⟩]
    (all_cons_true s2504 rfl) (by decide +kernel)

theorem s2544 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [524287,388111,131071,19423,8191,1663,751,61], 117, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,524287,388111,131071,19423,1663,751,61], 124, 1048447⟩, ⟨0, [1048573,388111,131071,19423,8191,1663,751,61], 118, 1048573⟩, ⟨0, [3104887,524287,131071,19423,8191,1663,751,61], 120, 3104887⟩]
    (all_cons_true s2526 (all_cons_true s2536 (all_cons_true s2543 rfl))) (by decide +kernel)

theorem s2551 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [1048447,776221,131071,19423,1663,751,61], 106, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [2096893,776221,131071,19423,1663,751,61], 107, 2096893⟩]
    (all_cons_true s2550 rfl) (by decide +kernel)

theorem s2571 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [7995391,1048573,1048447,573763,131071,19423,1663,127], 140, 7995391⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [54493183,7995391,1048573,1048447,573763,131071,19423,127], 155, 54493183⟩, ⟨0, [64600897,7995391,1048573,1048447,573763,131071,127], 141, 64600897⟩, ⟨0, [67108351,7995391,1048573,1048447,573763,19423,1663,127], 149, 67108351⟩]
    (all_cons_true s2560 (all_cons_true s2565 (all_cons_true s2570 rfl))) (by decide +kernel)

theorem s2582 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [6152191,4194271,2096893,1270531,1048573,19423,127,61], 142, 6152191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [7995391,6152191,4194271,2096893,1270531,1048573,19423,127], 159, 7995391⟩]
    (all_cons_true s2581 rfl) (by decide +kernel)

theorem s2599 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [1048447,524287,499711,131071,19423,1663,751,191,127], 133, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [2096893,524287,499711,131071,19423,1663,751,191,127], 134, 2096893⟩, ⟨0, [1689607,1048447,524287,499711,131071,19423,751,191], 136, 1689607⟩, ⟨0, [1270531,1048447,524287,499711,131071,19423,751,127], 135, 1270531⟩]
    (all_cons_true s2596 (all_cons_true s2597 (all_cons_true s2598 rfl))) (by decide +kernel)

theorem s2624 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [388111,155383,8191,1663,751,61], 84, 388111⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,388111,155383,8191,1663,751,61], 103, 524287⟩]
    (all_cons_true s2623 rfl) (by decide +kernel)

theorem s2638 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [499711,388111,262111,19423,1663,751], 99, 499711⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524221,499711,388111,19423,1663,751], 100, 524221⟩]
    (all_cons_true s2637 rfl) (by decide +kernel)

theorem s2657 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [16381,1663,751,607,191,127,61], 73, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,16381,1663,751,607,191,127,61], 92, 524287⟩, ⟨0, [499711,16381,1663,751,607,191,127], 86, 499711⟩]
    (all_cons_true s2655 (all_cons_true s2656 rfl)) (by decide +kernel)

theorem s2665 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [524287,499423,131071,39727,19423,8191,751,127], 123, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,524287,499423,131071,39727,19423,751,127], 130, 1048447⟩]
    (all_cons_true s2664 rfl) (by decide +kernel)

theorem s2693 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [16381,6007,487,191,127,19,13], 67, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [50647,16381,6007,191,127,19], 70, 50647⟩]
    (all_cons_true s2692 rfl) (by decide +kernel)

theorem s2713 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [607,487,191,127,47,13], 51, 607⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [19423,487,191,127,47,13], 56, 19423⟩, ⟨0, [15583,607,191,127,47,13], 56, 15583⟩]
    (all_cons_true s2709 (all_cons_true s2712 rfl)) (by decide +kernel)

theorem s2745 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [524287,131071,19423,15583,12241,751,127,13], 107, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1566847,524287,131071,19423,15583,751,127,13], 114, 1566847⟩, ⟨0, [1994623,524287,131071,19423,12241,751,127,13], 114, 1994623⟩]
    (all_cons_true s2739 (all_cons_true s2744 rfl)) (by decide +kernel)

theorem s2766 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [6121,6007,607,487,127,13], 63, 6121⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [50647,6121,6007,607,127], 66, 50647⟩]
    (all_cons_true s2765 rfl) (by decide +kernel)

theorem s2774 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [19423,8191,6007,3301,1531,487], 80, 19423⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [26407,19423,8191,6007,1531,487], 83, 26407⟩]
    (all_cons_true s2773 rfl) (by decide +kernel)

theorem s2789 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [3301,1213,751,487,383], 58, 3301⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,3301,1213,751,487,383], 71, 8191⟩]
    (all_cons_true s2788 rfl) (by decide +kernel)

theorem s2814 : ShapeChecker.valid (HotList128.window) (fun _ => true) 16 ⟨0, [1048447,524287,499423,131071,24481,1663,1213,751,127], 136, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [2096893,524287,499423,131071,24481,1663,1213,751,127], 137, 2096893⟩, ⟨0, [4194271,1048447,524287,499423,24481,1663,1213,751,127], 141, 4194271⟩, ⟨0, [3405823,1048447,524287,499423,131071,24481,1213,751,127], 147, 3405823⟩, ⟨0, [1689607,1048447,524287,499423,131071,24481,1213,751], 139, 1689607⟩]
    (all_cons_true s2806 (all_cons_true s2810 (all_cons_true s2812 (all_cons_true s2813 rfl)))) (by decide +kernel)

theorem s2843 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [262111,24481,15607,1663,1213,751,127], 93, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [308101,262111,24481,15607,1663,751], 94, 308101⟩]
    (all_cons_true s2842 rfl) (by decide +kernel)

theorem s2859 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [12241,6007,1951,1663,1213,127], 74, 12241⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [15607,12241,6007,1663,1213,127], 77, 15607⟩]
    (all_cons_true s2858 rfl) (by decide +kernel)

theorem s2880 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [1123,607,487,127,13], 48, 1123⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1663,1123,607,487,127], 55, 1663⟩, ⟨0, [1213,1123,487,127,13], 49, 1213⟩]
    (all_cons_true s2877 (all_cons_true s2879 rfl)) (by decide +kernel)

theorem s2889 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [15583,907,751,127,13], 53, 15583⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [29023,15583,751,127,13], 58, 29023⟩]
    (all_cons_true s2888 rfl) (by decide +kernel)

theorem s2908 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [499711,155383,131071,12241,8191,6007,103], 108, 499711⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,499711,155383,131071,12241,8191,6007,103], 127, 524287⟩]
    (all_cons_true s2907 rfl) (by decide +kernel)

theorem s2920 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [524221,391711,131071,19423,6007,103,61], 103, 524221⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,524221,391711,131071,19423,6007,103,61], 122, 524287⟩]
    (all_cons_true s2919 rfl) (by decide +kernel)

theorem s2967 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [13183,12241,8191,751,607,61], 74, 13183⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16381,13183,12241,751,607,61], 75, 16381⟩]
    (all_cons_true s2966 rfl) (by decide +kernel)

theorem s2977 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [524287,499423,131071,19423,8191,6007,1531,103], 121, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,524287,499423,131071,19423,6007,1531,103], 128, 1048447⟩]
    (all_cons_true s2976 rfl) (by decide +kernel)

theorem s2993 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [524287,155383,131071,16381,6007,1951,1531,103], 117, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,155383,131071,16381,6007,1951,1531,103], 118, 1048573⟩]
    (all_cons_true s2992 rfl) (by decide +kernel)

theorem s3009 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [16381,6007,823,607,383,61], 69, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [98047,16381,6007,823,607,61], 77, 98047⟩]
    (all_cons_true s3008 rfl) (by decide +kernel)

theorem s3031 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [1951,1531,823,607,47], 55, 1951⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [3061,1951,823,607,47], 56, 3061⟩]
    (all_cons_true s3030 rfl) (by decide +kernel)

theorem s3070 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [13183,8191,1531,607,487,47], 70, 13183⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,13183,8191,1531,607,487,47], 87, 131071⟩]
    (all_cons_true s3069 rfl) (by decide +kernel)

theorem s3085 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [524287,131071,15583,8191,3061,751,103,19], 104, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,524287,131071,15583,3061,751,103,19], 111, 1048447⟩, ⟨0, [1001983,524287,131071,15583,8191,3061,751], 113, 1001983⟩, ⟨0, [618823,524287,131071,15583,8191,3061,19], 107, 618823⟩]
    (all_cons_true s3080 (all_cons_true s3083 (all_cons_true s3084 rfl))) (by decide +kernel)

theorem s3120 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [131071,16381,6121,6007,1951,823,19], 90, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,131071,16381,6121,6007,1951,823,19], 109, 524287⟩]
    (all_cons_true s3119 rfl) (by decide +kernel)

theorem s3132 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [12241,8191,1951,823,751,19], 70, 12241⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [15607,12241,8191,823,751,19], 73, 15607⟩]
    (all_cons_true s3131 rfl) (by decide +kernel)

theorem s3159 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [16381,6143,4831,103,61,47], 66, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,16381,6143,4831,103,61,47], 83, 131071⟩, ⟨0, [154591,16381,6143,103,61,47], 71, 154591⟩]
    (all_cons_true s3154 (all_cons_true s3158 rfl)) (by decide +kernel)

theorem s3171 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [24571,8191,4831,103,61,47], 67, 24571⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,24571,8191,4831,103,61,47], 84, 131071⟩, ⟨0, [50263,24571,8191,4831,47], 70, 50263⟩, ⟨0, [154591,24571,8191,103,61,47], 72, 154591⟩]
    (all_cons_true s3167 (all_cons_true s3169 (all_cons_true s3170 rfl))) (by decide +kernel)

theorem s3182 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [131071,79087,8191,4831,61,47], 79, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [154591,131071,79087,8191,61,47], 84, 154591⟩]
    (all_cons_true s3181 rfl) (by decide +kernel)

theorem s3210 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [29023,8191,6007,103,61], 62, 29023⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,29023,8191,6007,103,61], 79, 131071⟩]
    (all_cons_true s3209 rfl) (by decide +kernel)

theorem s3225 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [607,191,103,61,47], 44, 607⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,607,191,103,61,47], 57, 8191⟩]
    (all_cons_true s3224 rfl) (by decide +kernel)

theorem s3233 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [6007,617,607,487], 49, 6007⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,6007,617,607,487], 62, 8191⟩]
    (all_cons_true s3232 rfl) (by decide +kernel)

theorem s3257 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [131071,28927,8191,127,61,47,13], 76, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [262111,131071,28927,127,61,47,13], 81, 262111⟩, ⟨0, [183487,131071,28927,8191,127,13], 82, 183487⟩]
    (all_cons_true s3252 (all_cons_true s3256 rfl)) (by decide +kernel)

theorem s3273 : ShapeChecker.valid (HotList128.window) (fun _ => true) 32 ⟨1, [151,127,103,47,31], 42, 151⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [191,151,127,103,47,31], 48, 191⟩]
    (all_cons_true s3272 rfl) (by decide +kernel)

end SevenSegments
