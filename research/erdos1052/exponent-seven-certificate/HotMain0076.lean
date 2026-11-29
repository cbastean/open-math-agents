import HotMain0019
import HotMain0020
import HotMain0024
import HotMain0025
import HotMain0038
import HotMain0039
import HotMain0040
import HotMain0041
import HotMain0042
import HotMain0051
import HotMain0052
import HotMain0053
import HotMain0060
import HotMain0061
import HotMain0067
import HotMain0071
import HotMain0072
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s2239 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [249727,154591,131071,48767,8191,6007,13], 106, 249727⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [262111,249727,154591,131071,48767,6007,13], 111, 262111⟩]
    (all_cons_true s2238 rfl) (by decide +kernel)

theorem s2282 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [131071,26407,15607,8191,751,151], 86, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [262111,131071,26407,15607,751,151], 91, 262111⟩, ⟨1, [499423,131071,26407,8191,751,151], 91, 499423⟩, ⟨0, [288383,131071,26407,15607,8191,151], 93, 288383⟩, ⟨0, [196583,131071,26407,15607,751,151], 89, 196583⟩]
    (all_cons_true s2272 (all_cons_true s2278 (all_cons_true s2280 (all_cons_true s2281 rfl)))) (by decide +kernel)

theorem s2302 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [16381,15607,3623,751,127,13], 69, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,16381,15607,3623,751,127,13], 86, 131071⟩]
    (all_cons_true s2301 rfl) (by decide +kernel)

theorem s2325 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [26407,24571,8191,6007,4831,61], 82, 26407⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,26407,24571,8191,6007,4831,61], 99, 131071⟩, ⟨0, [154591,26407,24571,8191,6007,61], 87, 154591⟩]
    (all_cons_true s2321 (all_cons_true s2324 rfl)) (by decide +kernel)

theorem s2345 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [131071,115903,52813,8191,751,61], 87, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [499711,131071,115903,52813,8191,751], 100, 499711⟩]
    (all_cons_true s2344 rfl) (by decide +kernel)

theorem s2359 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [6007,1811,127,61,13], 49, 6007⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [7243,6007,127,61,13], 51, 7243⟩]
    (all_cons_true s2358 rfl) (by decide +kernel)

theorem s2369 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [4831,1523,751,61,13], 51, 4831⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,4831,1523,751,61,13], 64, 8191⟩, ⟨0, [6091,4831,751,61,13], 53, 6091⟩]
    (all_cons_true s2366 (all_cons_true s2368 rfl)) (by decide +kernel)

theorem s2436 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [15583,8191,7247,127,47,13], 65, 15583⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,15583,8191,7247,127,47,13], 82, 131071⟩, ⟨0, [262111,15583,7247,127,47,13], 70, 262111⟩]
    (all_cons_true s2434 (all_cons_true s2435 rfl)) (by decide +kernel)

theorem s2464 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [9661,9007,8191,127,61,13], 65, 9661⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [18013,9661,8191,127,61,13], 66, 18013⟩]
    (all_cons_true s2463 rfl) (by decide +kernel)

theorem s2486 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [3301,563,151,61], 43, 3301⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,3301,563,151,61], 56, 8191⟩]
    (all_cons_true s2485 rfl) (by decide +kernel)

theorem s2506 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [6091,4831,1951,1663,47], 61, 6091⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,6091,4831,1951,1663,47], 74, 8191⟩]
    (all_cons_true s2505 rfl) (by decide +kernel)

theorem s2552 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [776221,131071,19423,8191,1663,751,61], 99, 776221⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,776221,131071,19423,1663,751,61], 106, 1048447⟩]
    (all_cons_true s2551 rfl) (by decide +kernel)

theorem s2572 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [1048573,1048447,573763,131071,19423,1663,127,61], 123, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [7995391,1048573,1048447,573763,131071,19423,1663,127], 140, 7995391⟩]
    (all_cons_true s2571 rfl) (by decide +kernel)

theorem s2583 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [4194271,2096893,1270531,1048573,19423,751,127,61], 129, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6152191,4194271,2096893,1270531,1048573,19423,127,61], 142, 6152191⟩]
    (all_cons_true s2582 rfl) (by decide +kernel)

theorem s2606 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [524287,499711,131071,19423,8191,1663,751,191,127], 126, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,524287,499711,131071,19423,1663,751,191,127], 133, 1048447⟩, ⟨0, [1048573,499711,131071,19423,8191,1663,751,191,127], 127, 1048573⟩, ⟨0, [573763,524287,499711,131071,19423,8191,1663,127], 128, 573763⟩]
    (all_cons_true s2599 (all_cons_true s2602 (all_cons_true s2605 rfl))) (by decide +kernel)

theorem s2632 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [155383,8191,1663,751,191,127,61], 80, 155383⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [388111,155383,8191,1663,751,61], 84, 388111⟩, ⟨0, [262111,155383,1663,751,191,127,61], 85, 262111⟩, ⟨0, [499711,155383,8191,1663,751,191,127], 93, 499711⟩]
    (all_cons_true s2624 (all_cons_true s2628 (all_cons_true s2631 rfl))) (by decide +kernel)

theorem s2639 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [388111,262111,19423,1663,751,61], 86, 388111⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [499711,388111,262111,19423,1663,751], 99, 499711⟩]
    (all_cons_true s2638 rfl) (by decide +kernel)

theorem s2666 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [499423,131071,39727,19423,8191,751,127], 104, 499423⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,499423,131071,39727,19423,8191,751,127], 123, 524287⟩]
    (all_cons_true s2665 rfl) (by decide +kernel)

theorem s2697 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [8191,6007,487,191,127,19,13], 66, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16381,6007,487,191,127,19,13], 67, 16381⟩, ⟨0, [15583,8191,6007,191,127,19,13], 71, 15583⟩]
    (all_cons_true s2693 (all_cons_true s2696 rfl)) (by decide +kernel)

theorem s2750 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [131071,19423,15583,12241,751,127,13], 88, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,131071,19423,15583,12241,751,127,13], 107, 524287⟩, ⟨0, [391711,131071,19423,15583,751,127,13], 93, 391711⟩]
    (all_cons_true s2745 (all_cons_true s2749 rfl)) (by decide +kernel)

theorem s2767 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [6007,3061,607,487,127,13], 62, 6007⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,6007,3061,607,487,127,13], 75, 8191⟩, ⟨0, [6121,6007,607,487,127,13], 63, 6121⟩]
    (all_cons_true s2760 (all_cons_true s2766 rfl)) (by decide +kernel)

theorem s2780 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [8191,6007,3301,1531,607,487], 75, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [19423,8191,6007,3301,1531,487], 80, 19423⟩, ⟨0, [15583,8191,6007,3301,1531,607], 80, 15583⟩, ⟨0, [16381,6007,3301,1531,607,487], 76, 16381⟩]
    (all_cons_true s2774 (all_cons_true s2777 (all_cons_true s2779 rfl))) (by decide +kernel)

theorem s2790 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [1213,751,487,383,127,13], 57, 1213⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [3301,1213,751,487,383], 58, 3301⟩]
    (all_cons_true s2789 rfl) (by decide +kernel)

theorem s2821 : ShapeChecker.valid (HotList128.window) (fun _ => true) 17 ⟨0, [524287,499423,131071,24481,8191,1663,1213,751,127], 129, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,524287,499423,131071,24481,1663,1213,751,127], 136, 1048447⟩, ⟨0, [1048573,499423,131071,24481,8191,1663,1213,751,127], 130, 1048573⟩]
    (all_cons_true s2814 (all_cons_true s2820 rfl)) (by decide +kernel)

theorem s2860 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [6121,6007,1951,1663,1213,127], 73, 6121⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [12241,6007,1951,1663,1213,127], 74, 12241⟩]
    (all_cons_true s2859 rfl) (by decide +kernel)

theorem s2881 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [607,487,281,127,13], 46, 607⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1123,607,487,127,13], 48, 1123⟩]
    (all_cons_true s2880 rfl) (by decide +kernel)

theorem s2890 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [907,751,487,127,13], 48, 907⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [15583,907,751,127,13], 53, 15583⟩]
    (all_cons_true s2889 rfl) (by decide +kernel)

theorem s2914 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [155383,131071,12241,8191,6007,103,61], 95, 155383⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [391711,155383,131071,8191,6007,103,61], 100, 391711⟩, ⟨0, [499711,155383,131071,12241,8191,6007,103], 108, 499711⟩, ⟨0, [524287,155383,131071,12241,8191,6007,103,61], 114, 524287⟩]
    (all_cons_true s2901 (all_cons_true s2908 (all_cons_true s2913 rfl))) (by decide +kernel)

theorem s2922 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [391711,262111,131071,19423,6007,103,61], 102, 391711⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524221,391711,131071,19423,6007,103,61], 103, 524221⟩, ⟨0, [524287,391711,262111,131071,19423,6007,103,61], 121, 524287⟩]
    (all_cons_true s2920 (all_cons_true s2921 rfl)) (by decide +kernel)

theorem s2968 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [12241,8191,751,607,103,61], 67, 12241⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [13183,12241,8191,751,607,61], 74, 13183⟩]
    (all_cons_true s2967 rfl) (by decide +kernel)

theorem s2978 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [499423,131071,19423,8191,6007,1531,103], 102, 499423⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,499423,131071,19423,8191,6007,1531,103], 121, 524287⟩]
    (all_cons_true s2977 rfl) (by decide +kernel)

theorem s2994 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [155383,131071,16381,6007,1951,1531,103], 98, 155383⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,155383,131071,16381,6007,1951,1531,103], 117, 524287⟩]
    (all_cons_true s2993 rfl) (by decide +kernel)

theorem s3014 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [8191,6007,823,607,383,61], 68, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16381,6007,823,607,383,61], 69, 16381⟩, ⟨0, [19423,8191,6007,823,383,61], 73, 19423⟩]
    (all_cons_true s3009 (all_cons_true s3013 rfl)) (by decide +kernel)

theorem s3032 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [1531,823,607,61,47], 50, 1531⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1951,1531,823,607,47], 55, 1951⟩]
    (all_cons_true s3031 rfl) (by decide +kernel)

theorem s3073 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [8191,1531,607,487,103,47], 63, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [15583,8191,1531,607,103,47], 68, 15583⟩, ⟨0, [19423,8191,1531,487,103,47], 68, 19423⟩, ⟨0, [13183,8191,1531,607,487,47], 70, 13183⟩, ⟨0, [16381,1531,607,487,103,47], 64, 16381⟩]
    (all_cons_true s3051 (all_cons_true s3062 (all_cons_true s3070 (all_cons_true s3072 rfl)))) (by decide +kernel)

theorem s3092 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [131071,15583,8191,3061,751,103,19], 85, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,131071,15583,8191,3061,751,103,19], 104, 524287⟩, ⟨0, [465271,131071,15583,8191,751,103], 88, 465271⟩, ⟨0, [456607,131071,15583,8191,3061,103], 90, 456607⟩, ⟨0, [262111,131071,15583,3061,751,103,19], 90, 262111⟩]
    (all_cons_true s3085 (all_cons_true s3088 (all_cons_true s3090 (all_cons_true s3091 rfl)))) (by decide +kernel)

theorem s3121 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [16381,6121,6007,1951,823,19], 73, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,16381,6121,6007,1951,823,19], 90, 131071⟩]
    (all_cons_true s3120 rfl) (by decide +kernel)

theorem s3133 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [8191,6121,1951,823,751,19], 69, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [12241,8191,1951,823,751,19], 70, 12241⟩]
    (all_cons_true s3132 rfl) (by decide +kernel)

theorem s3172 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [8191,6143,4831,103,61,47], 65, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16381,6143,4831,103,61,47], 66, 16381⟩, ⟨0, [24571,8191,4831,103,61,47], 67, 24571⟩]
    (all_cons_true s3159 (all_cons_true s3171 rfl)) (by decide +kernel)

theorem s3183 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [79087,8191,4831,61,47], 62, 79087⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,79087,8191,4831,61,47], 79, 131071⟩]
    (all_cons_true s3182 rfl) (by decide +kernel)

end SevenSegments
