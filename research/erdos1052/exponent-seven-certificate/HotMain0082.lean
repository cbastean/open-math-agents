import HotMain0019
import HotMain0023
import HotMain0027
import HotMain0041
import HotMain0043
import HotMain0050
import HotMain0051
import HotMain0052
import HotMain0053
import HotMain0059
import HotMain0066
import HotMain0067
import HotMain0068
import HotMain0076
import HotMain0079
import HotMain0080
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s1954 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [6121,6007,3967,1663,37], 62, 6121⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [7933,6121,6007,1663,37], 63, 7933⟩, ⟨0, [8191,6121,6007,3967,1663,37], 75, 8191⟩]
    (all_cons_true s1950 (all_cons_true s1953 rfl)) (by decide +kernel)

theorem s1998 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [1531,823,191,127,37,31], 54, 1531⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [3967,1531,823,191,127,37], 61, 3967⟩, ⟨0, [7873,1531,823,191,37], 55, 7873⟩, ⟨0, [8191,1531,823,191,127,37,31], 67, 8191⟩]
    (all_cons_true s1985 (all_cons_true s1994 (all_cons_true s1997 rfl))) (by decide +kernel)

theorem s2008 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [16381,7927,7621,1531,191,127], 74, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [48991,16381,7927,7621,191,127], 79, 48991⟩]
    (all_cons_true s2007 rfl) (by decide +kernel)

theorem s2098 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [499711,131071,115931,8191,1663,751,127], 102, 499711⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,499711,131071,115931,8191,1663,751,127], 121, 524287⟩]
    (all_cons_true s2097 rfl) (by decide +kernel)

theorem s2162 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [24571,4831,1663,751,127,61], 69, 24571⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [31231,24571,4831,1663,751,127], 78, 31231⟩]
    (all_cons_true s2161 rfl) (by decide +kernel)

theorem s2228 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [24571,8191,4831,1951,751,127,13], 80, 24571⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [154591,24571,8191,1951,751,127,13], 85, 154591⟩, ⟨0, [131071,24571,8191,4831,1951,751,127,13], 97, 131071⟩, ⟨0, [190753,24571,8191,4831,1951,13], 81, 190753⟩, ⟨0, [262111,24571,4831,1951,751,127,13], 85, 262111⟩]
    (all_cons_true s2215 (all_cons_true s2225 (all_cons_true s2226 (all_cons_true s2227 rfl)))) (by decide +kernel)

theorem s2241 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [131071,48767,8191,6007,4831,1951,13], 94, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [154591,131071,48767,8191,6007,1951,13], 99, 154591⟩]
    (all_cons_true s2240 rfl) (by decide +kernel)

theorem s2284 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [15607,8191,3301,751,151], 66, 15607⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [26407,15607,8191,751,151], 69, 26407⟩]
    (all_cons_true s2283 rfl) (by decide +kernel)

theorem s2304 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [8191,3623,1951,751,127,13], 65, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [15607,8191,3623,751,127,13], 68, 15607⟩]
    (all_cons_true s2303 rfl) (by decide +kernel)

theorem s2332 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [8191,6143,6007,4831,3301,61], 77, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [24571,8191,6007,4831,3301,61], 79, 24571⟩, ⟨0, [26407,8191,6143,6007,4831,61], 80, 26407⟩]
    (all_cons_true s2328 (all_cons_true s2331 rfl)) (by decide +kernel)

theorem s2347 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [52813,8191,1811,751,61], 64, 52813⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [115903,52813,8191,751,61], 70, 115903⟩]
    (all_cons_true s2346 rfl) (by decide +kernel)

theorem s2441 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [7247,487,127,47,13], 47, 7247⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,7247,487,127,47,13], 60, 8191⟩]
    (all_cons_true s2440 rfl) (by decide +kernel)

theorem s2466 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [8191,4831,563,127,61,13], 60, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [9007,8191,4831,127,61,13], 64, 9007⟩]
    (all_cons_true s2465 rfl) (by decide +kernel)

theorem s2508 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [1951,1663,1523,151,47], 54, 1951⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4831,1951,1663,1523,47], 59, 4831⟩]
    (all_cons_true s2507 rfl) (by decide +kernel)

theorem s2576 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [573763,524287,131071,19423,8191,1663,127,61], 115, 573763⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,573763,524287,131071,19423,1663,127,61], 122, 1048447⟩]
    (all_cons_true s2575 rfl) (by decide +kernel)

theorem s2586 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [1270531,1048573,1048447,131071,19423,751,127,61], 123, 1270531⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [2096893,1270531,1048573,131071,19423,751,127,61], 124, 2096893⟩]
    (all_cons_true s2585 rfl) (by decide +kernel)

theorem s2668 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [39727,19423,15607,8191,751,127], 82, 39727⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,39727,19423,15607,8191,751,127], 99, 131071⟩]
    (all_cons_true s2667 rfl) (by decide +kernel)

theorem s2702 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [751,487,191,127,19,13], 50, 751⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6007,487,191,127,19,13], 53, 6007⟩, ⟨0, [8191,751,487,191,127,19,13], 63, 8191⟩]
    (all_cons_true s2698 (all_cons_true s2701 rfl)) (by decide +kernel)

theorem s2753 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [15583,12241,751,607,127,13], 66, 15583⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [19423,15583,12241,751,127,13], 71, 19423⟩]
    (all_cons_true s2752 rfl) (by decide +kernel)

theorem s2782 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [3301,1531,751,607,487], 59, 3301⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6007,3301,1531,607,487], 62, 6007⟩]
    (all_cons_true s2781 rfl) (by decide +kernel)

theorem s2837 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [131071,24481,15607,8191,1663,1213,751,127], 105, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [499423,131071,24481,8191,1663,1213,751,127], 110, 499423⟩, ⟨0, [308101,131071,24481,15607,8191,1663,751], 106, 308101⟩, ⟨0, [524287,131071,24481,15607,8191,1663,1213,751,127], 124, 524287⟩]
    (all_cons_true s2822 (all_cons_true s2835 (all_cons_true s2836 rfl))) (by decide +kernel)

theorem s2883 : ShapeChecker.valid (HotList128.window) (fun _ => true) 32 ⟨0, [281,127,61,19,13], 38, 281⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [487,281,127,19,13], 41, 487⟩]
    (all_cons_true s2882 rfl) (by decide +kernel)

theorem s2892 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [487,227,127,47,13], 42, 487⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [751,487,227,127,13], 46, 751⟩]
    (all_cons_true s2891 rfl) (by decide +kernel)

theorem s2934 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [131071,19423,12241,8191,6007,103,61], 92, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [155383,131071,12241,8191,6007,103,61], 95, 155383⟩, ⟨0, [262111,131071,19423,12241,6007,103,61], 97, 262111⟩, ⟨0, [210943,131071,19423,12241,8191,6007,61], 103, 210943⟩, ⟨0, [391711,131071,19423,8191,6007,103,61], 97, 391711⟩]
    (all_cons_true s2914 (all_cons_true s2927 (all_cons_true s2931 (all_cons_true s2933 rfl)))) (by decide +kernel)

theorem s2970 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [6121,751,607,103,61], 53, 6121⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,6121,751,607,103,61], 66, 8191⟩]
    (all_cons_true s2969 rfl) (by decide +kernel)

theorem s2984 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [19423,15607,8191,6007,1531,103], 80, 19423⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,19423,15607,8191,6007,1531,103], 97, 131071⟩, ⟨0, [155383,15607,8191,6007,1531,103], 83, 155383⟩]
    (all_cons_true s2981 (all_cons_true s2983 rfl)) (by decide +kernel)

theorem s2996 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [19423,16381,6007,1951,1531,103], 78, 19423⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,19423,16381,6007,1951,1531,103], 95, 131071⟩]
    (all_cons_true s2995 rfl) (by decide +kernel)

theorem s3016 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [823,751,607,383,61], 52, 823⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6007,823,607,383,61], 55, 6007⟩]
    (all_cons_true s3015 rfl) (by decide +kernel)

theorem s3075 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [607,487,383,103,47], 48, 607⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1531,607,487,103,47], 50, 1531⟩]
    (all_cons_true s3074 rfl) (by decide +kernel)

theorem s3099 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [8191,3061,751,487,103,19], 63, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [15583,8191,3061,751,103,19], 68, 15583⟩, ⟨0, [16381,3061,751,487,103,19], 64, 16381⟩]
    (all_cons_true s3094 (all_cons_true s3098 rfl)) (by decide +kernel)

theorem s3125 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [6121,6007,1951,823,19], 59, 6121⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,6121,6007,1951,823,19], 72, 8191⟩]
    (all_cons_true s3124 rfl) (by decide +kernel)

theorem s3185 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [4943,4831,61,47], 45, 4943⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,4943,4831,61,47], 58, 8191⟩]
    (all_cons_true s3184 rfl) (by decide +kernel)

theorem s3215 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [907,751,103,61], 41, 907⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6007,907,103,61], 44, 6007⟩]
    (all_cons_true s3214 rfl) (by decide +kernel)

theorem s3238 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨1, [607,487,103,47], 41, 607⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [617,607,487,47], 42, 617⟩, ⟨1, [751,607,487,103], 45, 751⟩]
    (all_cons_true s3235 (all_cons_true s3237 rfl)) (by decide +kernel)

theorem s3265 : ShapeChecker.valid (HotList128.window) (fun _ => true) 32 ⟨0, [127,113,61,47,13], 38, 127⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,127,113,61,47,13], 51, 8191⟩]
    (all_cons_true s3264 rfl) (by decide +kernel)

theorem s3307 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [313,103,61,17], 34, 313⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,313,103,61,17], 47, 8191⟩]
    (all_cons_true s3306 rfl) (by decide +kernel)

theorem s3327 : ShapeChecker.valid (HotList128.window) (fun _ => true) 32 ⟨0, [127,103,79,61,17], 39, 127⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [823,127,79,61,17], 42, 823⟩]
    (all_cons_true s3326 rfl) (by decide +kernel)

theorem s3338 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [1087,313,127,61,13], 44, 1087⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1663,1087,313,127,61], 51, 1663⟩, ⟨0, [1951,1087,313,127,13], 49, 1951⟩]
    (all_cons_true s3336 (all_cons_true s3337 rfl)) (by decide +kernel)

theorem s3363 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [313,103,67,31], 35, 313⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [823,313,67,31], 38, 823⟩, ⟨0, [991,313,103,67], 40, 991⟩]
    (all_cons_true s3354 (all_cons_true s3362 rfl)) (by decide +kernel)

theorem s3373 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [8191,7933,823,631,127,67], 67, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16381,7933,823,631,127,67], 68, 16381⟩]
    (all_cons_true s3372 rfl) (by decide +kernel)

end SevenSegments
