import HotMain0023
import HotMain0024
import HotMain0025
import HotMain0042
import HotMain0043
import HotMain0061
import HotMain0067
import HotMain0076
import HotMain0077
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s2667 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [131071,39727,19423,15607,8191,751,127], 99, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [499423,131071,39727,19423,8191,751,127], 104, 499423⟩]
    (all_cons_true s2666 rfl) (by decide +kernel)

theorem s2698 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [6007,487,191,127,19,13], 53, 6007⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,6007,487,191,127,19,13], 66, 8191⟩]
    (all_cons_true s2697 rfl) (by decide +kernel)

theorem s2752 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [19423,15583,12241,751,127,13], 71, 19423⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,19423,15583,12241,751,127,13], 88, 131071⟩, ⟨0, [155383,15583,12241,751,127,13], 74, 155383⟩]
    (all_cons_true s2750 (all_cons_true s2751 rfl)) (by decide +kernel)

theorem s2781 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [6007,3301,1531,607,487], 62, 6007⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,6007,3301,1531,607,487], 75, 8191⟩]
    (all_cons_true s2780 rfl) (by decide +kernel)

theorem s2822 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [499423,131071,24481,8191,1663,1213,751,127], 110, 499423⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,499423,131071,24481,8191,1663,1213,751,127], 129, 524287⟩]
    (all_cons_true s2821 rfl) (by decide +kernel)

theorem s2861 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [6007,3061,1951,1663,1213,127], 72, 6007⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6121,6007,1951,1663,1213,127], 73, 6121⟩]
    (all_cons_true s2860 rfl) (by decide +kernel)

theorem s2882 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [487,281,127,19,13], 41, 487⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [607,487,281,127,13], 46, 607⟩]
    (all_cons_true s2881 rfl) (by decide +kernel)

theorem s2891 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [751,487,227,127,13], 46, 751⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [907,751,487,127,13], 48, 907⟩]
    (all_cons_true s2890 rfl) (by decide +kernel)

theorem s2927 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [262111,131071,19423,12241,6007,103,61], 97, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [391711,262111,131071,19423,6007,103,61], 102, 391711⟩, ⟨0, [499711,262111,131071,19423,12241,6007,103], 110, 499711⟩]
    (all_cons_true s2922 (all_cons_true s2926 rfl)) (by decide +kernel)

theorem s2969 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [8191,6121,751,607,103,61], 66, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [12241,8191,751,607,103,61], 67, 12241⟩]
    (all_cons_true s2968 rfl) (by decide +kernel)

theorem s2981 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [131071,19423,15607,8191,6007,1531,103], 97, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [499423,131071,19423,8191,6007,1531,103], 102, 499423⟩, ⟨0, [262111,131071,19423,15607,6007,1531,103], 102, 262111⟩, ⟨0, [195967,131071,19423,15607,8191,6007,103], 104, 195967⟩]
    (all_cons_true s2978 (all_cons_true s2979 (all_cons_true s2980 rfl))) (by decide +kernel)

theorem s2995 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [131071,19423,16381,6007,1951,1531,103], 95, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [155383,131071,16381,6007,1951,1531,103], 98, 155383⟩]
    (all_cons_true s2994 rfl) (by decide +kernel)

theorem s3015 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [6007,823,607,383,61], 55, 6007⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,6007,823,607,383,61], 68, 8191⟩]
    (all_cons_true s3014 rfl) (by decide +kernel)

theorem s3040 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [823,607,383,61,47], 48, 823⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1531,823,607,61,47], 50, 1531⟩, ⟨0, [1213,823,383,61,47], 49, 1213⟩]
    (all_cons_true s3032 (all_cons_true s3039 rfl)) (by decide +kernel)

theorem s3074 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [1531,607,487,103,47], 50, 1531⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,1531,607,487,103,47], 63, 8191⟩]
    (all_cons_true s3073 rfl) (by decide +kernel)

theorem s3094 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [15583,8191,3061,751,103,19], 68, 15583⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,15583,8191,3061,751,103,19], 85, 131071⟩, ⟨0, [210943,15583,8191,3061,751,19], 79, 210943⟩]
    (all_cons_true s3092 (all_cons_true s3093 rfl)) (by decide +kernel)

theorem s3124 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [8191,6121,6007,1951,823,19], 72, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16381,6121,6007,1951,823,19], 73, 16381⟩, ⟨0, [15607,8191,6121,6007,823,19], 75, 15607⟩]
    (all_cons_true s3121 (all_cons_true s3123 rfl)) (by decide +kernel)

theorem s3134 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [6121,1951,823,751,19], 56, 6121⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,6121,1951,823,751,19], 69, 8191⟩]
    (all_cons_true s3133 rfl) (by decide +kernel)

theorem s3173 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [6143,4831,103,61,47], 52, 6143⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,6143,4831,103,61,47], 65, 8191⟩]
    (all_cons_true s3172 rfl) (by decide +kernel)

theorem s3184 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [8191,4943,4831,61,47], 58, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [79087,8191,4831,61,47], 62, 79087⟩]
    (all_cons_true s3183 rfl) (by decide +kernel)

theorem s3214 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [6007,907,103,61], 44, 6007⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,6007,907,103,61], 57, 8191⟩]
    (all_cons_true s3213 rfl) (by decide +kernel)

theorem s3235 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [617,607,487,47], 42, 617⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [751,617,607,487], 46, 751⟩]
    (all_cons_true s3234 rfl) (by decide +kernel)

theorem s3264 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [8191,127,113,61,47,13], 51, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [28927,8191,127,61,47,13], 59, 28927⟩, ⟨0, [31231,8191,127,113,47,13], 60, 31231⟩]
    (all_cons_true s3261 (all_cons_true s3263 rfl)) (by decide +kernel)

theorem s3275 : ShapeChecker.valid (HotList128.window) (fun _ => true) 34 ⟨1, [103,47,31,19], 32, 103⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [127,103,47,31,19], 39, 127⟩]
    (all_cons_true s3274 rfl) (by decide +kernel)

theorem s3306 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [8191,313,103,61,17], 47, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [13183,8191,313,61,17], 54, 13183⟩, ⟨0, [16381,313,103,61,17], 48, 16381⟩]
    (all_cons_true s3303 (all_cons_true s3305 rfl)) (by decide +kernel)

theorem s3326 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [823,127,79,61,17], 42, 823⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1951,823,127,79,17], 47, 1951⟩]
    (all_cons_true s3325 rfl) (by decide +kernel)

theorem s3336 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [1663,1087,313,127,61], 51, 1663⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [2503,1663,1087,127,61], 54, 2503⟩]
    (all_cons_true s3335 rfl) (by decide +kernel)

theorem s3362 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [991,313,103,67], 40, 991⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [2503,991,103,67], 43, 2503⟩]
    (all_cons_true s3361 rfl) (by decide +kernel)

theorem s3372 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [16381,7933,823,631,127,67], 68, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [110281,16381,7933,631,127], 69, 110281⟩]
    (all_cons_true s3371 rfl) (by decide +kernel)

theorem s3410 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [1087,223,127,73,61], 46, 1087⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1783,1087,127,73,61], 49, 1783⟩]
    (all_cons_true s3409 rfl) (by decide +kernel)

theorem s3424 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [271,127,73,61,7], 39, 271⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [541,127,73,61,7], 40, 541⟩]
    (all_cons_true s3423 rfl) (by decide +kernel)

end SevenSegments
