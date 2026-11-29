import HotMain0022
import HotMain0023
import HotMain0024
import HotMain0025
import HotMain0040
import HotMain0041
import HotMain0042
import HotMain0052
import HotMain0053
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s2721 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [12241,8191,751,607,487,127,13], 74, 12241⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,12241,8191,751,607,487,127,13], 93, 524287⟩, ⟨0, [391711,8191,751,607,487,127,13], 79, 391711⟩]
    (all_cons_true s2719 (all_cons_true s2720 rfl)) (by decide +kernel)

theorem s2728 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [19423,8191,6121,751,487,127,13], 78, 19423⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [50647,19423,8191,6121,751,127], 81, 50647⟩, ⟨0, [131071,19423,8191,6121,751,487,127,13], 95, 131071⟩]
    (all_cons_true s2725 (all_cons_true s2727 rfl)) (by decide +kernel)

theorem s2733 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [15583,8191,6121,751,607,127,13], 78, 15583⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,15583,8191,6121,751,607,127,13], 95, 131071⟩, ⟨0, [63127,15583,8191,6121,751,127], 81, 63127⟩]
    (all_cons_true s2731 (all_cons_true s2732 rfl)) (by decide +kernel)

theorem s2738 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [1994623,1566847,524287,131071,19423,751,127,13], 121, 1994623⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6152191,1994623,1566847,524287,131071,19423,127,13], 134, 6152191⟩]
    (all_cons_true s2737 rfl) (by decide +kernel)

theorem s2743 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [3109213,1994623,524287,131071,19423,751,13], 115, 3109213⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4194271,3109213,1994623,524287,19423,751,13], 120, 4194271⟩]
    (all_cons_true s2742 rfl) (by decide +kernel)

theorem s2749 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [391711,131071,19423,15583,751,127,13], 93, 391711⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1994623,391711,131071,19423,751,127,13], 100, 1994623⟩]
    (all_cons_true s2748 rfl) (by decide +kernel)

theorem s2764 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [101293,6121,6007,607,127], 67, 101293⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,101293,6121,6007,607,127], 84, 131071⟩]
    (all_cons_true s2763 rfl) (by decide +kernel)

theorem s2772 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [131071,26407,19423,8191,6007,1531,487], 100, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [155383,131071,26407,8191,6007,1531,487], 103, 155383⟩]
    (all_cons_true s2771 rfl) (by decide +kernel)

theorem s2787 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [16381,3301,1213,751,487,383], 72, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [26407,16381,1213,751,487,383], 75, 26407⟩]
    (all_cons_true s2786 rfl) (by decide +kernel)

theorem s2804 : ShapeChecker.valid (HotList128.window) (fun _ => true) 14 ⟨0, [6152191,2096893,524287,499423,131071,24481,1663,1213,127], 150, 6152191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [63926143,6152191,2096893,524287,131071,24481,1663,1213,127], 157, 63926143⟩, ⟨0, [54493183,6152191,2096893,524287,499423,131071,24481,1213,127], 165, 54493183⟩, ⟨0, [49217527,2096893,524287,499423,131071,24481,1663,1213,127], 153, 49217527⟩]
    (all_cons_true s2800 (all_cons_true s2802 (all_cons_true s2803 rfl))) (by decide +kernel)

theorem s2810 : ShapeChecker.valid (HotList128.window) (fun _ => true) 15 ⟨0, [4194271,1048447,524287,499423,24481,1663,1213,751,127], 141, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6152191,4194271,1048447,524287,499423,24481,1663,1213,127], 154, 6152191⟩]
    (all_cons_true s2809 rfl) (by decide +kernel)

theorem s2818 : ShapeChecker.valid (HotList128.window) (fun _ => true) 15 ⟨0, [4194271,1048573,499423,24481,8191,1663,1213,751,127], 135, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6152191,4194271,1048573,499423,24481,8191,1663,1213,127], 148, 6152191⟩]
    (all_cons_true s2817 rfl) (by decide +kernel)

theorem s2828 : ShapeChecker.valid (HotList128.window) (fun _ => true) 17 ⟨0, [499423,308101,131071,24481,8191,1663,751], 111, 499423⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6152191,499423,308101,131071,24481,8191,1663], 124, 6152191⟩, ⟨0, [4194271,499423,308101,24481,8191,1663,751], 116, 4194271⟩]
    (all_cons_true s2825 (all_cons_true s2827 rfl)) (by decide +kernel)

theorem s2834 : ShapeChecker.valid (HotList128.window) (fun _ => true) 17 ⟨0, [524287,308101,131071,24481,15607,8191,1663,751], 125, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6152191,524287,308101,131071,24481,15607,8191,1663], 138, 6152191⟩, ⟨0, [4194271,524287,308101,24481,15607,8191,1663,751], 130, 4194271⟩]
    (all_cons_true s2831 (all_cons_true s2833 rfl)) (by decide +kernel)

theorem s2841 : ShapeChecker.valid (HotList128.window) (fun _ => true) 17 ⟨0, [499423,308101,262111,24481,1663,751], 99, 499423⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524221,499423,308101,24481,1663,751], 100, 524221⟩]
    (all_cons_true s2840 rfl) (by decide +kernel)

theorem s2849 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [16381,12241,1951,1663,1213,751,127], 85, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [24481,16381,1951,1663,1213,751,127], 86, 24481⟩]
    (all_cons_true s2848 rfl) (by decide +kernel)

theorem s2857 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [131071,15607,12241,6007,1663,1213,127], 94, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,131071,15607,12241,6007,1663,1213,127], 113, 524287⟩, ⟨0, [499423,131071,12241,6007,1663,1213,127], 99, 499423⟩]
    (all_cons_true s2855 (all_cons_true s2856 rfl)) (by decide +kernel)

theorem s2876 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [8191,1663,1123,607,487,127], 68, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16381,1663,1123,607,487,127], 69, 16381⟩, ⟨0, [15583,8191,1663,1123,607,127], 73, 15583⟩]
    (all_cons_true s2872 (all_cons_true s2875 rfl)) (by decide +kernel)

theorem s2887 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [131071,29023,15583,751,127,13], 75, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1994623,131071,29023,751,127,13], 82, 1994623⟩]
    (all_cons_true s2886 rfl) (by decide +kernel)

theorem s2901 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [391711,155383,131071,8191,6007,103,61], 100, 391711⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,391711,155383,131071,8191,6007,103,61], 119, 524287⟩, ⟨0, [783421,155383,131071,8191,6007,103,61], 101, 783421⟩]
    (all_cons_true s2897 (all_cons_true s2900 rfl)) (by decide +kernel)

theorem s2905 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [1048447,524287,499711,155383,131071,12241,6007,103], 134, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16777183,1048447,499711,155383,131071,12241,6007,103], 139, 16777183⟩]
    (all_cons_true s2904 rfl) (by decide +kernel)

theorem s2913 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [524287,155383,131071,12241,8191,6007,103,61], 114, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,524287,155383,131071,12241,6007,103,61], 121, 1048447⟩]
    (all_cons_true s2912 rfl) (by decide +kernel)

theorem s2918 : ShapeChecker.valid (HotList128.window) (fun _ => true) 17 ⟨0, [1048573,524221,391711,131071,19423,6007,103,61], 123, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4194271,1048573,524221,391711,19423,6007,103,61], 128, 4194271⟩]
    (all_cons_true s2917 rfl) (by decide +kernel)

theorem s2926 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [499711,262111,131071,19423,12241,6007,103], 110, 499711⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524221,499711,131071,19423,12241,6007,103], 111, 524221⟩]
    (all_cons_true s2925 rfl) (by decide +kernel)

theorem s2940 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [97927,19423,8191,6007,103,61], 78, 97927⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,97927,19423,8191,6007,103,61], 95, 131071⟩, ⟨0, [262111,97927,19423,6007,103,61], 83, 262111⟩, ⟨0, [155383,97927,8191,6007,103,61], 81, 155383⟩]
    (all_cons_true s2937 (all_cons_true s2938 (all_cons_true s2939 rfl))) (by decide +kernel)

theorem s2946 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [155383,12241,8191,6007,103,61], 78, 155383⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [262111,155383,12241,6007,103,61], 83, 262111⟩, ⟨0, [210943,155383,12241,8191,6007,61], 89, 210943⟩]
    (all_cons_true s2943 (all_cons_true s2945 rfl)) (by decide +kernel)

theorem s2954 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [16381,12241,6007,607,103,61], 71, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,16381,12241,6007,607,103,61], 88, 131071⟩, ⟨0, [391711,16381,6007,607,103,61], 76, 391711⟩, ⟨0, [210943,16381,12241,6007,607,61], 82, 210943⟩]
    (all_cons_true s2950 (all_cons_true s2952 (all_cons_true s2953 rfl))) (by decide +kernel)

theorem s2965 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [19423,16381,13183,12241,751,61], 80, 19423⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [24481,19423,16381,13183,751,61], 81, 24481⟩]
    (all_cons_true s2964 rfl) (by decide +kernel)

theorem s2975 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [1048573,1048447,499423,131071,19423,6007,1531,103], 129, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [2096893,1048573,499423,131071,19423,6007,1531,103], 130, 2096893⟩]
    (all_cons_true s2974 rfl) (by decide +kernel)

theorem s2989 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [3135487,1048573,155383,131071,16381,6007,1951,103], 129, 3135487⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [100335583,1048573,155383,131071,16381,6007,1951,103], 134, 100335583⟩]
    (all_cons_true s2988 rfl) (by decide +kernel)

theorem s3007 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [131071,98047,16381,6007,823,607,61], 94, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,131071,98047,16381,6007,823,607,61], 113, 524287⟩]
    (all_cons_true s3006 rfl) (by decide +kernel)

theorem s3013 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [19423,8191,6007,823,383,61], 73, 19423⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [98047,19423,8191,6007,823,61], 81, 98047⟩]
    (all_cons_true s3012 rfl) (by decide +kernel)

theorem s3022 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [1213,751,383,103,61], 50, 1213⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1951,1213,751,383,103], 55, 1951⟩, ⟨0, [1531,1213,751,103,61], 52, 1531⟩]
    (all_cons_true s3018 (all_cons_true s3021 rfl)) (by decide +kernel)

theorem s3029 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [8191,3061,1951,823,607,47], 69, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [15607,8191,3061,823,607,47], 72, 15607⟩, ⟨0, [19423,8191,3061,1951,823,47], 74, 19423⟩]
    (all_cons_true s3026 (all_cons_true s3028 rfl)) (by decide +kernel)

theorem s3038 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [1531,1213,823,61,47], 51, 1531⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,1531,1213,823,61,47], 64, 8191⟩]
    (all_cons_true s3037 rfl) (by decide +kernel)

theorem s3047 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [131071,15583,8191,1531,607,103,47], 85, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [195967,131071,15583,8191,607,103,47], 92, 195967⟩, ⟨0, [210943,131071,15583,8191,1531,607,47], 96, 210943⟩]
    (all_cons_true s3045 (all_cons_true s3046 rfl)) (by decide +kernel)

theorem s3059 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [48991,19423,8191,487,103,47], 73, 48991⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,48991,19423,8191,487,103,47], 90, 131071⟩, ⟨0, [155383,48991,8191,487,103,47], 76, 155383⟩]
    (all_cons_true s3057 (all_cons_true s3058 rfl)) (by decide +kernel)

theorem s3068 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [524287,131071,13183,8191,1531,607,487,47], 106, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [770047,524287,131071,13183,8191,1531,607,487], 120, 770047⟩, ⟨0, [1048447,524287,131071,13183,1531,607,487,47], 113, 1048447⟩]
    (all_cons_true s3064 (all_cons_true s3067 rfl)) (by decide +kernel)

theorem s3079 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [1048573,1048447,131071,15583,3061,751,103,19], 112, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1994623,1048573,1048447,131071,3061,751,103,19], 119, 1994623⟩]
    (all_cons_true s3078 rfl) (by decide +kernel)

theorem s3106 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [1531,823,487,47,19], 48, 1531⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [3061,823,487,47,19], 49, 3061⟩]
    (all_cons_true s3105 rfl) (by decide +kernel)

end SevenSegments
