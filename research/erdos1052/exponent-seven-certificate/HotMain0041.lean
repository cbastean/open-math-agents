import HotMain0023
import HotMain0024
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s2776 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [26407,15583,8191,6007,1531,607], 83, 26407⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,26407,15583,8191,6007,1531,607], 102, 524287⟩]
    (all_cons_true s2775 rfl) (by decide +kernel)

theorem s2779 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [16381,6007,3301,1531,607,487], 76, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [26407,16381,6007,1531,607,487], 79, 26407⟩]
    (all_cons_true s2778 rfl) (by decide +kernel)

theorem s2785 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [524287,26407,16381,1213,751,487,383], 94, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,26407,16381,1213,751,487,383], 95, 1048573⟩]
    (all_cons_true s2784 rfl) (by decide +kernel)

theorem s2793 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [1531,1213,487,127,47,13], 55, 1531⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [3061,1213,487,127,47,13], 56, 3061⟩]
    (all_cons_true s2792 rfl) (by decide +kernel)

theorem s2799 : ShapeChecker.valid (HotList128.window) (fun _ => true) 12 ⟨0, [67108351,63926143,6152191,2096893,524287,24481,1663,1213,127], 166, 67108351⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [536866807,63926143,6152191,2096893,524287,24481,1663,1213,127], 169, 536866807⟩, ⟨0, [532610821,67108351,63926143,6152191,524287,24481,1663,1213], 167, 532610821⟩]
    (all_cons_true s2797 (all_cons_true s2798 rfl)) (by decide +kernel)

theorem s2802 : ShapeChecker.valid (HotList128.window) (fun _ => true) 13 ⟨0, [54493183,6152191,2096893,524287,499423,131071,24481,1213,127], 165, 54493183⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [63926143,54493183,6152191,2096893,524287,131071,24481,1213,127], 172, 63926143⟩]
    (all_cons_true s2801 rfl) (by decide +kernel)

theorem s2808 : ShapeChecker.valid (HotList128.window) (fun _ => true) 13 ⟨0, [6758431,6152191,4194271,1048447,524287,499423,24481,1213], 159, 6758431⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [12534271,6758431,6152191,4194271,1048447,524287,499423,1213], 168, 12534271⟩]
    (all_cons_true s2807 rfl) (by decide +kernel)

theorem s2812 : ShapeChecker.valid (HotList128.window) (fun _ => true) 15 ⟨0, [3405823,1048447,524287,499423,131071,24481,1213,751,127], 147, 3405823⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4194271,3405823,1048447,524287,499423,24481,1213,751,127], 152, 4194271⟩]
    (all_cons_true s2811 rfl) (by decide +kernel)

theorem s2816 : ShapeChecker.valid (HotList128.window) (fun _ => true) 13 ⟨0, [6758431,6152191,4194271,1048573,499423,24481,8191,1213], 153, 6758431⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [12534271,6758431,6152191,4194271,1048573,499423,8191,1213], 162, 12534271⟩]
    (all_cons_true s2815 rfl) (by decide +kernel)

theorem s2824 : ShapeChecker.valid (HotList128.window) (fun _ => true) 15 ⟨0, [9859231,6152191,499423,131071,24481,8191,1663], 129, 9859231⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [63926143,9859231,6152191,131071,24481,8191,1663], 136, 63926143⟩]
    (all_cons_true s2823 rfl) (by decide +kernel)

theorem s2827 : ShapeChecker.valid (HotList128.window) (fun _ => true) 16 ⟨0, [4194271,499423,308101,24481,8191,1663,751], 116, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [33554167,499423,308101,24481,8191,1663,751], 119, 33554167⟩]
    (all_cons_true s2826 rfl) (by decide +kernel)

theorem s2830 : ShapeChecker.valid (HotList128.window) (fun _ => true) 15 ⟨0, [9859231,6152191,524287,131071,24481,15607,8191,1663], 143, 9859231⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16777183,9859231,6152191,131071,24481,15607,8191,1663], 148, 16777183⟩]
    (all_cons_true s2829 rfl) (by decide +kernel)

theorem s2833 : ShapeChecker.valid (HotList128.window) (fun _ => true) 16 ⟨0, [4194271,524287,308101,24481,15607,8191,1663,751], 130, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [9859231,4194271,524287,24481,15607,8191,1663,751], 135, 9859231⟩]
    (all_cons_true s2832 rfl) (by decide +kernel)

theorem s2839 : ShapeChecker.valid (HotList128.window) (fun _ => true) 15 ⟨0, [524287,524221,499423,308101,24481,1663,751], 119, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6152191,524287,524221,499423,308101,24481,1663], 132, 6152191⟩]
    (all_cons_true s2838 rfl) (by decide +kernel)

theorem s2847 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [131071,24481,16381,1951,1663,1213,751,127], 103, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [190753,131071,24481,16381,1951,1663,1213], 104, 190753⟩]
    (all_cons_true s2846 rfl) (by decide +kernel)

theorem s2854 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [16777183,131071,15607,12241,6007,1663,1213,127], 118, 16777183⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [54493183,16777183,131071,15607,12241,6007,1213,127], 133, 54493183⟩]
    (all_cons_true s2853 rfl) (by decide +kernel)

theorem s2871 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [19423,16381,1663,1123,487,127], 74, 19423⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,19423,16381,1663,1123,487,127], 91, 131071⟩]
    (all_cons_true s2870 rfl) (by decide +kernel)

theorem s2874 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [19423,15583,8191,1663,1123,127], 78, 19423⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [262111,19423,15583,1663,1123,127], 83, 262111⟩]
    (all_cons_true s2873 rfl) (by decide +kernel)

theorem s2879 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [1213,1123,487,127,13], 49, 1213⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,1213,1123,487,127,13], 66, 131071⟩]
    (all_cons_true s2878 rfl) (by decide +kernel)

theorem s2885 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [3714943,1994623,131071,751,127,13], 89, 3714943⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4194271,3714943,1994623,751,127,13], 94, 4194271⟩]
    (all_cons_true s2884 rfl) (by decide +kernel)

theorem s2896 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [4194271,524287,391711,155383,8191,6007,103,61], 124, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [7995391,4194271,524287,391711,155383,8191,6007,103], 141, 7995391⟩]
    (all_cons_true s2895 rfl) (by decide +kernel)

theorem s2899 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [1048447,783421,155383,131071,6007,103,61], 108, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6267367,1048447,155383,131071,6007,103,61], 111, 6267367⟩]
    (all_cons_true s2898 rfl) (by decide +kernel)

theorem s2903 : ShapeChecker.valid (HotList128.window) (fun _ => true) 16 ⟨0, [49209343,16777183,1048447,499711,155383,131071,12241,103], 152, 49209343⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [63963007,49209343,16777183,1048447,155383,131071,12241,103], 159, 63963007⟩]
    (all_cons_true s2902 rfl) (by decide +kernel)

theorem s2910 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [1048573,1048447,155383,131071,12241,6007,103,61], 122, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1566847,1048573,1048447,155383,131071,6007,103,61], 129, 1566847⟩]
    (all_cons_true s2909 rfl) (by decide +kernel)

theorem s2916 : ShapeChecker.valid (HotList128.window) (fun _ => true) 15 ⟨0, [33554167,1048573,524221,391711,19423,6007,103,61], 131, 33554167⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [191154967,33554167,1048573,524221,19423,6007,103], 134, 191154967⟩]
    (all_cons_true s2915 rfl) (by decide +kernel)

theorem s2924 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [524287,524221,499711,131071,19423,12241,6007,103], 130, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,524221,499711,131071,19423,12241,6007,103], 131, 1048573⟩]
    (all_cons_true s2923 rfl) (by decide +kernel)

theorem s2929 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [391711,210943,131071,19423,8191,6007,61], 108, 391711⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,391711,210943,131071,19423,8191,6007,61], 127, 524287⟩]
    (all_cons_true s2928 rfl) (by decide +kernel)

theorem s2933 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [391711,131071,19423,8191,6007,103,61], 97, 391711⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [499711,391711,131071,19423,8191,6007,103], 110, 499711⟩]
    (all_cons_true s2932 rfl) (by decide +kernel)

theorem s2936 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [1048447,131071,97927,19423,6007,103,61], 102, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [7995391,1048447,131071,97927,19423,6007,103], 119, 7995391⟩]
    (all_cons_true s2935 rfl) (by decide +kernel)

theorem s2942 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [391711,262111,155383,6007,103,61], 88, 391711⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524221,391711,155383,6007,103,61], 89, 524221⟩]
    (all_cons_true s2941 rfl) (by decide +kernel)

theorem s2945 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [210943,155383,12241,8191,6007,61], 89, 210943⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [262111,210943,155383,12241,6007,61], 94, 262111⟩]
    (all_cons_true s2944 rfl) (by decide +kernel)

theorem s2949 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [1237441,131071,16381,12241,607,61], 89, 1237441⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1566847,1237441,131071,16381,607,61], 96, 1566847⟩]
    (all_cons_true s2948 rfl) (by decide +kernel)

theorem s2952 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [391711,16381,6007,607,103,61], 76, 391711⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [499711,391711,16381,6007,607,103], 89, 499711⟩]
    (all_cons_true s2951 rfl) (by decide +kernel)

theorem s2958 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [13183,8191,6121,6007,607,61], 76, 13183⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [19423,13183,8191,6121,6007,61], 81, 19423⟩]
    (all_cons_true s2957 rfl) (by decide +kernel)

theorem s2963 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [131071,24481,19423,16381,13183,751,61], 98, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [7995391,131071,24481,19423,16381,13183,751], 115, 7995391⟩]
    (all_cons_true s2962 rfl) (by decide +kernel)

theorem s2973 : ShapeChecker.valid (HotList128.window) (fun _ => true) 17 ⟨0, [4194271,2096893,1048573,499423,19423,6007,1531,103], 135, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [33554167,2096893,1048573,499423,19423,6007,1531,103], 138, 33554167⟩]
    (all_cons_true s2972 rfl) (by decide +kernel)

theorem s2983 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [155383,15607,8191,6007,1531,103], 83, 155383⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [262111,155383,15607,6007,1531,103], 88, 262111⟩]
    (all_cons_true s2982 rfl) (by decide +kernel)

theorem s2987 : ShapeChecker.valid (HotList128.window) (fun _ => true) 17 ⟨0, [2147477503,100335583,155383,131071,16381,6007,1951,103], 145, 2147477503⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [2147483647,2147477503,100335583,155383,131071,16381,6007,1951,103], 176, 2147483647⟩]
    (all_cons_true s2986 rfl) (by decide +kernel)

theorem s2991 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [4194271,1048573,155383,16381,6007,1951,1531,103], 123, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [33548287,4194271,1048573,155383,6007,1951,1531,103], 134, 33548287⟩]
    (all_cons_true s2990 rfl) (by decide +kernel)

theorem s3003 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [33548287,524287,131071,98047,6007,823,607,61], 124, 33548287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [49209343,33548287,524287,131071,98047,823,607,61], 137, 49209343⟩]
    (all_cons_true s3002 rfl) (by decide +kernel)

end SevenSegments
