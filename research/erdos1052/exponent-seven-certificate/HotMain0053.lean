import HotMain0024
import HotMain0025
import HotMain0041
import HotMain0042
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s2875 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [15583,8191,1663,1123,607,127], 73, 15583⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [19423,15583,8191,1663,1123,127], 78, 19423⟩]
    (all_cons_true s2874 rfl) (by decide +kernel)

theorem s2886 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [1994623,131071,29023,751,127,13], 82, 1994623⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [3714943,1994623,131071,751,127,13], 89, 3714943⟩]
    (all_cons_true s2885 rfl) (by decide +kernel)

theorem s2897 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [524287,391711,155383,131071,8191,6007,103,61], 119, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4194271,524287,391711,155383,8191,6007,103,61], 124, 4194271⟩]
    (all_cons_true s2896 rfl) (by decide +kernel)

theorem s2900 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [783421,155383,131071,8191,6007,103,61], 101, 783421⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,783421,155383,131071,6007,103,61], 108, 1048447⟩]
    (all_cons_true s2899 rfl) (by decide +kernel)

theorem s2904 : ShapeChecker.valid (HotList128.window) (fun _ => true) 17 ⟨0, [16777183,1048447,499711,155383,131071,12241,6007,103], 139, 16777183⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [49209343,16777183,1048447,499711,155383,131071,12241,103], 152, 49209343⟩]
    (all_cons_true s2903 rfl) (by decide +kernel)

theorem s2912 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [1048447,524287,155383,131071,12241,6007,103,61], 121, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,1048447,155383,131071,12241,6007,103,61], 122, 1048573⟩, ⟨0, [1237441,1048447,524287,155383,131071,12241,61], 122, 1237441⟩]
    (all_cons_true s2910 (all_cons_true s2911 rfl)) (by decide +kernel)

theorem s2917 : ShapeChecker.valid (HotList128.window) (fun _ => true) 16 ⟨0, [4194271,1048573,524221,391711,19423,6007,103,61], 128, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [33554167,1048573,524221,391711,19423,6007,103,61], 131, 33554167⟩]
    (all_cons_true s2916 rfl) (by decide +kernel)

theorem s2925 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [524221,499711,131071,19423,12241,6007,103], 111, 524221⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,524221,499711,131071,19423,12241,6007,103], 130, 524287⟩]
    (all_cons_true s2924 rfl) (by decide +kernel)

theorem s2931 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [210943,131071,19423,12241,8191,6007,61], 103, 210943⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [391711,210943,131071,19423,8191,6007,61], 108, 391711⟩, ⟨0, [262111,210943,131071,19423,12241,6007,61], 108, 262111⟩]
    (all_cons_true s2929 (all_cons_true s2930 rfl)) (by decide +kernel)

theorem s2937 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [131071,97927,19423,8191,6007,103,61], 95, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,131071,97927,19423,6007,103,61], 102, 1048447⟩]
    (all_cons_true s2936 rfl) (by decide +kernel)

theorem s2943 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [262111,155383,12241,6007,103,61], 83, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [391711,262111,155383,6007,103,61], 88, 391711⟩]
    (all_cons_true s2942 rfl) (by decide +kernel)

theorem s2950 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [131071,16381,12241,6007,607,103,61], 88, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1237441,131071,16381,12241,607,61], 89, 1237441⟩]
    (all_cons_true s2949 rfl) (by decide +kernel)

theorem s2964 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [24481,19423,16381,13183,751,61], 81, 24481⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,24481,19423,16381,13183,751,61], 98, 131071⟩]
    (all_cons_true s2963 rfl) (by decide +kernel)

theorem s2974 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [2096893,1048573,499423,131071,19423,6007,1531,103], 130, 2096893⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4194271,2096893,1048573,499423,19423,6007,1531,103], 135, 4194271⟩]
    (all_cons_true s2973 rfl) (by decide +kernel)

theorem s2988 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [100335583,1048573,155383,131071,16381,6007,1951,103], 134, 100335583⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [2147477503,100335583,155383,131071,16381,6007,1951,103], 145, 2147477503⟩]
    (all_cons_true s2987 rfl) (by decide +kernel)

theorem s3006 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [524287,131071,98047,16381,6007,823,607,61], 113, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [33548287,524287,131071,98047,6007,823,607,61], 124, 33548287⟩, ⟨0, [31981567,524287,131071,98047,16381,6007,823,607], 132, 31981567⟩, ⟨0, [31975711,524287,131071,98047,6007,823,607], 118, 31975711⟩]
    (all_cons_true s3003 (all_cons_true s3004 (all_cons_true s3005 rfl))) (by decide +kernel)

theorem s3012 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [98047,19423,8191,6007,823,61], 81, 98047⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,98047,19423,8191,6007,823,61], 98, 131071⟩]
    (all_cons_true s3011 rfl) (by decide +kernel)

theorem s3021 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [1531,1213,751,103,61], 52, 1531⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [13183,1531,1213,751,61], 59, 13183⟩]
    (all_cons_true s3020 rfl) (by decide +kernel)

theorem s3026 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [15607,8191,3061,823,607,47], 72, 15607⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,15607,8191,3061,823,607,47], 89, 131071⟩]
    (all_cons_true s3025 rfl) (by decide +kernel)

theorem s3037 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [8191,1531,1213,823,61,47], 64, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16381,1531,1213,823,61,47], 65, 16381⟩, ⟨0, [11467,8191,1531,1213,823], 66, 11467⟩]
    (all_cons_true s3034 (all_cons_true s3036 rfl)) (by decide +kernel)

theorem s3045 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [195967,131071,15583,8191,607,103,47], 92, 195967⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [262111,195967,131071,15583,607,103,47], 97, 262111⟩, ⟨0, [210943,195967,131071,15583,8191,607,47], 103, 210943⟩]
    (all_cons_true s3043 (all_cons_true s3044 rfl)) (by decide +kernel)

theorem s3050 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [48991,15583,8191,607,103,47], 73, 48991⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,48991,15583,8191,607,103,47], 92, 524287⟩]
    (all_cons_true s3049 rfl) (by decide +kernel)

theorem s3057 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [131071,48991,19423,8191,487,103,47], 90, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [155383,131071,48991,8191,487,103,47], 93, 155383⟩, ⟨0, [262111,131071,48991,19423,487,103,47], 95, 262111⟩, ⟨0, [210943,131071,48991,19423,8191,487,47], 101, 210943⟩]
    (all_cons_true s3053 (all_cons_true s3055 (all_cons_true s3056 rfl))) (by decide +kernel)

theorem s3067 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [1048447,524287,131071,13183,1531,607,487,47], 113, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,1048447,131071,13183,1531,607,487,47], 114, 1048573⟩]
    (all_cons_true s3066 rfl) (by decide +kernel)

theorem s3078 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [1994623,1048573,1048447,131071,3061,751,103,19], 119, 1994623⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [2096893,1994623,1048573,131071,3061,751,103,19], 120, 2096893⟩]
    (all_cons_true s3077 rfl) (by decide +kernel)

theorem s3083 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [1001983,524287,131071,15583,8191,3061,751], 113, 1001983⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,1001983,524287,131071,15583,3061,751], 120, 1048447⟩]
    (all_cons_true s3082 rfl) (by decide +kernel)

theorem s3088 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [465271,131071,15583,8191,751,103], 88, 465271⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,465271,131071,15583,8191,751,103], 107, 524287⟩]
    (all_cons_true s3087 rfl) (by decide +kernel)

theorem s3098 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [16381,3061,751,487,103,19], 64, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,16381,3061,751,487,103,19], 81, 131071⟩]
    (all_cons_true s3097 rfl) (by decide +kernel)

theorem s3105 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [3061,823,487,47,19], 49, 3061⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6121,823,487,47,19], 50, 6121⟩]
    (all_cons_true s3104 rfl) (by decide +kernel)

theorem s3111 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [4194271,1685503,524287,16381,6121,6007,1951,19], 125, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [12535807,4194271,1685503,524287,16381,6007,1951,19], 136, 12535807⟩]
    (all_cons_true s3110 rfl) (by decide +kernel)

theorem s3117 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [67108351,1048573,16381,6121,6007,1951,823,19], 119, 67108351⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [2147477503,67108351,16381,6121,6007,1951,823,19], 130, 2147477503⟩, ⟨0, [2147483647,67108351,1048573,16381,6121,6007,1951,823,19], 150, 2147483647⟩]
    (all_cons_true s3115 (all_cons_true s3116 rfl)) (by decide +kernel)

theorem s3129 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [28537,24481,15607,8191,823], 75, 28537⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,28537,24481,15607,8191,823], 92, 131071⟩]
    (all_cons_true s3128 rfl) (by decide +kernel)

theorem s3144 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [524287,210943,131071,16381,6143,4831,61,47], 113, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [7995391,524287,210943,131071,16381,6143,4831,47], 130, 7995391⟩, ⟨0, [16777183,210943,131071,16381,6143,4831,61,47], 118, 16777183⟩]
    (all_cons_true s3142 (all_cons_true s3143 rfl)) (by decide +kernel)

theorem s3152 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [154591,131071,16381,6143,103,61,47], 88, 154591⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4194271,154591,16381,6143,103,61,47], 93, 4194271⟩, ⟨0, [7995391,154591,131071,16381,6143,103,47], 105, 7995391⟩]
    (all_cons_true s3150 (all_cons_true s3151 rfl)) (by decide +kernel)

theorem s3157 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [210943,154591,16381,6143,61,47], 82, 210943⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,210943,154591,16381,6143,61,47], 101, 524287⟩]
    (all_cons_true s3156 rfl) (by decide +kernel)

theorem s3162 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [183487,154591,131071,24571,8191,103], 95, 183487⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [210943,183487,154591,131071,24571,8191], 106, 210943⟩]
    (all_cons_true s3161 rfl) (by decide +kernel)

theorem s3176 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [524221,154591,131071,79087,61,47], 90, 524221⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,524221,154591,131071,79087,61,47], 109, 524287⟩]
    (all_cons_true s3175 rfl) (by decide +kernel)

theorem s3188 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [13183,9661,8191,61,47], 62, 13183⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [31231,13183,9661,8191,47], 71, 31231⟩]
    (all_cons_true s3187 rfl) (by decide +kernel)

theorem s3203 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [524221,131071,29023,6007,103,61], 85, 524221⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,524221,131071,29023,6007,103,61], 104, 524287⟩]
    (all_cons_true s3202 rfl) (by decide +kernel)

theorem s3207 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [524287,210943,131071,29023,8191,6007,61], 109, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,524287,210943,131071,29023,6007,61], 116, 1048447⟩]
    (all_cons_true s3206 rfl) (by decide +kernel)

end SevenSegments
