import HotMain0024
import HotMain0025
import HotMain0026
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s3011 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [131071,98047,19423,8191,6007,823,61], 98, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [155383,131071,98047,8191,6007,823,61], 101, 155383⟩]
    (all_cons_true s3010 rfl) (by decide +kernel)

theorem s3018 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [1951,1213,751,383,103], 55, 1951⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6007,1951,1213,383,103], 58, 6007⟩]
    (all_cons_true s3017 rfl) (by decide +kernel)

theorem s3020 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [13183,1531,1213,751,61], 59, 13183⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [48991,13183,1213,751,61], 64, 48991⟩]
    (all_cons_true s3019 rfl) (by decide +kernel)

theorem s3025 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [131071,15607,8191,3061,823,607,47], 89, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [154723,131071,15607,8191,3061,607], 91, 154723⟩]
    (all_cons_true s3024 rfl) (by decide +kernel)

theorem s3028 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [19423,8191,3061,1951,823,47], 74, 19423⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,19423,8191,3061,1951,823,47], 91, 131071⟩]
    (all_cons_true s3027 rfl) (by decide +kernel)

theorem s3034 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [16381,1531,1213,823,61,47], 65, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [48991,16381,1213,823,61,47], 70, 48991⟩]
    (all_cons_true s3033 rfl) (by decide +kernel)

theorem s3036 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [11467,8191,1531,1213,823], 66, 11467⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,11467,8191,1531,1213,823], 83, 131071⟩]
    (all_cons_true s3035 rfl) (by decide +kernel)

theorem s3043 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [262111,195967,131071,15583,607,103,47], 97, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [500167,262111,195967,131071,15583,47], 100, 500167⟩]
    (all_cons_true s3042 rfl) (by decide +kernel)

theorem s3049 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [524287,48991,15583,8191,607,103,47], 92, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,524287,48991,15583,607,103,47], 99, 1048447⟩]
    (all_cons_true s3048 rfl) (by decide +kernel)

theorem s3053 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [155383,131071,48991,8191,487,103,47], 93, 155383⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,155383,131071,48991,8191,487,103,47], 112, 524287⟩]
    (all_cons_true s3052 rfl) (by decide +kernel)

theorem s3055 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [262111,131071,48991,19423,487,103,47], 95, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524221,131071,48991,19423,487,103,47], 96, 524221⟩]
    (all_cons_true s3054 rfl) (by decide +kernel)

theorem s3061 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [131071,19423,8191,1531,487,103,47], 85, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [155383,131071,8191,1531,487,103,47], 88, 155383⟩]
    (all_cons_true s3060 rfl) (by decide +kernel)

theorem s3064 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [770047,524287,131071,13183,8191,1531,607,487], 120, 770047⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,770047,131071,13183,8191,1531,607,487], 121, 1048573⟩]
    (all_cons_true s3063 rfl) (by decide +kernel)

theorem s3066 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [1048573,1048447,131071,13183,1531,607,487,47], 114, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [2096893,1048573,131071,13183,1531,607,487,47], 115, 2096893⟩]
    (all_cons_true s3065 rfl) (by decide +kernel)

theorem s3072 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [16381,1531,607,487,103,47], 64, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [48991,16381,607,487,103,47], 69, 48991⟩]
    (all_cons_true s3071 rfl) (by decide +kernel)

theorem s3077 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [2096893,1994623,1048573,131071,3061,751,103,19], 120, 2096893⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6152191,2096893,1994623,1048573,131071,3061,103,19], 133, 6152191⟩]
    (all_cons_true s3076 rfl) (by decide +kernel)

theorem s3082 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [1048447,1001983,524287,131071,15583,3061,751], 120, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1994623,1048447,1001983,524287,131071,3061,751], 127, 1994623⟩]
    (all_cons_true s3081 rfl) (by decide +kernel)

theorem s3087 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [524287,465271,131071,15583,8191,751,103], 107, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1994623,524287,465271,131071,8191,751,103], 114, 1994623⟩]
    (all_cons_true s3086 rfl) (by decide +kernel)

theorem s3090 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [456607,131071,15583,8191,3061,103], 90, 456607⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,456607,131071,15583,8191,3061,103], 109, 524287⟩]
    (all_cons_true s3089 rfl) (by decide +kernel)

theorem s3097 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [131071,16381,3061,751,487,103,19], 81, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [401287,131071,16381,3061,751,19], 84, 401287⟩, ⟨0, [210943,131071,16381,3061,751,487,19], 92, 210943⟩]
    (all_cons_true s3095 (all_cons_true s3096 rfl)) (by decide +kernel)

theorem s3104 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [6121,823,487,47,19], 50, 6121⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [12241,823,487,47,19], 51, 12241⟩]
    (all_cons_true s3103 rfl) (by decide +kernel)

theorem s3110 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [12535807,4194271,1685503,524287,16381,6007,1951,19], 136, 12535807⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [33554167,12535807,1685503,524287,16381,6007,1951,19], 139, 33554167⟩]
    (all_cons_true s3109 rfl) (by decide +kernel)

theorem s3115 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [2147477503,67108351,16381,6121,6007,1951,823,19], 130, 2147477503⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [2147483647,2147477503,67108351,16381,6121,6007,1951,823,19], 161, 2147483647⟩]
    (all_cons_true s3114 rfl) (by decide +kernel)

theorem s3123 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [15607,8191,6121,6007,823,19], 75, 15607⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [499423,8191,6121,6007,823,19], 80, 499423⟩]
    (all_cons_true s3122 rfl) (by decide +kernel)

theorem s3128 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [131071,28537,24481,15607,8191,823], 92, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [262111,131071,28537,24481,15607,823], 97, 262111⟩]
    (all_cons_true s3127 rfl) (by decide +kernel)

theorem s3142 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [7995391,524287,210943,131071,16381,6143,4831,47], 130, 7995391⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16777183,7995391,210943,131071,16381,6143,4831,47], 135, 16777183⟩]
    (all_cons_true s3141 rfl) (by decide +kernel)

theorem s3150 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [4194271,154591,16381,6143,103,61,47], 93, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [25161727,4194271,154591,16381,103,61,47], 105, 25161727⟩, ⟨0, [7995391,4194271,154591,16381,6143,103,47], 110, 7995391⟩, ⟨0, [23982271,4194271,154591,16381,103,47], 99, 23982271⟩]
    (all_cons_true s3147 (all_cons_true s3148 (all_cons_true s3149 rfl))) (by decide +kernel)

theorem s3156 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [524287,210943,154591,16381,6143,61,47], 101, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1236727,524287,210943,16381,6143,61,47], 104, 1236727⟩]
    (all_cons_true s3155 rfl) (by decide +kernel)

theorem s3161 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [210943,183487,154591,131071,24571,8191], 106, 210943⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [262111,210943,183487,154591,131071,24571], 111, 262111⟩]
    (all_cons_true s3160 rfl) (by decide +kernel)

theorem s3164 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [210943,154591,131071,24571,8191,61,47], 100, 210943⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [262111,210943,154591,131071,24571,61,47], 105, 262111⟩]
    (all_cons_true s3163 rfl) (by decide +kernel)

theorem s3169 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [50263,24571,8191,4831,47], 70, 50263⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,50263,24571,8191,4831,47], 87, 131071⟩]
    (all_cons_true s3168 rfl) (by decide +kernel)

theorem s3175 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [524287,524221,154591,131071,79087,61,47], 109, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1236727,524287,524221,131071,79087,61,47], 112, 1236727⟩]
    (all_cons_true s3174 rfl) (by decide +kernel)

theorem s3187 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [31231,13183,9661,8191,47], 71, 31231⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [131071,31231,13183,9661,8191,47], 88, 131071⟩]
    (all_cons_true s3186 rfl) (by decide +kernel)

theorem s3195 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [2927,151,103,47], 40, 2927⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,2927,151,103,47], 53, 8191⟩]
    (all_cons_true s3194 rfl) (by decide +kernel)

theorem s3197 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨1, [1951,151,103,47], 41, 1951⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [28387,1951,103], 43, 28387⟩]
    (all_cons_true s3196 rfl) (by decide +kernel)

theorem s3202 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [524287,524221,131071,29023,6007,103,61], 104, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,524221,131071,29023,6007,103,61], 105, 1048573⟩]
    (all_cons_true s3201 rfl) (by decide +kernel)

theorem s3206 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [1048447,524287,210943,131071,29023,6007,61], 116, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,1048447,210943,131071,29023,6007,61], 117, 1048573⟩]
    (all_cons_true s3205 rfl) (by decide +kernel)

theorem s3212 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [31231,8191,6007,907,103], 66, 31231⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,31231,8191,6007,907,103], 83, 131071⟩]
    (all_cons_true s3211 rfl) (by decide +kernel)

theorem s3220 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [31231,19423,13183,8191,191,47], 78, 31231⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,31231,19423,13183,8191,191,47], 95, 131071⟩]
    (all_cons_true s3219 rfl) (by decide +kernel)

theorem s3229 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [19423,15583,9871,8191,6007], 76, 19423⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,19423,15583,9871,8191,6007], 93, 131071⟩]
    (all_cons_true s3228 rfl) (by decide +kernel)

end SevenSegments
