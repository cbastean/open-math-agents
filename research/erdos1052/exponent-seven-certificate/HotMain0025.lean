import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s3056 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [210943,131071,48991,19423,8191,487,47], 101, 210943⟩ = true := by decide +kernel

theorem s3058 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [155383,48991,8191,487,103,47], 76, 155383⟩ = true := by decide +kernel

theorem s3060 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [155383,131071,8191,1531,487,103,47], 88, 155383⟩ = true := by decide +kernel

theorem s3063 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [1048573,770047,131071,13183,8191,1531,607,487], 121, 1048573⟩ = true := by decide +kernel

theorem s3065 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [2096893,1048573,131071,13183,1531,607,487,47], 115, 2096893⟩ = true := by decide +kernel

theorem s3071 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [48991,16381,607,487,103,47], 69, 48991⟩ = true := by decide +kernel

theorem s3076 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [6152191,2096893,1994623,1048573,131071,3061,103,19], 133, 6152191⟩ = true := by decide +kernel

theorem s3081 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [1994623,1048447,1001983,524287,131071,3061,751], 127, 1994623⟩ = true := by decide +kernel

theorem s3084 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [618823,524287,131071,15583,8191,3061,19], 107, 618823⟩ = true := by decide +kernel

theorem s3086 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [1994623,524287,465271,131071,8191,751,103], 114, 1994623⟩ = true := by decide +kernel

theorem s3089 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [524287,456607,131071,15583,8191,3061,103], 109, 524287⟩ = true := by decide +kernel

theorem s3091 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [262111,131071,15583,3061,751,103,19], 90, 262111⟩ = true := by decide +kernel

theorem s3093 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [210943,15583,8191,3061,751,19], 79, 210943⟩ = true := by decide +kernel

theorem s3095 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [401287,131071,16381,3061,751,19], 84, 401287⟩ = true := by decide +kernel

theorem s3096 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [210943,131071,16381,3061,751,487,19], 92, 210943⟩ = true := by decide +kernel

theorem s3103 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [12241,823,487,47,19], 51, 12241⟩ = true := by decide +kernel

theorem s3109 : ShapeChecker.valid (HotList128.window) (fun _ => true) 17 ⟨0, [33554167,12535807,1685503,524287,16381,6007,1951,19], 139, 33554167⟩ = true := by decide +kernel

theorem s3112 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [3995647,1685503,524287,131071,16381,6121,6007,19], 131, 3995647⟩ = true := by decide +kernel

theorem s3114 : ShapeChecker.valid (HotList128.window) (fun _ => true) 17 ⟨0, [2147483647,2147477503,67108351,16381,6121,6007,1951,823,19], 161, 2147483647⟩ = true := by decide +kernel

theorem s3116 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [2147483647,67108351,1048573,16381,6121,6007,1951,823,19], 150, 2147483647⟩ = true := by decide +kernel

theorem s3122 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [499423,8191,6121,6007,823,19], 80, 499423⟩ = true := by decide +kernel

theorem s3127 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [262111,131071,28537,24481,15607,823], 97, 262111⟩ = true := by decide +kernel

theorem s3141 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [16777183,7995391,210943,131071,16381,6143,4831,47], 135, 16777183⟩ = true := by decide +kernel

theorem s3143 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [16777183,210943,131071,16381,6143,4831,61,47], 118, 16777183⟩ = true := by decide +kernel

theorem s3145 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [499711,210943,131071,16381,6143,4831,47], 107, 499711⟩ = true := by decide +kernel

theorem s3147 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [25161727,4194271,154591,16381,103,61,47], 105, 25161727⟩ = true := by decide +kernel

theorem s3148 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [7995391,4194271,154591,16381,6143,103,47], 110, 7995391⟩ = true := by decide +kernel

theorem s3149 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [23982271,4194271,154591,16381,103,47], 99, 23982271⟩ = true := by decide +kernel

theorem s3151 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [7995391,154591,131071,16381,6143,103,47], 105, 7995391⟩ = true := by decide +kernel

theorem s3153 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [499711,131071,16381,6143,4831,103,47], 96, 499711⟩ = true := by decide +kernel

theorem s3155 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [1236727,524287,210943,16381,6143,61,47], 104, 1236727⟩ = true := by decide +kernel

theorem s3160 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [262111,210943,183487,154591,131071,24571], 111, 262111⟩ = true := by decide +kernel

theorem s3163 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [262111,210943,154591,131071,24571,61,47], 105, 262111⟩ = true := by decide +kernel

theorem s3165 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [262111,154591,131071,24571,103,61,47], 94, 262111⟩ = true := by decide +kernel

theorem s3168 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [131071,50263,24571,8191,4831,47], 87, 131071⟩ = true := by decide +kernel

theorem s3170 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [154591,24571,8191,103,61,47], 72, 154591⟩ = true := by decide +kernel

theorem s3174 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [1236727,524287,524221,131071,79087,61,47], 112, 1236727⟩ = true := by decide +kernel

theorem s3177 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [499711,262111,154591,131071,79087,47], 102, 499711⟩ = true := by decide +kernel

theorem s3179 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [499711,154591,131071,79087,8191,47], 97, 499711⟩ = true := by decide +kernel

theorem s3180 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [183487,154591,131071,79087,8191], 90, 183487⟩ = true := by decide +kernel

end SevenSegments
