import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s3186 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [131071,31231,13183,9661,8191,47], 88, 131071⟩ = true := by decide +kernel

theorem s3189 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [16381,9661,103,61,47], 56, 16381⟩ = true := by decide +kernel

theorem s3191 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [11467,8191,4831,103], 56, 11467⟩ = true := by decide +kernel

theorem s3194 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [8191,2927,151,103,47], 53, 8191⟩ = true := by decide +kernel

theorem s3196 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨1, [28387,1951,103], 43, 28387⟩ = true := by decide +kernel

theorem s3198 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [1811,103,61,47], 38, 1811⟩ = true := by decide +kernel

theorem s3199 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [3623,103,61,47], 39, 3623⟩ = true := by decide +kernel

theorem s3201 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [1048573,524221,131071,29023,6007,103,61], 105, 1048573⟩ = true := by decide +kernel

theorem s3205 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [1048573,1048447,210943,131071,29023,6007,61], 117, 1048573⟩ = true := by decide +kernel

theorem s3211 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [131071,31231,8191,6007,907,103], 83, 131071⟩ = true := by decide +kernel

theorem s3216 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [823,751,227,61], 42, 823⟩ = true := by decide +kernel

theorem s3219 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [131071,31231,19423,13183,8191,191,47], 95, 131071⟩ = true := by decide +kernel

theorem s3223 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [11467,8191,607,191,103], 59, 11467⟩ = true := by decide +kernel

theorem s3226 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [823,191,61,47,19], 42, 823⟩ = true := by decide +kernel

theorem s3228 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [131071,19423,15583,9871,8191,6007], 93, 131071⟩ = true := by decide +kernel

theorem s3236 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [823,751,607,487], 48, 823⟩ = true := by decide +kernel

theorem s3239 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [563,487,103,19], 38, 563⟩ = true := by decide +kernel

theorem s3241 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [823,607,281,61], 42, 823⟩ = true := by decide +kernel

theorem s3245 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [925663,524287,524221,499711,131071,127,47,13], 119, 925663⟩ = true := by decide +kernel

theorem s3249 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [625663,524287,524221,131071,28927,127,61], 111, 625663⟩ = true := by decide +kernel

theorem s3253 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [1048447,524287,366973,131071,28927,127,13], 109, 1048447⟩ = true := by decide +kernel

theorem s3258 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [101503,28927,8191,127,47], 66, 101503⟩ = true := by decide +kernel

theorem s3259 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [57853,8191,127,61,47,13], 60, 57853⟩ = true := by decide +kernel

theorem s3260 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [262111,28927,127,61,47,13], 64, 262111⟩ = true := by decide +kernel

theorem s3262 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [131071,31231,8191,127,113,47,13], 77, 131071⟩ = true := by decide +kernel

theorem s3268 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [8191,991,823,751,191,151,127], 73, 8191⟩ = true := by decide +kernel

theorem s3277 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [607,283,127,103,61], 46, 607⟩ = true := by decide +kernel

theorem s3282 : ShapeChecker.valid (HotList128.window) (fun _ => true) 33 ⟨2, [127,103,61,19], 36, 127⟩ = true := by decide +kernel

theorem s3286 : ShapeChecker.valid (HotList128.window) (fun _ => true) 32 ⟨1, [127,103,73,47], 36, 127⟩ = true := by decide +kernel

theorem s3292 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [4194271,524287,524221,40063,13183,61,17], 108, 4194271⟩ = true := by decide +kernel

theorem s3295 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [1114111,524287,262111,131071,40063,13183,61], 118, 1114111⟩ = true := by decide +kernel

theorem s3297 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [524287,499711,262111,131071,40063,13183,17], 115, 524287⟩ = true := by decide +kernel

theorem s3300 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [499711,131071,40063,13183,8191,17], 91, 499711⟩ = true := by decide +kernel

theorem s3304 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [40063,16381,103,61,17], 55, 40063⟩ = true := by decide +kernel

theorem s3308 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [823,487,157,17], 39, 823⟩ = true := by decide +kernel

theorem s3311 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [524221,499423,131071,823,127,79,17], 91, 524221⟩ = true := by decide +kernel

theorem s3314 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [499423,131071,8191,823,127,79,17], 85, 499423⟩ = true := by decide +kernel

theorem s3316 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [262111,80263,15607,823,17], 71, 262111⟩ = true := by decide +kernel

theorem s3319 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [1048573,131071,80263,16381,1951,823,17], 101, 1048573⟩ = true := by decide +kernel

theorem s3329 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [3405823,1048573,262111,131071,2503,1087,127,61], 120, 3405823⟩ = true := by decide +kernel

end SevenSegments
