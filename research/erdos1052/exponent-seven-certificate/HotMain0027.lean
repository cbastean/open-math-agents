import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s3337 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [1951,1087,313,127,13], 49, 1951⟩ = true := by decide +kernel

theorem s3339 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [487,313,127,17,13], 41, 487⟩ = true := by decide +kernel

theorem s3345 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [160183,131071,823,67,31], 64, 160183⟩ = true := by decide +kernel

theorem s3347 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [110281,20023,31], 45, 110281⟩ = true := by decide +kernel

theorem s3350 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [41941,16381,3967,823], 60, 41941⟩ = true := by decide +kernel

theorem s3355 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [274423,131071,20023,16381,991,103], 89, 274423⟩ = true := by decide +kernel

theorem s3365 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [33548287,8123383,1048573,131071,110281,631,127], 127, 33548287⟩ = true := by decide +kernel

theorem s3377 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [7927,2143,631,127,103], 56, 7927⟩ = true := by decide +kernel

theorem s3387 : ShapeChecker.valid (HotList128.window) (fun _ => true) 37 ⟨2, [31,13,5], 23, 31⟩ = true := by decide +kernel

theorem s3389 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [524287,217201,131071,18541,8191,17], 94, 524287⟩ = true := by decide +kernel

theorem s3391 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [524287,262111,131071,18541,487,223,17], 98, 524287⟩ = true := by decide +kernel

theorem s3395 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [1048447,524287,15583,223,127,73,17], 87, 1048447⟩ = true := by decide +kernel

theorem s3398 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [16381,487,223,127,73,17], 57, 16381⟩ = true := by decide +kernel

theorem s3401 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [262111,228223,131071,9343,1951,1087,127], 103, 262111⟩ = true := by decide +kernel

theorem s3405 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [18541,15607,8191,1783,1087], 71, 18541⟩ = true := by decide +kernel

theorem s3412 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [262111,28663,4327,1951,127,73], 78, 262111⟩ = true := by decide +kernel

theorem s3418 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [69247,16381,1021,127,61], 62, 69247⟩ = true := by decide +kernel

theorem s3420 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [15493,8191,1021,541], 55, 15493⟩ = true := by decide +kernel

theorem s3427 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [2143,1783,127,61,37], 49, 2143⟩ = true := by decide +kernel

theorem s3437 : ShapeChecker.valid (HotList128.window) (fun _ => true) 38 ⟨2, [19,7], 19, 19⟩ = true := by decide +kernel

end SevenSegments
