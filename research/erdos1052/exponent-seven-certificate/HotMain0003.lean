import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s272 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [2096893,524287,131071,126943,24571,9931,9343,127], 131, 2096893⟩ = true := by decide +kernel

theorem s274 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [306151423,16777183,1271167,786271,131071,126943,8191,127], 155, 306151423⟩ = true := by decide +kernel

theorem s282 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [16777183,4194271,19861,9343,8191,6143,3967,127], 127, 16777183⟩ = true := by decide +kernel

theorem s289 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [16777183,5084671,2031103,786271,131071,18541,16381], 141, 16777183⟩ = true := by decide +kernel

theorem s293 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [2031103,1048573,131071,24571,18541,16381,9931], 123, 2031103⟩ = true := by decide +kernel

theorem s300 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [262111,131071,126943,24571,19861,18541], 104, 262111⟩ = true := by decide +kernel

theorem s308 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [33548287,4746493,1048573,131071,63463,6143,191,13], 133, 33548287⟩ = true := by decide +kernel

theorem s311 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [33548287,1572607,1048573,131071,63463,18541,191,13], 133, 33548287⟩ = true := by decide +kernel

theorem s318 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [786271,524287,131071,74167,63463,16381,191,13], 122, 786271⟩ = true := by decide +kernel

theorem s325 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [1048573,524221,388111,131071,63463,9343,6143,13], 129, 1048573⟩ = true := by decide +kernel

theorem s332 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [131071,39727,9343,8191,7933,6143,127], 100, 131071⟩ = true := by decide +kernel

theorem s335 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [131071,74167,63463,9931,8191,6143], 97, 131071⟩ = true := by decide +kernel

theorem s339 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [18541,8191,7933,6143,191,13], 73, 18541⟩ = true := by decide +kernel

theorem s342 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [242911,8191,7933,6143,191,127], 80, 242911⟩ = true := by decide +kernel

theorem s343 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [131071,8191,7933,7591,6143,191,127], 92, 131071⟩ = true := by decide +kernel

theorem s344 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [262111,7933,7591,6143,191,127], 80, 262111⟩ = true := by decide +kernel

theorem s347 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [524287,131071,121453,24571,16381,3967,191,127], 117, 524287⟩ = true := by decide +kernel

theorem s356 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [33548287,18771967,16777183,131071,63463,127,73,13], 132, 33548287⟩ = true := by decide +kernel

theorem s362 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [73327,16381,7933,127,73,13], 69, 73327⟩ = true := by decide +kernel

theorem s364 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [262111,131071,63463,18541,4583,13], 90, 262111⟩ = true := by decide +kernel

theorem s370 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [8191,7591,4583,3967,127], 66, 8191⟩ = true := by decide +kernel

theorem s373 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [19861,9343,8191,7933,127], 71, 19861⟩ = true := by decide +kernel

theorem s379 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [24373247,16777183,4194271,52813,16381,191,73], 123, 24373247⟩ = true := by decide +kernel

theorem s380 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨1, [33548287,16777183,4194271,52813,3967,191,73], 123, 33548287⟩ = true := by decide +kernel

theorem s382 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨1, [16777183,12123151,4194271,52813,16381,73], 116, 16777183⟩ = true := by decide +kernel

theorem s384 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [9388031,4194271,524287,52813,16381,3967,73], 121, 9388031⟩ = true := by decide +kernel

theorem s386 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [3145721,131071,52813,16381,3967,191,73], 103, 3145721⟩ = true := by decide +kernel

theorem s389 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [9388031,524287,126943,52813,16381,73], 104, 9388031⟩ = true := by decide +kernel

theorem s390 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [16248703,524287,52813,16381,191,73], 97, 16248703⟩ = true := by decide +kernel

theorem s396 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [896927,524287,131071,126943,8191,3301,191], 114, 896927⟩ = true := by decide +kernel

theorem s401 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [761623,524287,149503,131071,52813,8191,191], 118, 761623⟩ = true := by decide +kernel

theorem s410 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [26407,7933,191,73], 52, 26407⟩ = true := by decide +kernel

theorem s412 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [6143,3967,3301,191,73], 59, 6143⟩ = true := by decide +kernel

theorem s414 : ShapeChecker.valid (HotList128.window) (fun _ => true) 16 ⟨0, [260046847,33554167,16777183,2096893,786271,52813,9343,191], 163, 260046847⟩ = true := by decide +kernel

theorem s426 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [26407,16381,9343,6143,191,31], 76, 26407⟩ = true := by decide +kernel

theorem s431 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [507901,131071,26407,9343,8191,4583], 98, 507901⟩ = true := by decide +kernel

theorem s439 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [97452031,1048573,131071,8191,191,127,73,13], 110, 97452031⟩ = true := by decide +kernel

theorem s440 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [99356671,1048573,131071,8191,1487,73,13], 106, 99356671⟩ = true := by decide +kernel

theorem s441 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [194880271,1048573,131071,191,127,73,13], 98, 194880271⟩ = true := by decide +kernel

theorem s442 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [109051903,1048573,131071,8191,1487,191,127,73], 117, 109051903⟩ = true := by decide +kernel

end SevenSegments
