import HotMain0002
import HotMain0003
import HotMain0004
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s232 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [1270531,1048447,524287,131071,63487,18541], 117, 1270531⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [2541061,1048447,524287,131071,63487,18541], 118, 2541061⟩, ⟨1, [2096893,1270531,524287,131071,63487,18541], 118, 2096893⟩, ⟨1, [2373247,1270531,1048447,524287,131071,63487], 124, 2373247⟩]
    (all_cons_true s229 (all_cons_true s230 (all_cons_true s231 rfl))) (by decide +kernel)

theorem s234 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [2373247,2096893,524287,131071,63487,1663,191], 123, 2373247⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [4194271,2373247,2096893,524287,63487,1663,191], 128, 4194271⟩]
    (all_cons_true s233 rfl) (by decide +kernel)

theorem s238 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [1270531,1048573,131071,63487,18541,8191], 111, 1270531⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [2541061,1048573,131071,63487,18541,8191], 112, 2541061⟩]
    (all_cons_true s237 rfl) (by decide +kernel)

theorem s246 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [1048447,524287,253951,131071,79823,18541,191], 121, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [2096893,524287,253951,131071,79823,18541,191], 122, 2096893⟩]
    (all_cons_true s245 rfl) (by decide +kernel)

theorem s252 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [131071,95231,18541,8191,1663,191], 88, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [262111,131071,95231,18541,1663,191], 93, 262111⟩]
    (all_cons_true s251 rfl) (by decide +kernel)

theorem s255 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [131071,18541,8191,1663,191,31], 78, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [253951,131071,18541,8191,1663,191], 91, 253951⟩]
    (all_cons_true s254 rfl) (by decide +kernel)

theorem s258 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [36671,8191,1663,127,73,31], 66, 36671⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [63487,36671,8191,1663,127,73], 77, 63487⟩]
    (all_cons_true s257 rfl) (by decide +kernel)

theorem s260 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [13577,8191,1663,191,127], 61, 13577⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [388111,13577,8191,1663], 65, 388111⟩]
    (all_cons_true s259 rfl) (by decide +kernel)

theorem s264 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [63487,6143,1663,191,127,73], 69, 63487⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [74167,63487,6143,1663,191], 72, 74167⟩]
    (all_cons_true s263 rfl) (by decide +kernel)

theorem s269 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [67108351,5084671,1048573,1048447,126943,24571,9343,127], 149, 67108351⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [536866807,5084671,1048573,1048447,126943,24571,9343,127], 152, 536866807⟩]
    (all_cons_true s268 rfl) (by decide +kernel)

theorem s275 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [16777183,1271167,786271,131071,126943,9343,8191,127], 140, 16777183⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [306151423,16777183,1271167,786271,131071,126943,8191,127], 155, 306151423⟩]
    (all_cons_true s274 rfl) (by decide +kernel)

theorem s283 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [4194271,524287,19861,9343,8191,6143,3967,127], 122, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16777183,4194271,19861,9343,8191,6143,3967,127], 127, 16777183⟩]
    (all_cons_true s282 rfl) (by decide +kernel)

theorem s290 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [5084671,2031103,786271,524287,131071,18541,16381], 136, 5084671⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16777183,5084671,2031103,786271,131071,18541,16381], 141, 16777183⟩]
    (all_cons_true s289 rfl) (by decide +kernel)

theorem s294 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [1048573,131071,24571,18541,16381,9931,3967], 114, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [2031103,1048573,131071,24571,18541,16381,9931], 123, 2031103⟩]
    (all_cons_true s293 rfl) (by decide +kernel)

theorem s301 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [131071,126943,24571,19861,18541,8191], 99, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [262111,131071,126943,24571,19861,18541], 104, 262111⟩]
    (all_cons_true s300 rfl) (by decide +kernel)

theorem s309 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [4746493,1048573,131071,63463,16381,6143,191,13], 122, 4746493⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [33548287,4746493,1048573,131071,63463,6143,191,13], 133, 33548287⟩]
    (all_cons_true s308 rfl) (by decide +kernel)

theorem s312 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [1572607,1048573,131071,63463,18541,16381,191,13], 122, 1572607⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [33548287,1572607,1048573,131071,63463,18541,191,13], 133, 33548287⟩]
    (all_cons_true s311 rfl) (by decide +kernel)

theorem s319 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [524287,131071,74167,63463,24571,16381,191,13], 117, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [786271,524287,131071,74167,63463,16381,191,13], 122, 786271⟩]
    (all_cons_true s318 rfl) (by decide +kernel)

theorem s326 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [524287,524221,388111,131071,63463,9343,6143,13], 128, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,524221,388111,131071,63463,9343,6143,13], 129, 1048573⟩]
    (all_cons_true s325 rfl) (by decide +kernel)

theorem s333 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [39727,9343,8191,7933,6143,127], 83, 39727⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,39727,9343,8191,7933,6143,127], 100, 131071⟩]
    (all_cons_true s332 rfl) (by decide +kernel)

theorem s336 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [74167,63463,9931,8191,6143], 80, 74167⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,74167,63463,9931,8191,6143], 97, 131071⟩]
    (all_cons_true s335 rfl) (by decide +kernel)

theorem s345 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [8191,7933,7591,6143,191,127], 75, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [242911,8191,7933,6143,191,127], 80, 242911⟩, ⟨0, [131071,8191,7933,7591,6143,191,127], 92, 131071⟩, ⟨0, [262111,7933,7591,6143,191,127], 80, 262111⟩]
    (all_cons_true s342 (all_cons_true s343 (all_cons_true s344 rfl))) (by decide +kernel)

theorem s348 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [131071,121453,24571,16381,3967,191,127], 98, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,131071,121453,24571,16381,3967,191,127], 117, 524287⟩]
    (all_cons_true s347 rfl) (by decide +kernel)

theorem s357 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [18771967,16777183,131071,63463,16381,127,73,13], 121, 18771967⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [33548287,18771967,16777183,131071,63463,127,73,13], 132, 33548287⟩]
    (all_cons_true s356 rfl) (by decide +kernel)

theorem s365 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [131071,63463,18541,8191,4583,13], 85, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [262111,131071,63463,18541,4583,13], 90, 262111⟩]
    (all_cons_true s364 rfl) (by decide +kernel)

theorem s371 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [7591,4583,3967,127], 53, 7591⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,7591,4583,3967,127], 66, 8191⟩]
    (all_cons_true s370 rfl) (by decide +kernel)

theorem s374 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [9931,9343,8191,7933,127], 70, 9931⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [19861,9343,8191,7933,127], 71, 19861⟩]
    (all_cons_true s373 rfl) (by decide +kernel)

theorem s381 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [16777183,4194271,52813,16381,3967,191,73], 112, 16777183⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [24373247,16777183,4194271,52813,16381,191,73], 123, 24373247⟩, ⟨1, [33548287,16777183,4194271,52813,3967,191,73], 123, 33548287⟩]
    (all_cons_true s379 (all_cons_true s380 rfl)) (by decide +kernel)

theorem s383 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [12123151,4194271,524287,52813,16381,73], 111, 12123151⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [16777183,12123151,4194271,52813,16381,73], 116, 16777183⟩]
    (all_cons_true s382 rfl) (by decide +kernel)

theorem s391 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [524287,126943,52813,16381,191,73], 90, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [9388031,524287,126943,52813,16381,73], 104, 9388031⟩, ⟨1, [16248703,524287,52813,16381,191,73], 97, 16248703⟩]
    (all_cons_true s389 (all_cons_true s390 rfl)) (by decide +kernel)

theorem s397 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [524287,131071,126943,9343,8191,3301,191], 109, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [896927,524287,131071,126943,8191,3301,191], 114, 896927⟩]
    (all_cons_true s396 rfl) (by decide +kernel)

theorem s402 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [524287,149503,131071,95203,52813,8191,191], 115, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [761623,524287,149503,131071,52813,8191,191], 118, 761623⟩]
    (all_cons_true s401 rfl) (by decide +kernel)

theorem s411 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [7933,3301,191,73], 49, 7933⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [26407,7933,191,73], 52, 26407⟩]
    (all_cons_true s410 rfl) (by decide +kernel)

theorem s415 : ShapeChecker.valid (HotList128.window) (fun _ => true) 17 ⟨0, [33554167,16777183,2096893,786271,52813,9343,191,31], 140, 33554167⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [260046847,33554167,16777183,2096893,786271,52813,9343,191], 163, 260046847⟩]
    (all_cons_true s414 rfl) (by decide +kernel)

theorem s427 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [16381,9343,6143,3301,191,31], 73, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [26407,16381,9343,6143,191,31], 76, 26407⟩]
    (all_cons_true s426 rfl) (by decide +kernel)

theorem s432 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [253951,131071,26407,9343,8191,4583], 97, 253951⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [507901,131071,26407,9343,8191,4583], 98, 507901⟩]
    (all_cons_true s431 rfl) (by decide +kernel)

theorem s443 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [1048573,131071,8191,1487,191,127,73,13], 94, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [97452031,1048573,131071,8191,191,127,73,13], 110, 97452031⟩, ⟨0, [99356671,1048573,131071,8191,1487,73,13], 106, 99356671⟩, ⟨0, [194880271,1048573,131071,191,127,73,13], 98, 194880271⟩, ⟨0, [109051903,1048573,131071,8191,1487,191,127,73], 117, 109051903⟩]
    (all_cons_true s439 (all_cons_true s440 (all_cons_true s441 (all_cons_true s442 rfl)))) (by decide +kernel)

theorem s446 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [97452031,1048447,524287,131071,191,127,73,13], 116, 97452031⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [2147483647,97452031,1048447,524287,131071,191,127,73,13], 147, 2147483647⟩, ⟨0, [872413567,97452031,1048447,131071,191,127,73], 123, 872413567⟩]
    (all_cons_true s444 (all_cons_true s445 rfl)) (by decide +kernel)

theorem s451 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [388111,131071,8191,1487,73,13], 78, 388111⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4194271,388111,8191,1487,73,13], 83, 4194271⟩]
    (all_cons_true s450 rfl) (by decide +kernel)

theorem s457 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [524287,524221,253951,149503,131071,1523,191,13], 121, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4194271,524287,524221,253951,149503,1523,191,13], 126, 4194271⟩]
    (all_cons_true s456 rfl) (by decide +kernel)

end SevenSegments
