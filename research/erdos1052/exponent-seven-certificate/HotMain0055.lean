import HotMain0000
import HotMain0001
import HotMain0002
import HotMain0003
import HotMain0028
import HotMain0029
import HotMain0044
import HotMain0045
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s13 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [33554167,8126431,524287,149503,16381,1663,191,127], 134, 33554167⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [65011447,33554167,524287,149503,16381,1663,191,127], 137, 65011447⟩, ⟨1, [54493183,33554167,8126431,524287,149503,16381,191,127], 149, 54493183⟩, ⟨1, [81314047,33554167,8126431,524287,149503,16381,127], 142, 81314047⟩, ⟨1, [66572383,33554167,8126431,524287,149503,1663,191], 139, 66572383⟩]
    (all_cons_true s7 (all_cons_true s9 (all_cons_true s11 (all_cons_true s12 rfl)))) (by decide +kernel)

theorem s28 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨1, [2147483647,16777183,8126431,4194271,149503,16381,1663,191,127], 167, 2147483647⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [137437872127,2147483647,16777183,8126431,149503,16381,1663,191,127], 182, 137437872127⟩, ⟨1, [266286891007,2147483647,16777183,4194271,149503,16381,1663,191,127], 182, 266286891007⟩, ⟨0, [206158430111,16777183,8126431,4194271,149503,16381,1663,191,127], 172, 206158430111⟩, ⟨1, [333062340607,2147483647,16777183,8126431,4194271,149503,16381,127], 187, 333062340607⟩, ⟨1, [252601464823,2147483647,16777183,8126431,4194271,16381,191], 170, 252601464823⟩, ⟨0, [167403061247,2147483647,16777183,8126431,4194271,149503,16381,191,127], 192, 167403061247⟩]
    (all_cons_true s22 (all_cons_true s23 (all_cons_true s24 (all_cons_true s25 (all_cons_true s26 (all_cons_true s27 rfl)))))) (by decide +kernel)

theorem s40 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [33548287,8126431,4194271,524287,149503,1663,191,127], 142, 33548287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [33554167,33548287,8126431,524287,149503,1663,191,127], 145, 33554167⟩, ⟨1, [65011447,33548287,4194271,524287,149503,1663,191,127], 145, 65011447⟩, ⟨1, [54493183,33548287,8126431,4194271,524287,149503,191,127], 157, 54493183⟩]
    (all_cons_true s36 (all_cons_true s38 (all_cons_true s39 rfl))) (by decide +kernel)

theorem s47 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [16777183,4194271,253951,149503,16381,1663,191,127], 131, 16777183⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [32505727,16777183,4194271,149503,16381,1663,191,127], 138, 32505727⟩, ⟨1, [33548287,16777183,4194271,253951,149503,1663,191,127], 142, 33548287⟩]
    (all_cons_true s45 (all_cons_true s46 rfl)) (by decide +kernel)

theorem s58 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [260045791,3405823,524287,149503,131071,16381,191,127], 142, 260045791⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [2147483647,260045791,3405823,524287,149503,131071,16381,191,127], 173, 2147483647⟩, ⟨0, [2615672063,260045791,524287,149503,131071,16381,191,127], 150, 2615672063⟩, ⟨0, [3221219327,260045791,3405823,149503,131071,16381,191,127], 153, 3221219327⟩]
    (all_cons_true s55 (all_cons_true s56 (all_cons_true s57 rfl))) (by decide +kernel)

theorem s90 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [1048573,388111,149503,131071,16381,1663,31], 113, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [3104887,1048573,149503,131071,16381,1663,31], 116, 3104887⟩]
    (all_cons_true s89 rfl) (by decide +kernel)

theorem s104 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨1, [33554167,33548287,1048573,776221,507901,1663,73], 136, 33554167⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [54493183,33554167,33548287,1048573,776221,507901,73], 151, 54493183⟩]
    (all_cons_true s103 rfl) (by decide +kernel)

theorem s114 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨1, [3405823,1048573,776221,507901,131071,16381,73], 128, 3405823⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [67108351,3405823,1048573,776221,507901,16381,73], 137, 67108351⟩, ⟨1, [38273023,3405823,1048573,776221,507901,131071,16381], 147, 38273023⟩]
    (all_cons_true s111 (all_cons_true s113 rfl)) (by decide +kernel)

theorem s126 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [393143,388111,253951,131071,1663,73], 98, 393143⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,393143,388111,253951,131071,1663,73], 117, 524287⟩]
    (all_cons_true s125 rfl) (by decide +kernel)

theorem s136 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [8126431,4194271,524287,388111,242797,16381], 125, 8126431⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [33554167,8126431,524287,388111,242797,16381], 128, 33554167⟩, ⟨1, [33548287,8126431,4194271,524287,388111,242797], 136, 33548287⟩]
    (all_cons_true s134 (all_cons_true s135 rfl)) (by decide +kernel)

theorem s148 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [507901,242797,131071,16381,191,127], 93, 507901⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,507901,242797,131071,16381,191,127], 112, 524287⟩]
    (all_cons_true s147 rfl) (by decide +kernel)

theorem s156 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [1048573,776221,485593,131071,16381,31], 105, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [33548287,1048573,776221,485593,131071,31], 116, 33548287⟩]
    (all_cons_true s155 rfl) (by decide +kernel)

theorem s165 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [1048573,786431,253951,223087,131071,16381,1663,127], 133, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4194271,1048573,786431,253951,223087,16381,1663,127], 138, 4194271⟩]
    (all_cons_true s164 rfl) (by decide +kernel)

theorem s176 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [524287,507901,223087,131071,16381,1663,127], 115, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [3405823,524287,507901,223087,131071,16381,127], 126, 3405823⟩, ⟨0, [3145721,507901,223087,131071,16381,1663,127], 116, 3145721⟩, ⟨1, [4194271,524287,507901,223087,16381,1663,127], 120, 4194271⟩]
    (all_cons_true s173 (all_cons_true s174 (all_cons_true s175 rfl))) (by decide +kernel)

theorem s183 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [12484543,8126431,1270531,1048573,131071,16381,73], 133, 12484543⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [65011447,12484543,1270531,1048573,131071,16381,73], 136, 65011447⟩]
    (all_cons_true s182 rfl) (by decide +kernel)

theorem s196 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [253951,74167,16381,1663,191], 77, 253951⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,253951,74167,16381,1663,191], 96, 524287⟩]
    (all_cons_true s195 rfl) (by decide +kernel)

theorem s203 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [63487,16381,1663,191,127,73], 72, 63487⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [388111,63487,16381,1663,73], 76, 388111⟩, ⟨1, [524287,63487,16381,1663,191,127,73], 91, 524287⟩]
    (all_cons_true s201 (all_cons_true s202 rfl)) (by decide +kernel)

theorem s207 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [95231,16381,1663,191,127,73], 71, 95231⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,95231,16381,1663,191,127,73], 88, 131071⟩]
    (all_cons_true s206 rfl) (by decide +kernel)

theorem s228 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [1048573,1048447,131071,63487,18541,1663,191], 116, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [2096893,1048573,131071,63487,18541,1663,191], 117, 2096893⟩, ⟨1, [4194271,1048573,1048447,63487,18541,1663,191], 121, 4194271⟩]
    (all_cons_true s226 (all_cons_true s227 rfl)) (by decide +kernel)

theorem s248 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [253951,131071,79823,18541,8191,191], 95, 253951⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,253951,131071,79823,18541,8191,191], 114, 524287⟩]
    (all_cons_true s247 rfl) (by decide +kernel)

theorem s271 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [1048573,1048447,131071,126943,24571,9931,9343,127], 131, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [5084671,1048573,1048447,131071,126943,24571,9343,127], 140, 5084671⟩]
    (all_cons_true s270 rfl) (by decide +kernel)

theorem s277 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [786271,524287,131071,126943,9931,9343,8191,127], 128, 786271⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1271167,786271,524287,131071,126943,9343,8191,127], 135, 1271167⟩]
    (all_cons_true s276 rfl) (by decide +kernel)

theorem s285 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [131071,19861,9343,8191,6143,3967,127], 98, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,131071,19861,9343,8191,6143,3967,127], 117, 524287⟩]
    (all_cons_true s284 rfl) (by decide +kernel)

theorem s292 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [786271,524287,131071,18541,16381,9931,3967], 118, 786271⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [2031103,786271,524287,131071,18541,16381,9931], 127, 2031103⟩]
    (all_cons_true s291 rfl) (by decide +kernel)

theorem s303 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [24571,19861,18541,8191,3967], 77, 24571⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [126943,24571,19861,18541,8191], 82, 126943⟩]
    (all_cons_true s302 rfl) (by decide +kernel)

theorem s313 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [1048573,131071,63463,18541,16381,6143,191,13], 114, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [2373247,1048573,131071,63463,16381,6143,191,13], 121, 2373247⟩, ⟨0, [1572607,1048573,131071,63463,18541,16381,191,13], 122, 1572607⟩]
    (all_cons_true s310 (all_cons_true s312 rfl)) (by decide +kernel)

theorem s321 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [74167,63463,24571,16381,191,13], 81, 74167⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,74167,63463,24571,16381,191,13], 98, 131071⟩]
    (all_cons_true s320 rfl) (by decide +kernel)

theorem s328 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [388111,262111,131071,63463,9343,6143,13], 108, 388111⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524221,388111,131071,63463,9343,6143,13], 109, 524221⟩]
    (all_cons_true s327 rfl) (by decide +kernel)

theorem s338 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [9931,8191,7933,6143,127,73], 74, 9931⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [63463,9931,8191,6143,127,73], 77, 63463⟩]
    (all_cons_true s337 rfl) (by decide +kernel)

theorem s350 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [60727,24571,16381,3967,191,127], 80, 60727⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [121453,24571,16381,3967,191,127], 81, 121453⟩]
    (all_cons_true s349 rfl) (by decide +kernel)

theorem s359 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [524287,131071,63463,16381,4583,127,73,13], 104, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16777183,131071,63463,16381,4583,127,73,13], 109, 16777183⟩]
    (all_cons_true s358 rfl) (by decide +kernel)

theorem s367 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [18541,8191,7933,4583,13], 65, 18541⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [63463,18541,8191,4583,13], 68, 63463⟩]
    (all_cons_true s366 rfl) (by decide +kernel)

theorem s376 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [8191,7933,191,127,73,13], 61, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [9343,8191,7933,191,127,13], 68, 9343⟩]
    (all_cons_true s375 rfl) (by decide +kernel)

theorem s387 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [524287,131071,52813,16381,3967,191,73], 102, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [4194271,524287,52813,16381,3967,191,73], 107, 4194271⟩, ⟨0, [3145721,131071,52813,16381,3967,191,73], 103, 3145721⟩]
    (all_cons_true s385 (all_cons_true s386 rfl)) (by decide +kernel)

theorem s399 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [126943,9343,8191,3301,191], 73, 126943⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [131071,126943,9343,8191,3301,191], 90, 131071⟩]
    (all_cons_true s398 rfl) (by decide +kernel)

theorem s404 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [131071,95203,52813,8191,191,73], 85, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [149503,131071,95203,52813,8191,191], 96, 149503⟩]
    (all_cons_true s403 rfl) (by decide +kernel)

theorem s417 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [4194271,2096893,786271,524287,52813,9343,191,31], 132, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16777183,4194271,2096893,786271,52813,9343,191,31], 137, 16777183⟩]
    (all_cons_true s416 rfl) (by decide +kernel)

theorem s434 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [26407,9343,8191,4583,31], 67, 26407⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,26407,9343,8191,4583,31], 84, 131071⟩]
    (all_cons_true s433 rfl) (by decide +kernel)

theorem s449 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [524287,131071,8191,1487,191,127,73,13], 93, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,131071,8191,1487,191,127,73,13], 94, 1048573⟩, ⟨0, [1048447,524287,131071,1487,191,127,73,13], 100, 1048447⟩]
    (all_cons_true s443 (all_cons_true s448 rfl)) (by decide +kernel)

theorem s459 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [262111,253951,149503,131071,1523,191,13], 101, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524221,253951,149503,131071,1523,191,13], 102, 524221⟩]
    (all_cons_true s458 rfl) (by decide +kernel)

end SevenSegments
