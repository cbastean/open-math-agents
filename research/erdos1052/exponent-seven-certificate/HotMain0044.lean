import HotMain0000
import HotMain0001
import HotMain0002
import HotMain0028
import HotMain0029
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s7 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨1, [65011447,33554167,524287,149503,16381,1663,191,127], 137, 65011447⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [81314047,65011447,33554167,524287,149503,16381,127], 145, 81314047⟩, ⟨1, [99356671,65011447,33554167,524287,149503,16381,1663], 149, 99356671⟩, ⟨1, [151895047,65011447,33554167,524287,16381,1663,191], 140, 151895047⟩, ⟨0, [75090503,65011447,33554167,524287,149503,1663,127], 140, 75090503⟩]
    (all_cons_true s3 (all_cons_true s4 (all_cons_true s5 (all_cons_true s6 rfl)))) (by decide +kernel)

theorem s22 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨1, [137437872127,2147483647,16777183,8126431,149503,16381,1663,191,127], 182, 137437872127⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [266286891007,137437872127,2147483647,16777183,149503,16381,1663,191,127], 197, 266286891007⟩, ⟨0, [206158430111,137437872127,16777183,8126431,149503,16381,1663,191,127], 187, 206158430111⟩, ⟨0, [167403061247,137437872127,2147483647,16777183,8126431,149503,16381,191,127], 207, 167403061247⟩, ⟨1, [333062340607,137437872127,2147483647,16777183,8126431,149503,16381,127], 202, 333062340607⟩, ⟨1, [406890411007,137437872127,2147483647,16777183,8126431,149503,1663], 192, 406890411007⟩, ⟨1, [252601464823,137437872127,2147483647,16777183,8126431,16381,191], 185, 252601464823⟩]
    (all_cons_true s16 (all_cons_true s17 (all_cons_true s18 (all_cons_true s19 (all_cons_true s20 (all_cons_true s21 rfl)))))) (by decide +kernel)

theorem s36 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨1, [33554167,33548287,8126431,524287,149503,1663,191,127], 145, 33554167⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [2147483647,33554167,33548287,8126431,524287,149503,1663,191,127], 176, 2147483647⟩]
    (all_cons_true s35 rfl) (by decide +kernel)

theorem s45 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [32505727,16777183,4194271,149503,16381,1663,191,127], 138, 32505727⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [33548287,32505727,16777183,4194271,149503,1663,191,127], 149, 33548287⟩]
    (all_cons_true s44 rfl) (by decide +kernel)

theorem s55 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨1, [2147483647,260045791,3405823,524287,149503,131071,16381,191,127], 173, 2147483647⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [3221219327,2147483647,260045791,3405823,149503,131071,16381,191,127], 184, 3221219327⟩, ⟨0, [2615672063,2147483647,260045791,524287,149503,131071,16381,191,127], 181, 2615672063⟩]
    (all_cons_true s53 (all_cons_true s54 rfl)) (by decide +kernel)

theorem s71 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [4657343,524287,253951,149503,131071,16381,1663], 127, 4657343⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8126431,4657343,524287,149503,131071,16381,1663], 132, 8126431⟩]
    (all_cons_true s70 rfl) (by decide +kernel)

theorem s82 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [507901,149503,131071,16381,1663,191,127], 103, 507901⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [4194271,507901,149503,16381,1663,191,127], 108, 4194271⟩, ⟨1, [3405823,507901,149503,131071,16381,191,127], 114, 3405823⟩]
    (all_cons_true s80 (all_cons_true s81 rfl)) (by decide +kernel)

theorem s89 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [3104887,1048573,149503,131071,16381,1663,31], 116, 3104887⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [3405823,3104887,1048573,149503,131071,16381,31], 127, 3405823⟩, ⟨1, [4194271,3104887,1048573,149503,16381,1663,31], 121, 4194271⟩]
    (all_cons_true s87 (all_cons_true s88 rfl)) (by decide +kernel)

theorem s103 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨1, [54493183,33554167,33548287,1048573,776221,507901,73], 151, 54493183⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [397425151,54493183,33554167,33548287,1048573,507901,73], 160, 397425151⟩, ⟨0, [326959097,33554167,33548287,1048573,776221,507901,73], 152, 326959097⟩]
    (all_cons_true s101 (all_cons_true s102 rfl)) (by decide +kernel)

theorem s111 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨1, [67108351,3405823,1048573,776221,507901,16381,73], 137, 67108351⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [153064063,67108351,3405823,1048573,776221,507901], 144, 153064063⟩]
    (all_cons_true s110 rfl) (by decide +kernel)

theorem s119 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [786431,524287,507901,388111,131071,16381,1663,73], 133, 786431⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,786431,507901,388111,131071,16381,1663,73], 134, 1048573⟩]
    (all_cons_true s118 rfl) (by decide +kernel)

theorem s125 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [524287,393143,388111,253951,131071,1663,73], 117, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [776221,524287,393143,253951,131071,1663,73], 118, 776221⟩, ⟨0, [1048573,393143,388111,253951,131071,1663,73], 118, 1048573⟩]
    (all_cons_true s123 (all_cons_true s124 rfl)) (by decide +kernel)

theorem s134 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨1, [33554167,8126431,524287,388111,242797,16381], 128, 33554167⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [65011447,33554167,524287,388111,242797,16381], 131, 65011447⟩]
    (all_cons_true s133 rfl) (by decide +kernel)

theorem s147 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [524287,507901,242797,131071,16381,191,127], 112, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1048573,507901,242797,131071,16381,191,127], 113, 1048573⟩]
    (all_cons_true s146 rfl) (by decide +kernel)

theorem s155 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨1, [33548287,1048573,776221,485593,131071,31], 116, 33548287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [67108351,33548287,1048573,776221,485593,31], 125, 67108351⟩]
    (all_cons_true s154 rfl) (by decide +kernel)

theorem s164 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [4194271,1048573,786431,253951,223087,16381,1663,127], 138, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8126431,4194271,1048573,786431,223087,16381,1663,127], 143, 8126431⟩]
    (all_cons_true s163 rfl) (by decide +kernel)

theorem s169 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [780287,524287,253951,223087,131071,16381,1663], 125, 780287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,780287,253951,223087,131071,16381,1663], 126, 1048573⟩]
    (all_cons_true s168 rfl) (by decide +kernel)

theorem s173 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [3405823,524287,507901,223087,131071,16381,127], 126, 3405823⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [4194271,3405823,524287,507901,223087,16381,127], 131, 4194271⟩]
    (all_cons_true s172 rfl) (by decide +kernel)

theorem s182 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [65011447,12484543,1270531,1048573,131071,16381,73], 136, 65011447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [67108351,65011447,12484543,1270531,1048573,16381,73], 145, 67108351⟩]
    (all_cons_true s181 rfl) (by decide +kernel)

theorem s195 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [524287,253951,74167,16381,1663,191], 96, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1048573,253951,74167,16381,1663,191], 97, 1048573⟩, ⟨1, [1270531,524287,253951,74167,16381], 98, 1270531⟩]
    (all_cons_true s193 (all_cons_true s194 rfl)) (by decide +kernel)

theorem s201 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [388111,63487,16381,1663,73], 76, 388111⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,388111,63487,16381,1663,73], 95, 524287⟩]
    (all_cons_true s200 rfl) (by decide +kernel)

theorem s206 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [131071,95231,16381,1663,191,127,73], 88, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,131071,95231,16381,1663,191,127,73], 107, 524287⟩]
    (all_cons_true s205 rfl) (by decide +kernel)

theorem s210 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [149503,16381,1663,191,127,31], 72, 149503⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [253951,149503,16381,1663,191,127], 85, 253951⟩]
    (all_cons_true s209 rfl) (by decide +kernel)

theorem s226 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [2096893,1048573,131071,63487,18541,1663,191], 117, 2096893⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [67108351,2096893,1048573,63487,18541,1663,191], 126, 67108351⟩, ⟨1, [54493183,2096893,1048573,131071,63487,18541,191], 132, 54493183⟩, ⟨1, [81314047,2096893,1048573,131071,63487,18541], 125, 81314047⟩]
    (all_cons_true s221 (all_cons_true s223 (all_cons_true s225 rfl))) (by decide +kernel)

theorem s235 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [2096893,524287,131071,63487,18541,1663,191], 116, 2096893⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [2373247,2096893,524287,131071,63487,1663,191], 123, 2373247⟩]
    (all_cons_true s234 rfl) (by decide +kernel)

theorem s239 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [1048573,131071,63487,18541,8191,1663,191], 109, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1270531,1048573,131071,63487,18541,8191], 111, 1270531⟩]
    (all_cons_true s238 rfl) (by decide +kernel)

theorem s247 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [524287,253951,131071,79823,18541,8191,191], 114, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,524287,253951,131071,79823,18541,191], 121, 1048447⟩]
    (all_cons_true s246 rfl) (by decide +kernel)

theorem s253 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [95231,18541,8191,1663,191], 71, 95231⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,95231,18541,8191,1663,191], 88, 131071⟩]
    (all_cons_true s252 rfl) (by decide +kernel)

theorem s265 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [6143,1663,191,127,73,31], 58, 6143⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [63487,6143,1663,191,127,73], 69, 63487⟩]
    (all_cons_true s264 rfl) (by decide +kernel)

theorem s270 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [5084671,1048573,1048447,131071,126943,24571,9343,127], 140, 5084671⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [67108351,5084671,1048573,1048447,126943,24571,9343,127], 149, 67108351⟩]
    (all_cons_true s269 rfl) (by decide +kernel)

theorem s276 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [1271167,786271,524287,131071,126943,9343,8191,127], 135, 1271167⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16777183,1271167,786271,131071,126943,9343,8191,127], 140, 16777183⟩]
    (all_cons_true s275 rfl) (by decide +kernel)

theorem s284 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [524287,131071,19861,9343,8191,6143,3967,127], 117, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4194271,524287,19861,9343,8191,6143,3967,127], 122, 4194271⟩]
    (all_cons_true s283 rfl) (by decide +kernel)

theorem s291 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [2031103,786271,524287,131071,18541,16381,9931], 127, 2031103⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [5084671,2031103,786271,524287,131071,18541,16381], 136, 5084671⟩]
    (all_cons_true s290 rfl) (by decide +kernel)

theorem s302 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [126943,24571,19861,18541,8191], 82, 126943⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,126943,24571,19861,18541,8191], 99, 131071⟩]
    (all_cons_true s301 rfl) (by decide +kernel)

theorem s310 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [2373247,1048573,131071,63463,16381,6143,191,13], 121, 2373247⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4746493,1048573,131071,63463,16381,6143,191,13], 122, 4746493⟩]
    (all_cons_true s309 rfl) (by decide +kernel)

theorem s320 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [131071,74167,63463,24571,16381,191,13], 98, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,131071,74167,63463,24571,16381,191,13], 117, 524287⟩]
    (all_cons_true s319 rfl) (by decide +kernel)

theorem s327 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [524221,388111,131071,63463,9343,6143,13], 109, 524221⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,524221,388111,131071,63463,9343,6143,13], 128, 524287⟩]
    (all_cons_true s326 rfl) (by decide +kernel)

theorem s337 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [63463,9931,8191,6143,127,73], 77, 63463⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [74167,63463,9931,8191,6143], 80, 74167⟩]
    (all_cons_true s336 rfl) (by decide +kernel)

theorem s346 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [7933,7591,6143,191,127], 62, 7933⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,7933,7591,6143,191,127], 75, 8191⟩]
    (all_cons_true s345 rfl) (by decide +kernel)

theorem s349 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [121453,24571,16381,3967,191,127], 81, 121453⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,121453,24571,16381,3967,191,127], 98, 131071⟩]
    (all_cons_true s348 rfl) (by decide +kernel)

end SevenSegments
