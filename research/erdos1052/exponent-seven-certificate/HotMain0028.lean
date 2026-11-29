import HotMain0000
import HotMain0001
import HotMain0002
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s3 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨1, [81314047,65011447,33554167,524287,149503,16381,127], 145, 81314047⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1073733343,81314047,65011447,524287,149503,16381,127], 150, 1073733343⟩, ⟨0, [805304831,81314047,65011447,33554167,149503,16381,127], 154, 805304831⟩]
    (all_cons_true s1 (all_cons_true s2 rfl)) (by decide +kernel)

theorem s9 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨1, [54493183,33554167,8126431,524287,149503,16381,191,127], 149, 54493183⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [151895047,54493183,33554167,8126431,524287,16381,191], 152, 151895047⟩]
    (all_cons_true s8 rfl) (by decide +kernel)

theorem s11 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨1, [81314047,33554167,8126431,524287,149503,16381,127], 142, 81314047⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [151895047,81314047,33554167,8126431,524287,16381], 145, 151895047⟩]
    (all_cons_true s10 rfl) (by decide +kernel)

theorem s16 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨1, [266286891007,137437872127,2147483647,16777183,149503,16381,1663,191,127], 197, 266286891007⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [333062340607,266286891007,137437872127,2147483647,16777183,149503,16381,127], 217, 333062340607⟩, ⟨1, [406890411007,266286891007,137437872127,2147483647,16777183,149503,1663], 207, 406890411007⟩]
    (all_cons_true s14 (all_cons_true s15 rfl)) (by decide +kernel)

theorem s35 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨1, [2147483647,33554167,33548287,8126431,524287,149503,1663,191,127], 176, 2147483647⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [204546202031,2147483647,33548287,8126431,524287,149503,1663,191], 180, 204546202031⟩, ⟨1, [266286891007,2147483647,33554167,33548287,524287,149503,1663,191,127], 191, 266286891007⟩, ⟨0, [206158430111,33554167,33548287,8126431,524287,149503,1663,191,127], 181, 206158430111⟩, ⟨0, [167403061247,2147483647,33554167,33548287,8126431,524287,149503,191,127], 201, 167403061247⟩, ⟨1, [252601464823,2147483647,33554167,33548287,8126431,524287,191], 179, 252601464823⟩]
    (all_cons_true s30 (all_cons_true s31 (all_cons_true s32 (all_cons_true s33 (all_cons_true s34 rfl))))) (by decide +kernel)

theorem s38 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨1, [65011447,33548287,4194271,524287,149503,1663,191,127], 145, 65011447⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [81314047,65011447,33548287,4194271,524287,149503,127], 153, 81314047⟩]
    (all_cons_true s37 rfl) (by decide +kernel)

theorem s44 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨1, [33548287,32505727,16777183,4194271,149503,1663,191,127], 149, 33548287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [33554167,33548287,32505727,16777183,149503,1663,191,127], 152, 33554167⟩]
    (all_cons_true s43 rfl) (by decide +kernel)

theorem s53 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [3221219327,2147483647,260045791,3405823,149503,131071,16381,191,127], 184, 3221219327⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8321465311,3221219327,2147483647,3405823,149503,131071,16381,191,127], 189, 8321465311⟩]
    (all_cons_true s52 rfl) (by decide +kernel)

theorem s60 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [229636607,8126431,3405823,524287,131071,16381,191,127], 146, 229636607⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [2147483647,229636607,8126431,3405823,524287,131071,16381,191,127], 177, 2147483647⟩]
    (all_cons_true s59 rfl) (by decide +kernel)

theorem s63 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [16777183,3405823,253951,149503,131071,16381,191,127], 137, 16777183⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [32505727,16777183,3405823,149503,131071,16381,191,127], 144, 32505727⟩]
    (all_cons_true s62 rfl) (by decide +kernel)

theorem s68 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [8126431,524287,149503,131071,16381,1663,191,127], 126, 8126431⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [16252861,524287,149503,131071,16381,1663,191,127], 127, 16252861⟩, ⟨1, [16777183,8126431,149503,131071,16381,1663,191,127], 131, 16777183⟩, ⟨0, [9388031,8126431,524287,149503,131071,16381,1663,127], 140, 9388031⟩]
    (all_cons_true s65 (all_cons_true s66 (all_cons_true s67 rfl))) (by decide +kernel)

theorem s70 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [8126431,4657343,524287,149503,131071,16381,1663], 132, 8126431⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16777183,8126431,4657343,149503,131071,16381,1663], 137, 16777183⟩]
    (all_cons_true s69 rfl) (by decide +kernel)

theorem s73 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [3145721,253951,149503,131071,16381,1663,191,127], 122, 3145721⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [32505727,3145721,149503,131071,16381,1663,191,127], 129, 32505727⟩]
    (all_cons_true s72 rfl) (by decide +kernel)

theorem s80 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [4194271,507901,149503,16381,1663,191,127], 108, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [33548287,4194271,507901,149503,1663,191,127], 119, 33548287⟩, ⟨0, [12189623,4194271,149503,16381,1663,191,127], 111, 12189623⟩, ⟨1, [33554167,507901,149503,16381,1663,191,127], 111, 33554167⟩]
    (all_cons_true s77 (all_cons_true s78 (all_cons_true s79 rfl))) (by decide +kernel)

theorem s84 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [786431,253951,149503,131071,16381,1663,191,127], 120, 786431⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1270531,786431,253951,149503,131071,16381,127], 122, 1270531⟩]
    (all_cons_true s83 rfl) (by decide +kernel)

theorem s87 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [3405823,3104887,1048573,149503,131071,16381,31], 127, 3405823⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [6209773,3405823,1048573,149503,131071,16381,31], 128, 6209773⟩]
    (all_cons_true s86 rfl) (by decide +kernel)

theorem s93 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [776221,524287,149503,131071,16381,1663,31], 113, 776221⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [4194271,776221,524287,149503,16381,1663,31], 118, 4194271⟩, ⟨1, [3405823,776221,524287,149503,131071,16381,31], 124, 3405823⟩]
    (all_cons_true s91 (all_cons_true s92 rfl)) (by decide +kernel)

theorem s101 : ShapeChecker.valid (HotList128.window) (fun _ => true) 17 ⟨1, [397425151,54493183,33554167,33548287,1048573,507901,73], 160, 397425151⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1073733343,397425151,54493183,33548287,1048573,507901,73], 165, 1073733343⟩]
    (all_cons_true s100 rfl) (by decide +kernel)

theorem s107 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨1, [33554167,1048573,776221,507901,16381,1663,73], 125, 33554167⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [38273023,33554167,1048573,776221,507901,16381,1663], 144, 38273023⟩]
    (all_cons_true s106 rfl) (by decide +kernel)

theorem s110 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨1, [153064063,67108351,3405823,1048573,776221,507901], 144, 153064063⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [397425151,153064063,67108351,3405823,1048573,507901], 153, 397425151⟩]
    (all_cons_true s109 rfl) (by decide +kernel)

theorem s113 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨1, [38273023,3405823,1048573,776221,507901,131071,16381], 147, 38273023⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [397425151,38273023,3405823,1048573,507901,131071,16381], 156, 397425151⟩]
    (all_cons_true s112 rfl) (by decide +kernel)

theorem s118 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [1048573,786431,507901,388111,131071,16381,1663,73], 134, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [3405823,1048573,786431,507901,388111,131071,16381,73], 145, 3405823⟩]
    (all_cons_true s117 rfl) (by decide +kernel)

theorem s123 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [776221,524287,393143,253951,131071,1663,73], 118, 776221⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [3405823,776221,524287,393143,253951,131071,73], 129, 3405823⟩]
    (all_cons_true s122 rfl) (by decide +kernel)

theorem s128 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [524287,388111,253951,131071,16381,1663,73], 114, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [776221,524287,253951,131071,16381,1663,73], 115, 776221⟩]
    (all_cons_true s127 rfl) (by decide +kernel)

theorem s133 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨1, [65011447,33554167,524287,388111,242797,16381], 131, 65011447⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [198712831,65011447,33554167,524287,242797,16381], 140, 198712831⟩]
    (all_cons_true s132 rfl) (by decide +kernel)

theorem s146 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [1048573,507901,242797,131071,16381,191,127], 113, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [33548287,1048573,507901,242797,131071,191,127], 124, 33548287⟩, ⟨1, [33292033,1048573,507901,242797,16381,191], 114, 33292033⟩]
    (all_cons_true s144 (all_cons_true s145 rfl)) (by decide +kernel)

theorem s150 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [485593,253951,131071,16381,191,127], 93, 485593⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,485593,253951,131071,16381,191,127], 112, 524287⟩]
    (all_cons_true s149 rfl) (by decide +kernel)

theorem s154 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨1, [67108351,33548287,1048573,776221,485593,31], 125, 67108351⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [260046847,67108351,33548287,1048573,776221,485593], 148, 260046847⟩]
    (all_cons_true s153 rfl) (by decide +kernel)

theorem s163 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [8126431,4194271,1048573,786431,223087,16381,1663,127], 143, 8126431⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [33554167,8126431,1048573,786431,223087,16381,1663,127], 146, 33554167⟩]
    (all_cons_true s162 rfl) (by decide +kernel)

theorem s168 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [1048573,780287,253951,223087,131071,16381,1663], 126, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4194271,1048573,780287,253951,223087,16381,1663], 131, 4194271⟩]
    (all_cons_true s167 rfl) (by decide +kernel)

theorem s172 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [4194271,3405823,524287,507901,223087,16381,127], 131, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [16777183,4194271,3405823,507901,223087,16381,127], 136, 16777183⟩]
    (all_cons_true s171 rfl) (by decide +kernel)

theorem s181 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [67108351,65011447,12484543,1270531,1048573,16381,73], 145, 67108351⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [153064063,67108351,65011447,12484543,1270531,1048573], 152, 153064063⟩]
    (all_cons_true s180 rfl) (by decide +kernel)

theorem s193 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [1048573,253951,74167,16381,1663,191], 97, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6291437,253951,74167,16381,1663,191], 98, 6291437⟩]
    (all_cons_true s192 rfl) (by decide +kernel)

theorem s200 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [524287,388111,63487,16381,1663,73], 95, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [3145721,388111,63487,16381,1663,73], 96, 3145721⟩, ⟨1, [3104887,524287,63487,16381,1663,73], 98, 3104887⟩]
    (all_cons_true s198 (all_cons_true s199 rfl)) (by decide +kernel)

theorem s205 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [524287,131071,95231,16381,1663,191,127,73], 107, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4194271,524287,95231,16381,1663,191,127,73], 112, 4194271⟩]
    (all_cons_true s204 rfl) (by decide +kernel)

theorem s209 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [253951,149503,16381,1663,191,127], 85, 253951⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [388111,253951,149503,16381,1663], 89, 388111⟩]
    (all_cons_true s208 rfl) (by decide +kernel)

theorem s212 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [79823,16381,191,127,73,31], 65, 79823⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [253951,79823,16381,191,127,73], 78, 253951⟩]
    (all_cons_true s211 rfl) (by decide +kernel)

theorem s221 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [67108351,2096893,1048573,63487,18541,1663,191], 126, 67108351⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [151887871,67108351,2096893,1048573,63487,1663,191], 139, 151887871⟩, ⟨0, [195032063,67108351,2096893,1048573,18541,1663,191], 136, 195032063⟩, ⟨0, [163479551,67108351,2096893,1048573,63487,18541,191], 141, 163479551⟩, ⟨1, [536866807,2096893,1048573,63487,18541,1663,191], 129, 536866807⟩]
    (all_cons_true s217 (all_cons_true s218 (all_cons_true s219 (all_cons_true s220 rfl)))) (by decide +kernel)

theorem s223 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [54493183,2096893,1048573,131071,63487,18541,191], 132, 54493183⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [326959097,2096893,1048573,131071,63487,18541,191], 133, 326959097⟩]
    (all_cons_true s222 rfl) (by decide +kernel)

theorem s225 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [81314047,2096893,1048573,131071,63487,18541], 125, 81314047⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [151887871,81314047,2096893,1048573,131071,63487], 138, 151887871⟩]
    (all_cons_true s224 rfl) (by decide +kernel)

end SevenSegments
