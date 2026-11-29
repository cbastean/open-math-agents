import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s1 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨1, [1073733343,81314047,65011447,524287,149503,16381,127], 150, 1073733343⟩ = true := by decide +kernel

theorem s2 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [805304831,81314047,65011447,33554167,149503,16381,127], 154, 805304831⟩ = true := by decide +kernel

theorem s4 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨1, [99356671,65011447,33554167,524287,149503,16381,1663], 149, 99356671⟩ = true := by decide +kernel

theorem s5 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨1, [151895047,65011447,33554167,524287,16381,1663,191], 140, 151895047⟩ = true := by decide +kernel

theorem s6 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [75090503,65011447,33554167,524287,149503,1663,127], 140, 75090503⟩ = true := by decide +kernel

theorem s8 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨1, [151895047,54493183,33554167,8126431,524287,16381,191], 152, 151895047⟩ = true := by decide +kernel

theorem s10 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨1, [151895047,81314047,33554167,8126431,524287,16381], 145, 151895047⟩ = true := by decide +kernel

theorem s12 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨1, [66572383,33554167,8126431,524287,149503,1663,191], 139, 66572383⟩ = true := by decide +kernel

theorem s14 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨1, [333062340607,266286891007,137437872127,2147483647,16777183,149503,16381,127], 217, 333062340607⟩ = true := by decide +kernel

theorem s15 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨1, [406890411007,266286891007,137437872127,2147483647,16777183,149503,1663], 207, 406890411007⟩ = true := by decide +kernel

theorem s17 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [206158430111,137437872127,16777183,8126431,149503,16381,1663,191,127], 187, 206158430111⟩ = true := by decide +kernel

theorem s18 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [167403061247,137437872127,2147483647,16777183,8126431,149503,16381,191,127], 207, 167403061247⟩ = true := by decide +kernel

theorem s19 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨1, [333062340607,137437872127,2147483647,16777183,8126431,149503,16381,127], 202, 333062340607⟩ = true := by decide +kernel

theorem s20 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨1, [406890411007,137437872127,2147483647,16777183,8126431,149503,1663], 192, 406890411007⟩ = true := by decide +kernel

theorem s21 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨1, [252601464823,137437872127,2147483647,16777183,8126431,16381,191], 185, 252601464823⟩ = true := by decide +kernel

theorem s23 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨1, [266286891007,2147483647,16777183,4194271,149503,16381,1663,191,127], 182, 266286891007⟩ = true := by decide +kernel

theorem s24 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [206158430111,16777183,8126431,4194271,149503,16381,1663,191,127], 172, 206158430111⟩ = true := by decide +kernel

theorem s25 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨1, [333062340607,2147483647,16777183,8126431,4194271,149503,16381,127], 187, 333062340607⟩ = true := by decide +kernel

theorem s26 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨1, [252601464823,2147483647,16777183,8126431,4194271,16381,191], 170, 252601464823⟩ = true := by decide +kernel

theorem s27 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [167403061247,2147483647,16777183,8126431,4194271,149503,16381,191,127], 192, 167403061247⟩ = true := by decide +kernel

theorem s30 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [204546202031,2147483647,33548287,8126431,524287,149503,1663,191], 180, 204546202031⟩ = true := by decide +kernel

theorem s31 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨1, [266286891007,2147483647,33554167,33548287,524287,149503,1663,191,127], 191, 266286891007⟩ = true := by decide +kernel

theorem s32 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [206158430111,33554167,33548287,8126431,524287,149503,1663,191,127], 181, 206158430111⟩ = true := by decide +kernel

theorem s33 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [167403061247,2147483647,33554167,33548287,8126431,524287,149503,191,127], 201, 167403061247⟩ = true := by decide +kernel

theorem s34 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨1, [252601464823,2147483647,33554167,33548287,8126431,524287,191], 179, 252601464823⟩ = true := by decide +kernel

theorem s37 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨1, [81314047,65011447,33548287,4194271,524287,149503,127], 153, 81314047⟩ = true := by decide +kernel

theorem s39 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨1, [54493183,33548287,8126431,4194271,524287,149503,191,127], 157, 54493183⟩ = true := by decide +kernel

theorem s41 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [54493183,8126431,4194271,524287,149503,16381,191,127], 146, 54493183⟩ = true := by decide +kernel

theorem s43 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨1, [33554167,33548287,32505727,16777183,149503,1663,191,127], 152, 33554167⟩ = true := by decide +kernel

theorem s46 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [33548287,16777183,4194271,253951,149503,1663,191,127], 142, 33548287⟩ = true := by decide +kernel

theorem s48 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [12189647,4194271,524287,149503,16381,1663,191,127], 130, 12189647⟩ = true := by decide +kernel

theorem s49 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [6758431,4194271,524287,253951,149503,16381,191], 131, 6758431⟩ = true := by decide +kernel

theorem s50 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [32505727,4194271,524287,149503,16381,1663,191,127], 133, 32505727⟩ = true := by decide +kernel

theorem s52 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [8321465311,3221219327,2147483647,3405823,149503,131071,16381,191,127], 189, 8321465311⟩ = true := by decide +kernel

theorem s54 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [2615672063,2147483647,260045791,524287,149503,131071,16381,191,127], 181, 2615672063⟩ = true := by decide +kernel

theorem s56 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [2615672063,260045791,524287,149503,131071,16381,191,127], 150, 2615672063⟩ = true := by decide +kernel

theorem s57 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [3221219327,260045791,3405823,149503,131071,16381,191,127], 153, 3221219327⟩ = true := by decide +kernel

theorem s59 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [2147483647,229636607,8126431,3405823,524287,131071,16381,191,127], 177, 2147483647⟩ = true := by decide +kernel

theorem s62 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [32505727,16777183,3405823,149503,131071,16381,191,127], 144, 32505727⟩ = true := by decide +kernel

theorem s65 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [16252861,524287,149503,131071,16381,1663,191,127], 127, 16252861⟩ = true := by decide +kernel

end SevenSegments
