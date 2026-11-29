import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s66 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [16777183,8126431,149503,131071,16381,1663,191,127], 131, 16777183⟩ = true := by decide +kernel

theorem s67 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [9388031,8126431,524287,149503,131071,16381,1663,127], 140, 9388031⟩ = true := by decide +kernel

theorem s69 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [16777183,8126431,4657343,149503,131071,16381,1663], 137, 16777183⟩ = true := by decide +kernel

theorem s72 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [32505727,3145721,149503,131071,16381,1663,191,127], 129, 32505727⟩ = true := by decide +kernel

theorem s74 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [6758431,524287,253951,149503,131071,16381,191], 126, 6758431⟩ = true := by decide +kernel

theorem s75 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [3047411,524287,149503,131071,16381,1663,191,127], 123, 3047411⟩ = true := by decide +kernel

theorem s77 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [33548287,4194271,507901,149503,1663,191,127], 119, 33548287⟩ = true := by decide +kernel

theorem s78 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [12189623,4194271,149503,16381,1663,191,127], 111, 12189623⟩ = true := by decide +kernel

theorem s79 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [33554167,507901,149503,16381,1663,191,127], 111, 33554167⟩ = true := by decide +kernel

theorem s81 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [3405823,507901,149503,131071,16381,191,127], 114, 3405823⟩ = true := by decide +kernel

theorem s83 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [1270531,786431,253951,149503,131071,16381,127], 122, 1270531⟩ = true := by decide +kernel

theorem s86 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨1, [6209773,3405823,1048573,149503,131071,16381,31], 128, 6209773⟩ = true := by decide +kernel

theorem s88 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [4194271,3104887,1048573,149503,16381,1663,31], 121, 4194271⟩ = true := by decide +kernel

theorem s91 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [4194271,776221,524287,149503,16381,1663,31], 118, 4194271⟩ = true := by decide +kernel

theorem s92 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [3405823,776221,524287,149503,131071,16381,31], 124, 3405823⟩ = true := by decide +kernel

theorem s94 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [786431,524287,388111,149503,131071,16381,1663,31], 130, 786431⟩ = true := by decide +kernel

theorem s97 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [524287,149503,131071,16381,1663,191,127,31], 108, 524287⟩ = true := by decide +kernel

theorem s98 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [393143,149503,131071,1663,191,127,31], 92, 393143⟩ = true := by decide +kernel

theorem s100 : ShapeChecker.valid (HotList128.window) (fun _ => true) 16 ⟨1, [1073733343,397425151,54493183,33548287,1048573,507901,73], 165, 1073733343⟩ = true := by decide +kernel

theorem s102 : ShapeChecker.valid (HotList128.window) (fun _ => true) 17 ⟨0, [326959097,33554167,33548287,1048573,776221,507901,73], 152, 326959097⟩ = true := by decide +kernel

theorem s106 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨1, [38273023,33554167,1048573,776221,507901,16381,1663], 144, 38273023⟩ = true := by decide +kernel

theorem s109 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨1, [397425151,153064063,67108351,3405823,1048573,507901], 153, 397425151⟩ = true := by decide +kernel

theorem s112 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨1, [397425151,38273023,3405823,1048573,507901,131071,16381], 156, 397425151⟩ = true := by decide +kernel

theorem s117 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [3405823,1048573,786431,507901,388111,131071,16381,73], 145, 3405823⟩ = true := by decide +kernel

theorem s122 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [3405823,776221,524287,393143,253951,131071,73], 129, 3405823⟩ = true := by decide +kernel

theorem s124 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [1048573,393143,388111,253951,131071,1663,73], 118, 1048573⟩ = true := by decide +kernel

theorem s127 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [776221,524287,253951,131071,16381,1663,73], 115, 776221⟩ = true := by decide +kernel

theorem s130 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [507901,131071,16381,1663,191,127,73], 92, 507901⟩ = true := by decide +kernel

theorem s132 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨1, [198712831,65011447,33554167,524287,242797,16381], 140, 198712831⟩ = true := by decide +kernel

theorem s135 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨1, [33548287,8126431,4194271,524287,388111,242797], 136, 33548287⟩ = true := by decide +kernel

theorem s137 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [16777183,4194271,388111,253951,242797,16381], 125, 16777183⟩ = true := by decide +kernel

theorem s139 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [3104887,524287,253951,242797,131071,16381], 118, 3104887⟩ = true := by decide +kernel

theorem s140 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [3145721,388111,253951,242797,131071,16381], 116, 3145721⟩ = true := by decide +kernel

theorem s142 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [507901,388111,242797,131071,16381], 97, 507901⟩ = true := by decide +kernel

theorem s144 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [33548287,1048573,507901,242797,131071,191,127], 124, 33548287⟩ = true := by decide +kernel

theorem s145 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [33292033,1048573,507901,242797,16381,191], 114, 33292033⟩ = true := by decide +kernel

theorem s149 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [524287,485593,253951,131071,16381,191,127], 112, 524287⟩ = true := by decide +kernel

theorem s151 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [393143,253951,242797,131071,191,127], 95, 393143⟩ = true := by decide +kernel

theorem s153 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨1, [260046847,67108351,33548287,1048573,776221,485593], 148, 260046847⟩ = true := by decide +kernel

theorem s162 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [33554167,8126431,1048573,786431,223087,16381,1663,127], 146, 33554167⟩ = true := by decide +kernel

end SevenSegments
