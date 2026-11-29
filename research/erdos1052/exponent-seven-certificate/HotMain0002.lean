import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s167 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [4194271,1048573,780287,253951,223087,16381,1663], 131, 4194271⟩ = true := by decide +kernel

theorem s171 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨1, [16777183,4194271,3405823,507901,223087,16381,127], 136, 16777183⟩ = true := by decide +kernel

theorem s174 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [3145721,507901,223087,131071,16381,1663,127], 116, 3145721⟩ = true := by decide +kernel

theorem s175 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [4194271,524287,507901,223087,16381,1663,127], 120, 4194271⟩ = true := by decide +kernel

theorem s180 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [153064063,67108351,65011447,12484543,1270531,1048573], 152, 153064063⟩ = true := by decide +kernel

theorem s187 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [892351,524287,253951,195071,131071,16381,1663], 125, 892351⟩ = true := by decide +kernel

theorem s192 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [6291437,253951,74167,16381,1663,191], 98, 6291437⟩ = true := by decide +kernel

theorem s194 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [1270531,524287,253951,74167,16381], 98, 1270531⟩ = true := by decide +kernel

theorem s198 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [3145721,388111,63487,16381,1663,73], 96, 3145721⟩ = true := by decide +kernel

theorem s199 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [3104887,524287,63487,16381,1663,73], 98, 3104887⟩ = true := by decide +kernel

theorem s202 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [524287,63487,16381,1663,191,127,73], 91, 524287⟩ = true := by decide +kernel

theorem s204 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [4194271,524287,95231,16381,1663,191,127,73], 112, 4194271⟩ = true := by decide +kernel

theorem s208 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [388111,253951,149503,16381,1663], 89, 388111⟩ = true := by decide +kernel

theorem s211 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [253951,79823,16381,191,127,73], 78, 253951⟩ = true := by decide +kernel

theorem s213 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [242797,16381,191,127,31], 62, 242797⟩ = true := by decide +kernel

theorem s214 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [253951,16381,1663,191,127,73], 74, 253951⟩ = true := by decide +kernel

theorem s215 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [48767,16381,1663,191,73,31], 68, 48767⟩ = true := by decide +kernel

theorem s217 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨1, [151887871,67108351,2096893,1048573,63487,1663,191], 139, 151887871⟩ = true := by decide +kernel

theorem s218 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [195032063,67108351,2096893,1048573,18541,1663,191], 136, 195032063⟩ = true := by decide +kernel

theorem s219 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [163479551,67108351,2096893,1048573,63487,18541,191], 141, 163479551⟩ = true := by decide +kernel

theorem s220 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨1, [536866807,2096893,1048573,63487,18541,1663,191], 129, 536866807⟩ = true := by decide +kernel

theorem s222 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [326959097,2096893,1048573,131071,63487,18541,191], 133, 326959097⟩ = true := by decide +kernel

theorem s224 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨1, [151887871,81314047,2096893,1048573,131071,63487], 138, 151887871⟩ = true := by decide +kernel

theorem s227 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [4194271,1048573,1048447,63487,18541,1663,191], 121, 4194271⟩ = true := by decide +kernel

theorem s229 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [2541061,1048447,524287,131071,63487,18541], 118, 2541061⟩ = true := by decide +kernel

theorem s230 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [2096893,1270531,524287,131071,63487,18541], 118, 2096893⟩ = true := by decide +kernel

theorem s231 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [2373247,1270531,1048447,524287,131071,63487], 124, 2373247⟩ = true := by decide +kernel

theorem s233 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [4194271,2373247,2096893,524287,63487,1663,191], 128, 4194271⟩ = true := by decide +kernel

theorem s237 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [2541061,1048573,131071,63487,18541,8191], 112, 2541061⟩ = true := by decide +kernel

theorem s240 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [786431,524287,131071,63487,18541,8191,1663,191], 126, 786431⟩ = true := by decide +kernel

theorem s242 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [262111,131071,63487,18541,1663,191], 94, 262111⟩ = true := by decide +kernel

theorem s245 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [2096893,524287,253951,131071,79823,18541,191], 122, 2096893⟩ = true := by decide +kernel

theorem s251 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [262111,131071,95231,18541,1663,191], 93, 262111⟩ = true := by decide +kernel

theorem s254 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [253951,131071,18541,8191,1663,191], 91, 253951⟩ = true := by decide +kernel

theorem s257 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [63487,36671,8191,1663,127,73], 77, 63487⟩ = true := by decide +kernel

theorem s259 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [388111,13577,8191,1663], 65, 388111⟩ = true := by decide +kernel

theorem s261 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [28031,8191,1663,191,127,31], 67, 28031⟩ = true := by decide +kernel

theorem s263 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [74167,63487,6143,1663,191], 72, 74167⟩ = true := by decide +kernel

theorem s266 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨1, [9343,1663,191,127,31], 54, 9343⟩ = true := by decide +kernel

theorem s268 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [536866807,5084671,1048573,1048447,126943,24571,9343,127], 152, 536866807⟩ = true := by decide +kernel

end SevenSegments
