import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s2473 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [7995391,4194271,3405823,524287,563,151,127], 118, 7995391⟩ = true := by decide +kernel

theorem s2476 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [1689607,524287,131071,563,151,61], 88, 1689607⟩ = true := by decide +kernel

theorem s2480 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [499711,144103,131071,8191,3301,151], 94, 499711⟩ = true := by decide +kernel

theorem s2487 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [131071,72031,8191,151,127,61,13], 79, 131071⟩ = true := by decide +kernel

theorem s2489 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [31231,8191,2251,151,127,13], 66, 31231⟩ = true := by decide +kernel

theorem s2493 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [366787,194911,131071,9661,8191,1663], 99, 366787⟩ = true := by decide +kernel

theorem s2494 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [312643,194911,131071,9661,8191,1951], 99, 312643⟩ = true := by decide +kernel

theorem s2495 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [262111,194911,131071,9661,1951,1663,47], 102, 262111⟩ = true := by decide +kernel

theorem s2497 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [524221,249727,131071,9661,6091,1663,47], 105, 524221⟩ = true := by decide +kernel

theorem s2499 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [312643,249727,131071,9661,8191,6091], 101, 312643⟩ = true := by decide +kernel

theorem s2501 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [312643,262111,131071,9661,6091,1951], 99, 312643⟩ = true := by decide +kernel

theorem s2511 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [1663,761,151,61,47], 48, 1663⟩ = true := by decide +kernel

theorem s2514 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [64600897,49217527,16777183,1048447,388111,131071,61], 146, 64600897⟩ = true := by decide +kernel

theorem s2516 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [31981567,16777183,6152191,1048447,388111,131071,19423,1663], 161, 31981567⟩ = true := by decide +kernel

theorem s2519 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [198712831,33554167,1048447,524287,19423,1663,751,61], 141, 198712831⟩ = true := by decide +kernel

theorem s2520 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [159860863,33554167,1048447,524287,388111,19423,61], 139, 159860863⟩ = true := by decide +kernel

theorem s2523 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [16777183,15990781,1048447,388111,131071,19423,1663,751], 147, 16777183⟩ = true := by decide +kernel

theorem s2527 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [198712831,108973063,33554167,1048573,19423,751,61], 138, 198712831⟩ = true := by decide +kernel

theorem s2529 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [198712831,33554167,1048573,19423,8191,1663,751,61], 135, 198712831⟩ = true := by decide +kernel

theorem s2530 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [159860863,33554167,1048573,388111,19423,8191,61], 133, 159860863⟩ = true := by decide +kernel

theorem s2532 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [31981567,4194271,1048573,388111,19423,8191,1663,751], 142, 31981567⟩ = true := by decide +kernel

theorem s2534 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [12984703,6152191,1048573,388111,131071,19423,8191], 138, 12984703⟩ = true := by decide +kernel

theorem s2537 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [7995391,6152191,4194271,3405823,3104887,524287,19423,8191], 166, 7995391⟩ = true := by decide +kernel

theorem s2541 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [6152191,4194271,3104887,524287,19423,8191,1663,61], 138, 6152191⟩ = true := by decide +kernel

theorem s2545 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [54493183,33554167,7995391,2096893,776221,19423,751], 147, 54493183⟩ = true := by decide +kernel

theorem s2549 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [6152191,2096893,776221,131071,19423,1663,61], 120, 6152191⟩ = true := by decide +kernel

theorem s2553 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [63963007,6152191,1048447,388111,131071,19423,1663], 138, 63963007⟩ = true := by decide +kernel

theorem s2558 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [255852511,67108351,54493183,1048573,1048447,573763,19423,127], 169, 255852511⟩ = true := by decide +kernel

theorem s2561 : ShapeChecker.valid (HotList128.window) (fun _ => true) 16 ⟨0, [1023410041,67108351,64600897,1048573,1048447,573763,127], 157, 1023410041⟩ = true := by decide +kernel

theorem s2566 : ShapeChecker.valid (HotList128.window) (fun _ => true) 16 ⟨0, [536866807,511705021,73441663,1048573,1048447,19423,1663,127], 165, 536866807⟩ = true := by decide +kernel

theorem s2573 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [3405823,2096893,573763,524287,131071,19423,127,61], 134, 3405823⟩ = true := by decide +kernel

theorem s2577 : ShapeChecker.valid (HotList128.window) (fun _ => true) 14 ⟨0, [650511871,49217527,33554167,15990781,2096893,1048573,19423,127], 175, 650511871⟩ = true := by decide +kernel

theorem s2584 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [2541061,2096893,1048573,131071,19423,751,127,61], 125, 2541061⟩ = true := by decide +kernel

theorem s2590 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [16777183,6152191,2096893,499711,131071,19423,1663,191,127], 152, 16777183⟩ = true := by decide +kernel

theorem s2592 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [54493183,33554167,16777183,2096893,499711,19423,751,191,127], 162, 54493183⟩ = true := by decide +kernel

theorem s2597 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [1689607,1048447,524287,499711,131071,19423,751,191], 136, 1689607⟩ = true := by decide +kernel

theorem s2598 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [1270531,1048447,524287,499711,131071,19423,751,127], 135, 1270531⟩ = true := by decide +kernel

theorem s2600 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [40656991,1048573,499711,131071,19423,8191,751,127], 134, 40656991⟩ = true := by decide +kernel

theorem s2603 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [63963007,573763,524287,131071,19423,8191,1663,127], 135, 63963007⟩ = true := by decide +kernel

theorem s2604 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [54493183,573763,524287,499711,131071,19423,8191,127], 143, 54493183⟩ = true := by decide +kernel

end SevenSegments
