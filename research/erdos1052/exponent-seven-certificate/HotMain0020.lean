import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s2370 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [6091,751,151,61,13], 48, 6091⟩ = true := by decide +kernel

theorem s2372 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [46831,26407,8191,4831,751], 74, 46831⟩ = true := by decide +kernel

theorem s2378 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨1, [4831,751,127,61,13], 49, 4831⟩ = true := by decide +kernel

theorem s2380 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [1048447,131071,24571,487,151,127,47,13], 93, 1048447⟩ = true := by decide +kernel

theorem s2381 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [786271,131071,8191,487,151,127,47,13], 91, 786271⟩ = true := by decide +kernel

theorem s2382 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [625663,131071,24571,8191,487,151,127], 96, 625663⟩ = true := by decide +kernel

theorem s2384 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [524221,24571,487,151,127,47,13], 75, 524221⟩ = true := by decide +kernel

theorem s2386 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [786271,524287,8191,487,151,127,47,13], 93, 786271⟩ = true := by decide +kernel

theorem s2388 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [202591,24571,8191,151,127,47], 74, 202591⟩ = true := by decide +kernel

theorem s2389 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [147073,24571,8191,127,47,13], 70, 147073⟩ = true := by decide +kernel

theorem s2391 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [524287,262111,131071,28387,6143,487,127,13], 110, 524287⟩ = true := by decide +kernel

theorem s2393 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [810367,524287,131071,28387,8191,6143,127], 112, 810367⟩ = true := by decide +kernel

theorem s2397 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [262111,131071,101293,6143,151,127,47], 93, 262111⟩ = true := by decide +kernel

theorem s2403 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [1048447,770047,524287,4831,487,127,13], 101, 1048447⟩ = true := by decide +kernel

theorem s2404 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [810367,770047,524287,8191,4831,127], 101, 810367⟩ = true := by decide +kernel

theorem s2406 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [810367,524287,8191,4831,127,47], 87, 810367⟩ = true := by decide +kernel

theorem s2407 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [625663,524287,8191,4831,487,127], 90, 625663⟩ = true := by decide +kernel

theorem s2409 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [100650623,524287,4831,487,127,47,13], 92, 100650623⟩ = true := by decide +kernel

theorem s2412 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [288767,8191,4831,487,127,13], 72, 288767⟩ = true := by decide +kernel

theorem s2413 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [770047,8191,4831,487,127,13], 75, 770047⟩ = true := by decide +kernel

theorem s2415 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [131071,9661,487,127,47,13], 66, 131071⟩ = true := by decide +kernel

theorem s2416 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [115931,487,127,47,13], 51, 115931⟩ = true := by decide +kernel

theorem s2417 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [48767,9661,487,47,13], 56, 48767⟩ = true := by decide +kernel

theorem s2419 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [18047,15583,4831,127,13], 60, 18047⟩ = true := by decide +kernel

theorem s2420 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [39103,15583,4831,127], 59, 39103⟩ = true := by decide +kernel

theorem s2423 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [536866807,16777183,1048447,15583,7247,127,47,13], 125, 536866807⟩ = true := by decide +kernel

theorem s2427 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [1048573,131071,15583,8191,7247,127,47,13], 102, 1048573⟩ = true := by decide +kernel

theorem s2429 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [98554111,33554167,1994623,463807,127,13], 111, 98554111⟩ = true := by decide +kernel

theorem s2435 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [262111,15583,7247,127,47,13], 70, 262111⟩ = true := by decide +kernel

theorem s2437 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [463807,131071,16381,487,127,47,13], 84, 463807⟩ = true := by decide +kernel

theorem s2442 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [28387,16381,15583,127,13], 64, 28387⟩ = true := by decide +kernel

theorem s2446 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [39103,8191,5843,151,127], 64, 39103⟩ = true := by decide +kernel

theorem s2449 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨1, [3301,487,151,47], 44, 3301⟩ = true := by decide +kernel

theorem s2451 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [1178641,1048573,1048447,131071,18013,127,13], 111, 1178641⟩ = true := by decide +kernel

theorem s2452 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [2096893,1048573,131071,18013,9661,127,61,13], 111, 2096893⟩ = true := by decide +kernel

theorem s2455 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [2096893,1004743,524287,131071,18013,127,61], 113, 2096893⟩ = true := by decide +kernel

theorem s2460 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [524287,499711,144103,9661,8191,127,13], 101, 524287⟩ = true := by decide +kernel

theorem s2467 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [8191,6343,4831,563,127], 63, 8191⟩ = true := by decide +kernel

theorem s2470 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [4716031,4194271,524287,1663,563,127], 99, 4716031⟩ = true := by decide +kernel

theorem s2471 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [7995391,4194271,524287,1663,563,151,127], 107, 7995391⟩ = true := by decide +kernel

end SevenSegments
