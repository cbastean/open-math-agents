import HotMain0020
import HotMain0021
import HotMain0022
import HotMain0038
import HotMain0039
import HotMain0040
import HotMain0051
import HotMain0052
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s2255 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [9661,6007,1951,127,13], 58, 9661⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [15607,9661,6007,127,13], 61, 15607⟩]
    (all_cons_true s2254 rfl) (by decide +kernel)

theorem s2263 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [8191,4831,1951,751,127,13], 67, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [9661,8191,1951,751,127,13], 68, 9661⟩]
    (all_cons_true s2262 rfl) (by decide +kernel)

theorem s2272 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [262111,131071,26407,15607,751,151], 91, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [499423,262111,131071,26407,751,151], 96, 499423⟩, ⟨1, [524287,262111,131071,26407,15607,751,151], 110, 524287⟩]
    (all_cons_true s2269 (all_cons_true s2271 rfl)) (by decide +kernel)

theorem s2276 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [633767,524287,499423,131071,8191,751,151], 113, 633767⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,633767,524287,499423,131071,751,151], 120, 1048447⟩]
    (all_cons_true s2275 rfl) (by decide +kernel)

theorem s2297 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [405781,231871,131071,16381,751,127], 93, 405781⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [463741,405781,131071,16381,751,127], 94, 463741⟩]
    (all_cons_true s2296 rfl) (by decide +kernel)

theorem s2309 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [6007,1951,151,127,13], 52, 6007⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6143,6007,1951,151,127,13], 63, 6143⟩]
    (all_cons_true s2308 rfl) (by decide +kernel)

theorem s2314 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [524221,131071,26407,24571,6007,4831,61], 105, 524221⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,524221,131071,26407,24571,6007,4831,61], 124, 524287⟩]
    (all_cons_true s2313 rfl) (by decide +kernel)

theorem s2341 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [1048447,524287,499711,131071,115903,52813,751], 126, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4194271,1048447,524287,499711,115903,52813,751], 131, 4194271⟩]
    (all_cons_true s2340 rfl) (by decide +kernel)

theorem s2356 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [16381,7243,6007,127,61,13], 65, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,16381,7243,6007,127,61,13], 82, 131071⟩]
    (all_cons_true s2355 rfl) (by decide +kernel)

theorem s2364 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [154591,16381,1523,751,61,13], 70, 154591⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,154591,16381,1523,751,61,13], 89, 524287⟩]
    (all_cons_true s2363 rfl) (by decide +kernel)

theorem s2375 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [4831,3301,2927,751], 54, 4831⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,4831,3301,2927,751], 67, 8191⟩]
    (all_cons_true s2374 rfl) (by decide +kernel)

theorem s2396 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [28387,8191,6143,487,127,13], 69, 28387⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,28387,8191,6143,487,127,13], 86, 131071⟩]
    (all_cons_true s2395 rfl) (by decide +kernel)

theorem s2400 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [50647,8191,6143,151,127,47], 70, 50647⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [101293,8191,6143,151,127,47], 71, 101293⟩]
    (all_cons_true s2399 rfl) (by decide +kernel)

theorem s2414 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [8191,4831,487,127,47,13], 61, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,8191,4831,487,127,47,13], 80, 524287⟩, ⟨1, [262111,4831,487,127,47,13], 66, 262111⟩, ⟨0, [288767,8191,4831,487,127,13], 72, 288767⟩, ⟨1, [770047,8191,4831,487,127,13], 75, 770047⟩]
    (all_cons_true s2408 (all_cons_true s2411 (all_cons_true s2412 (all_cons_true s2413 rfl)))) (by decide +kernel)

theorem s2426 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [1048447,524287,131071,15583,7247,127,47,13], 108, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16777183,1048447,131071,15583,7247,127,47,13], 113, 16777183⟩]
    (all_cons_true s2425 rfl) (by decide +kernel)

theorem s2432 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [1994623,463807,131071,8191,127,47,13], 95, 1994623⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4194271,1994623,463807,8191,127,47,13], 100, 4194271⟩]
    (all_cons_true s2431 rfl) (by decide +kernel)

theorem s2445 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨1, [8191,487,151,127,47,13], 56, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [15583,8191,151,127,47,13], 61, 15583⟩]
    (all_cons_true s2444 rfl) (by decide +kernel)

theorem s2458 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [524287,131071,18013,9661,8191,127,61,13], 102, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,524287,131071,18013,9661,127,61,13], 109, 1048447⟩, ⟨0, [1004743,524287,131071,18013,8191,127,61], 105, 1004743⟩]
    (all_cons_true s2454 (all_cons_true s2457 rfl)) (by decide +kernel)

theorem s2477 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [524287,131071,1663,563,151,127,61], 85, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4194271,524287,1663,563,151,127,61], 90, 4194271⟩, ⟨0, [3405823,524287,131071,563,151,127,61], 96, 3405823⟩, ⟨0, [1689607,524287,131071,563,151,61], 88, 1689607⟩]
    (all_cons_true s2472 (all_cons_true s2475 (all_cons_true s2476 rfl))) (by decide +kernel)

theorem s2483 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [18013,8191,3301,151,61], 61, 18013⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,18013,8191,3301,151,61], 78, 131071⟩]
    (all_cons_true s2482 rfl) (by decide +kernel)

theorem s2491 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [2251,151,127,61,13], 44, 2251⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,2251,151,127,61,13], 57, 8191⟩]
    (all_cons_true s2490 rfl) (by decide +kernel)

theorem s2503 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [131071,9661,8191,6091,1951,1663,47], 92, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [194911,131071,9661,8191,1951,1663,47], 97, 194911⟩, ⟨0, [249727,131071,9661,8191,6091,1663,47], 99, 249727⟩, ⟨0, [262111,131071,9661,6091,1951,1663,47], 97, 262111⟩]
    (all_cons_true s2496 (all_cons_true s2500 (all_cons_true s2502 rfl))) (by decide +kernel)

theorem s2518 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [6152191,1048447,524287,388111,131071,19423,1663,61], 137, 6152191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16777183,6152191,1048447,388111,131071,19423,1663,61], 142, 16777183⟩]
    (all_cons_true s2517 rfl) (by decide +kernel)

theorem s2533 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [4194271,1048573,388111,19423,8191,1663,751,61], 123, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [33554167,1048573,388111,19423,8191,1663,751,61], 126, 33554167⟩, ⟨0, [31981567,4194271,1048573,388111,19423,8191,1663,751], 142, 31981567⟩]
    (all_cons_true s2531 (all_cons_true s2532 rfl)) (by decide +kernel)

theorem s2540 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [3405823,3104887,524287,131071,19423,8191,751,61], 131, 3405823⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4194271,3405823,3104887,524287,19423,8191,751,61], 136, 4194271⟩]
    (all_cons_true s2539 rfl) (by decide +kernel)

theorem s2548 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [4194271,2096893,776221,19423,1663,751,61], 112, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [7995391,4194271,2096893,776221,19423,1663,751], 129, 7995391⟩]
    (all_cons_true s2547 rfl) (by decide +kernel)

theorem s2556 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [499711,388111,131071,19423,8191,1663,751], 111, 499711⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,499711,388111,131071,19423,1663,751], 118, 1048447⟩]
    (all_cons_true s2555 rfl) (by decide +kernel)

theorem s2564 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [67108351,64600897,7995391,1048573,1048447,573763,127], 150, 67108351⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [255852511,67108351,64600897,1048573,1048447,573763,127], 155, 255852511⟩]
    (all_cons_true s2563 rfl) (by decide +kernel)

theorem s2569 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [73441663,67108351,7995391,1048573,1048447,19423,1663,127], 156, 73441663⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [255852511,73441663,67108351,1048573,1048447,19423,1663,127], 161, 255852511⟩]
    (all_cons_true s2568 rfl) (by decide +kernel)

theorem s2580 : ShapeChecker.valid (HotList128.window) (fun _ => true) 17 ⟨0, [15990781,6152191,4194271,2096893,1270531,1048573,19423,127], 160, 15990781⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [33554167,15990781,6152191,2096893,1270531,1048573,19423,127], 163, 33554167⟩]
    (all_cons_true s2579 rfl) (by decide +kernel)

theorem s2595 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [4194271,2096893,524287,499711,19423,1663,751,191,127], 139, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16777183,4194271,2096893,499711,19423,1663,751,191,127], 144, 16777183⟩]
    (all_cons_true s2594 rfl) (by decide +kernel)

theorem s2612 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [262111,131071,19423,1663,751,191,127,61], 99, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [573763,262111,131071,19423,1663,127,61], 101, 573763⟩]
    (all_cons_true s2611 rfl) (by decide +kernel)

theorem s2619 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [776221,524287,155383,8191,1663,751,61], 104, 776221⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,776221,524287,155383,1663,751,61], 111, 1048447⟩, ⟨0, [1048573,776221,155383,8191,1663,751,61], 105, 1048573⟩]
    (all_cons_true s2615 (all_cons_true s2618 rfl)) (by decide +kernel)

theorem s2636 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [524287,524221,499711,388111,19423,1663,751], 119, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,524221,499711,388111,19423,1663,751], 120, 1048573⟩]
    (all_cons_true s2635 rfl) (by decide +kernel)

theorem s2651 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [1048573,16381,1663,751,607,191,127,61], 93, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1270531,1048573,16381,751,607,127,61], 95, 1270531⟩, ⟨0, [1854991,1048573,16381,1663,751,127,61], 97, 1854991⟩, ⟨0, [1689607,1048573,16381,751,607,191,61], 96, 1689607⟩]
    (all_cons_true s2646 (all_cons_true s2649 (all_cons_true s2650 rfl))) (by decide +kernel)

theorem s2663 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [4194271,1048447,524287,499423,39727,19423,751,127], 135, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16777183,4194271,1048447,499423,39727,19423,751,127], 140, 16777183⟩]
    (all_cons_true s2662 rfl) (by decide +kernel)

theorem s2675 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [16381,15607,751,607,191,127,13], 74, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [63127,16381,15607,751,191,127], 77, 63127⟩]
    (all_cons_true s2674 rfl) (by decide +kernel)

theorem s2680 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [9931,8191,1951,751,607,127], 72, 9931⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [19423,9931,8191,1951,751,127], 77, 19423⟩]
    (all_cons_true s2679 rfl) (by decide +kernel)

theorem s2691 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [131071,50647,16381,6007,191,127,19], 87, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [388111,131071,50647,16381,6007,19], 91, 388111⟩]
    (all_cons_true s2690 rfl) (by decide +kernel)

theorem s2707 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [131071,19423,487,191,127,47,13], 73, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [388111,131071,19423,487,47,13], 77, 388111⟩, ⟨0, [155383,131071,487,191,127,47,13], 76, 155383⟩]
    (all_cons_true s2705 (all_cons_true s2706 rfl)) (by decide +kernel)

end SevenSegments
