import HotMain0019
import HotMain0020
import HotMain0021
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s2354 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [188317,131071,16381,6007,127,61], 83, 188317⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [376633,131071,16381,6007,127,61], 84, 376633⟩]
    (all_cons_true s2353 rfl) (by decide +kernel)

theorem s2362 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [6152191,524287,154591,16381,1523,61,13], 102, 6152191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [7995391,6152191,524287,154591,16381,1523,13], 119, 7995391⟩]
    (all_cons_true s2361 rfl) (by decide +kernel)

theorem s2368 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [6091,4831,751,61,13], 53, 6091⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [91621,6091,4831,13], 54, 91621⟩]
    (all_cons_true s2367 rfl) (by decide +kernel)

theorem s2373 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [26407,8191,4831,2927,751], 70, 26407⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [46831,26407,8191,4831,751], 74, 46831⟩]
    (all_cons_true s2372 rfl) (by decide +kernel)

theorem s2383 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [131071,24571,8191,487,151,127,47,13], 86, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,131071,24571,487,151,127,47,13], 93, 1048447⟩, ⟨0, [786271,131071,8191,487,151,127,47,13], 91, 786271⟩, ⟨0, [625663,131071,24571,8191,487,151,127], 96, 625663⟩]
    (all_cons_true s2380 (all_cons_true s2381 (all_cons_true s2382 rfl))) (by decide +kernel)

theorem s2385 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [262111,24571,487,151,127,47,13], 74, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524221,24571,487,151,127,47,13], 75, 524221⟩]
    (all_cons_true s2384 rfl) (by decide +kernel)

theorem s2387 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [524287,24571,8191,487,151,127,47,13], 88, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [786271,524287,8191,487,151,127,47,13], 93, 786271⟩]
    (all_cons_true s2386 rfl) (by decide +kernel)

theorem s2392 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [262111,131071,28387,6143,487,127,13], 91, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,262111,131071,28387,6143,487,127,13], 110, 524287⟩]
    (all_cons_true s2391 rfl) (by decide +kernel)

theorem s2394 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [524287,131071,28387,8191,6143,487,127,13], 105, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [810367,524287,131071,28387,8191,6143,127], 112, 810367⟩]
    (all_cons_true s2393 rfl) (by decide +kernel)

theorem s2398 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [131071,101293,8191,6143,151,127,47], 88, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [262111,131071,101293,6143,151,127,47], 93, 262111⟩]
    (all_cons_true s2397 rfl) (by decide +kernel)

theorem s2405 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [770047,524287,8191,4831,487,127,13], 94, 770047⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1048447,770047,524287,4831,487,127,13], 101, 1048447⟩, ⟨1, [810367,770047,524287,8191,4831,127], 101, 810367⟩]
    (all_cons_true s2403 (all_cons_true s2404 rfl)) (by decide +kernel)

theorem s2410 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [524287,262111,4831,487,127,47,13], 85, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [100650623,524287,4831,487,127,47,13], 92, 100650623⟩]
    (all_cons_true s2409 rfl) (by decide +kernel)

theorem s2418 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [9661,487,127,47,13], 49, 9661⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [131071,9661,487,127,47,13], 66, 131071⟩, ⟨0, [115931,487,127,47,13], 51, 115931⟩, ⟨0, [48767,9661,487,47,13], 56, 48767⟩]
    (all_cons_true s2415 (all_cons_true s2416 (all_cons_true s2417 rfl))) (by decide +kernel)

theorem s2421 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [15583,4831,127,47,13], 53, 15583⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [18047,15583,4831,127,13], 60, 18047⟩, ⟨1, [39103,15583,4831,127], 59, 39103⟩]
    (all_cons_true s2419 (all_cons_true s2420 rfl)) (by decide +kernel)

theorem s2424 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [67108351,16777183,1048447,15583,7247,127,47,13], 122, 67108351⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [536866807,16777183,1048447,15583,7247,127,47,13], 125, 536866807⟩]
    (all_cons_true s2423 rfl) (by decide +kernel)

theorem s2430 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [33554167,1994623,463807,8191,127,47,13], 103, 33554167⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [98554111,33554167,1994623,463807,127,13], 111, 98554111⟩]
    (all_cons_true s2429 rfl) (by decide +kernel)

theorem s2438 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [131071,16381,7247,487,127,47,13], 78, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [463807,131071,16381,487,127,47,13], 84, 463807⟩]
    (all_cons_true s2437 rfl) (by decide +kernel)

theorem s2443 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [16381,15583,151,127,47,13], 62, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [28387,16381,15583,127,13], 64, 28387⟩]
    (all_cons_true s2442 rfl) (by decide +kernel)

theorem s2447 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [8191,5843,151,127,47,13], 58, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [39103,8191,5843,151,127], 64, 39103⟩]
    (all_cons_true s2446 rfl) (by decide +kernel)

theorem s2453 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [1048573,1048447,131071,18013,9661,127,61,13], 110, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1178641,1048573,1048447,131071,18013,127,13], 111, 1178641⟩, ⟨0, [2096893,1048573,131071,18013,9661,127,61,13], 111, 2096893⟩]
    (all_cons_true s2451 (all_cons_true s2452 rfl)) (by decide +kernel)

theorem s2456 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [1048447,1004743,524287,131071,18013,127,61], 112, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [2096893,1004743,524287,131071,18013,127,61], 113, 2096893⟩]
    (all_cons_true s2455 rfl) (by decide +kernel)

theorem s2461 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [499711,144103,9661,8191,127,13], 82, 499711⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,499711,144103,9661,8191,127,13], 101, 524287⟩]
    (all_cons_true s2460 rfl) (by decide +kernel)

theorem s2468 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [6343,4831,563,127], 50, 6343⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,6343,4831,563,127], 63, 8191⟩]
    (all_cons_true s2467 rfl) (by decide +kernel)

theorem s2472 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [4194271,524287,1663,563,151,127,61], 90, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4716031,4194271,524287,1663,563,127], 99, 4716031⟩, ⟨0, [7995391,4194271,524287,1663,563,151,127], 107, 7995391⟩]
    (all_cons_true s2470 (all_cons_true s2471 rfl)) (by decide +kernel)

theorem s2474 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [4194271,3405823,524287,563,151,127,61], 101, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [7995391,4194271,3405823,524287,563,151,127], 118, 7995391⟩]
    (all_cons_true s2473 rfl) (by decide +kernel)

theorem s2481 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [144103,131071,8191,3301,151,61], 81, 144103⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [499711,144103,131071,8191,3301,151], 94, 499711⟩]
    (all_cons_true s2480 rfl) (by decide +kernel)

theorem s2488 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [72031,8191,151,127,61,13], 62, 72031⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,72031,8191,151,127,61,13], 79, 131071⟩]
    (all_cons_true s2487 rfl) (by decide +kernel)

theorem s2496 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [194911,131071,9661,8191,1951,1663,47], 97, 194911⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [366787,194911,131071,9661,8191,1663], 99, 366787⟩, ⟨0, [312643,194911,131071,9661,8191,1951], 99, 312643⟩, ⟨0, [262111,194911,131071,9661,1951,1663,47], 102, 262111⟩]
    (all_cons_true s2493 (all_cons_true s2494 (all_cons_true s2495 rfl))) (by decide +kernel)

theorem s2498 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [262111,249727,131071,9661,6091,1663,47], 104, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524221,249727,131071,9661,6091,1663,47], 105, 524221⟩]
    (all_cons_true s2497 rfl) (by decide +kernel)

theorem s2502 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [262111,131071,9661,6091,1951,1663,47], 97, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [312643,262111,131071,9661,6091,1951], 99, 312643⟩]
    (all_cons_true s2501 rfl) (by decide +kernel)

theorem s2512 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [761,151,61,47,13], 41, 761⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1663,761,151,61,47], 48, 1663⟩]
    (all_cons_true s2511 rfl) (by decide +kernel)

theorem s2515 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [49217527,16777183,1048447,388111,131071,19423,1663,61], 145, 49217527⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [64600897,49217527,16777183,1048447,388111,131071,61], 146, 64600897⟩]
    (all_cons_true s2514 rfl) (by decide +kernel)

theorem s2521 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [33554167,1048447,524287,388111,19423,1663,751,61], 132, 33554167⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [198712831,33554167,1048447,524287,19423,1663,751,61], 141, 198712831⟩, ⟨0, [159860863,33554167,1048447,524287,388111,19423,61], 139, 159860863⟩]
    (all_cons_true s2519 (all_cons_true s2520 rfl)) (by decide +kernel)

theorem s2524 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [15990781,1048447,524287,388111,131071,19423,1663,751], 142, 15990781⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16777183,15990781,1048447,388111,131071,19423,1663,751], 147, 16777183⟩]
    (all_cons_true s2523 rfl) (by decide +kernel)

theorem s2528 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [108973063,33554167,1048573,388111,19423,751,61], 129, 108973063⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [198712831,108973063,33554167,1048573,19423,751,61], 138, 198712831⟩]
    (all_cons_true s2527 rfl) (by decide +kernel)

theorem s2535 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [6152191,1048573,388111,131071,19423,8191,1663,61], 131, 6152191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [12984703,6152191,1048573,388111,131071,19423,8191], 138, 12984703⟩]
    (all_cons_true s2534 rfl) (by decide +kernel)

theorem s2538 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [6152191,4194271,3405823,3104887,524287,19423,8191,61], 149, 6152191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [7995391,6152191,4194271,3405823,3104887,524287,19423,8191], 166, 7995391⟩]
    (all_cons_true s2537 rfl) (by decide +kernel)

theorem s2542 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [4194271,3104887,524287,19423,8191,1663,751,61], 125, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6152191,4194271,3104887,524287,19423,8191,1663,61], 138, 6152191⟩]
    (all_cons_true s2541 rfl) (by decide +kernel)

theorem s2546 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [33554167,7995391,2096893,776221,19423,1663,751], 132, 33554167⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [54493183,33554167,7995391,2096893,776221,19423,751], 147, 54493183⟩]
    (all_cons_true s2545 rfl) (by decide +kernel)

theorem s2554 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [6152191,1048447,499711,388111,131071,19423,1663], 131, 6152191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [63963007,6152191,1048447,388111,131071,19423,1663], 138, 63963007⟩]
    (all_cons_true s2553 rfl) (by decide +kernel)

end SevenSegments
