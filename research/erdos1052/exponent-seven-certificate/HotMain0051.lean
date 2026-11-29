import HotMain0019
import HotMain0020
import HotMain0021
import HotMain0038
import HotMain0039
import HotMain0040
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s2254 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [15607,9661,6007,127,13], 61, 15607⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,15607,9661,6007,127,13], 80, 524287⟩]
    (all_cons_true s2253 rfl) (by decide +kernel)

theorem s2262 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [9661,8191,1951,751,127,13], 68, 9661⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [15607,9661,8191,751,127,13], 71, 15607⟩]
    (all_cons_true s2261 rfl) (by decide +kernel)

theorem s2269 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [499423,262111,131071,26407,751,151], 96, 499423⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,499423,262111,131071,26407,751,151], 115, 524287⟩, ⟨1, [524221,499423,131071,26407,751,151], 97, 524221⟩]
    (all_cons_true s2267 (all_cons_true s2268 rfl)) (by decide +kernel)

theorem s2275 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [1048447,633767,524287,499423,131071,751,151], 120, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,1048447,633767,499423,131071,751,151], 121, 1048573⟩]
    (all_cons_true s2274 rfl) (by decide +kernel)

theorem s2287 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [16381,3301,1951,751,151], 64, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [26407,16381,1951,751,151], 67, 26407⟩]
    (all_cons_true s2286 rfl) (by decide +kernel)

theorem s2291 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [6007,3301,1951,151], 53, 6007⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [15607,6007,3301,151], 56, 15607⟩]
    (all_cons_true s2290 rfl) (by decide +kernel)

theorem s2296 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [463741,405781,131071,16381,751,127], 94, 463741⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,463741,405781,131071,16381,751,127], 113, 524287⟩]
    (all_cons_true s2295 rfl) (by decide +kernel)

theorem s2308 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [6143,6007,1951,151,127,13], 63, 6143⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,6143,6007,1951,151,127,13], 76, 8191⟩]
    (all_cons_true s2307 rfl) (by decide +kernel)

theorem s2313 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [524287,524221,131071,26407,24571,6007,4831,61], 124, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4194271,524287,524221,26407,24571,6007,4831,61], 129, 4194271⟩]
    (all_cons_true s2312 rfl) (by decide +kernel)

theorem s2324 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [154591,26407,24571,8191,6007,61], 87, 154591⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [262111,154591,26407,24571,6007,61], 92, 262111⟩]
    (all_cons_true s2323 rfl) (by decide +kernel)

theorem s2331 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [26407,8191,6143,6007,4831,61], 80, 26407⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [31231,26407,8191,6143,6007,4831], 89, 31231⟩]
    (all_cons_true s2330 rfl) (by decide +kernel)

theorem s2340 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [4194271,1048447,524287,499711,115903,52813,751], 131, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6152191,4194271,1048447,524287,499711,115903,52813], 144, 6152191⟩]
    (all_cons_true s2339 rfl) (by decide +kernel)

theorem s2355 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [131071,16381,7243,6007,127,61,13], 82, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [188317,131071,16381,6007,127,61], 83, 188317⟩]
    (all_cons_true s2354 rfl) (by decide +kernel)

theorem s2363 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [524287,154591,16381,1523,751,61,13], 89, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6152191,524287,154591,16381,1523,61,13], 102, 6152191⟩]
    (all_cons_true s2362 rfl) (by decide +kernel)

theorem s2374 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [8191,4831,3301,2927,751], 67, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [26407,8191,4831,2927,751], 70, 26407⟩]
    (all_cons_true s2373 rfl) (by decide +kernel)

theorem s2390 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [24571,8191,487,151,127,47,13], 69, 24571⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,24571,8191,487,151,127,47,13], 86, 131071⟩, ⟨0, [262111,24571,487,151,127,47,13], 74, 262111⟩, ⟨0, [524287,24571,8191,487,151,127,47,13], 88, 524287⟩, ⟨0, [202591,24571,8191,151,127,47], 74, 202591⟩, ⟨0, [147073,24571,8191,127,47,13], 70, 147073⟩]
    (all_cons_true s2383 (all_cons_true s2385 (all_cons_true s2387 (all_cons_true s2388 (all_cons_true s2389 rfl))))) (by decide +kernel)

theorem s2395 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [131071,28387,8191,6143,487,127,13], 86, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [262111,131071,28387,6143,487,127,13], 91, 262111⟩, ⟨0, [524287,131071,28387,8191,6143,487,127,13], 105, 524287⟩]
    (all_cons_true s2392 (all_cons_true s2394 rfl)) (by decide +kernel)

theorem s2399 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [101293,8191,6143,151,127,47], 71, 101293⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,101293,8191,6143,151,127,47], 88, 131071⟩]
    (all_cons_true s2398 rfl) (by decide +kernel)

theorem s2408 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [524287,8191,4831,487,127,47,13], 80, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [770047,524287,8191,4831,487,127,13], 94, 770047⟩, ⟨1, [810367,524287,8191,4831,127,47], 87, 810367⟩, ⟨1, [625663,524287,8191,4831,487,127], 90, 625663⟩]
    (all_cons_true s2405 (all_cons_true s2406 (all_cons_true s2407 rfl))) (by decide +kernel)

theorem s2411 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [262111,4831,487,127,47,13], 66, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,262111,4831,487,127,47,13], 85, 524287⟩]
    (all_cons_true s2410 rfl) (by decide +kernel)

theorem s2425 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [16777183,1048447,131071,15583,7247,127,47,13], 113, 16777183⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [67108351,16777183,1048447,15583,7247,127,47,13], 122, 67108351⟩]
    (all_cons_true s2424 rfl) (by decide +kernel)

theorem s2431 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [4194271,1994623,463807,8191,127,47,13], 100, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [33554167,1994623,463807,8191,127,47,13], 103, 33554167⟩]
    (all_cons_true s2430 rfl) (by decide +kernel)

theorem s2439 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [16381,7247,487,127,47,13], 61, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,16381,7247,487,127,47,13], 78, 131071⟩]
    (all_cons_true s2438 rfl) (by decide +kernel)

theorem s2444 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [15583,8191,151,127,47,13], 61, 15583⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [16381,15583,151,127,47,13], 62, 16381⟩]
    (all_cons_true s2443 rfl) (by decide +kernel)

theorem s2448 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [5843,151,127,47,13], 45, 5843⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,5843,151,127,47,13], 58, 8191⟩]
    (all_cons_true s2447 rfl) (by decide +kernel)

theorem s2454 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [1048447,524287,131071,18013,9661,127,61,13], 109, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,1048447,131071,18013,9661,127,61,13], 110, 1048573⟩]
    (all_cons_true s2453 rfl) (by decide +kernel)

theorem s2457 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [1004743,524287,131071,18013,8191,127,61], 105, 1004743⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,1004743,524287,131071,18013,127,61], 112, 1048447⟩]
    (all_cons_true s2456 rfl) (by decide +kernel)

theorem s2462 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [144103,9661,8191,127,61,13], 69, 144103⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [499711,144103,9661,8191,127,13], 82, 499711⟩]
    (all_cons_true s2461 rfl) (by decide +kernel)

theorem s2475 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [3405823,524287,131071,563,151,127,61], 96, 3405823⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4194271,3405823,524287,563,151,127,61], 101, 4194271⟩]
    (all_cons_true s2474 rfl) (by decide +kernel)

theorem s2482 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [131071,18013,8191,3301,151,61], 78, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [144103,131071,8191,3301,151,61], 81, 144103⟩]
    (all_cons_true s2481 rfl) (by decide +kernel)

theorem s2490 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [8191,2251,151,127,61,13], 57, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [72031,8191,151,127,61,13], 62, 72031⟩, ⟨0, [31231,8191,2251,151,127,13], 66, 31231⟩]
    (all_cons_true s2488 (all_cons_true s2489 rfl)) (by decide +kernel)

theorem s2500 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [249727,131071,9661,8191,6091,1663,47], 99, 249727⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [262111,249727,131071,9661,6091,1663,47], 104, 262111⟩, ⟨0, [312643,249727,131071,9661,8191,6091], 101, 312643⟩]
    (all_cons_true s2498 (all_cons_true s2499 rfl)) (by decide +kernel)

theorem s2517 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [16777183,6152191,1048447,388111,131071,19423,1663,61], 142, 16777183⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [49217527,16777183,1048447,388111,131071,19423,1663,61], 145, 49217527⟩, ⟨0, [31981567,16777183,6152191,1048447,388111,131071,19423,1663], 161, 31981567⟩]
    (all_cons_true s2515 (all_cons_true s2516 rfl)) (by decide +kernel)

theorem s2522 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [4194271,1048447,524287,388111,19423,1663,751,61], 129, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [33554167,1048447,524287,388111,19423,1663,751,61], 132, 33554167⟩]
    (all_cons_true s2521 rfl) (by decide +kernel)

theorem s2525 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [7995391,1048447,524287,388111,131071,19423,1663,751], 141, 7995391⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [15990781,1048447,524287,388111,131071,19423,1663,751], 142, 15990781⟩]
    (all_cons_true s2524 rfl) (by decide +kernel)

theorem s2531 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [33554167,1048573,388111,19423,8191,1663,751,61], 126, 33554167⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [108973063,33554167,1048573,388111,19423,751,61], 129, 108973063⟩, ⟨0, [198712831,33554167,1048573,19423,8191,1663,751,61], 135, 198712831⟩, ⟨0, [159860863,33554167,1048573,388111,19423,8191,61], 133, 159860863⟩]
    (all_cons_true s2528 (all_cons_true s2529 (all_cons_true s2530 rfl))) (by decide +kernel)

theorem s2539 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [4194271,3405823,3104887,524287,19423,8191,751,61], 136, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6152191,4194271,3405823,3104887,524287,19423,8191,61], 149, 6152191⟩]
    (all_cons_true s2538 rfl) (by decide +kernel)

theorem s2547 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [7995391,4194271,2096893,776221,19423,1663,751], 129, 7995391⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [33554167,7995391,2096893,776221,19423,1663,751], 132, 33554167⟩]
    (all_cons_true s2546 rfl) (by decide +kernel)

theorem s2555 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [1048447,499711,388111,131071,19423,1663,751], 118, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6152191,1048447,499711,388111,131071,19423,1663], 131, 6152191⟩]
    (all_cons_true s2554 rfl) (by decide +kernel)

theorem s2560 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [54493183,7995391,1048573,1048447,573763,131071,19423,127], 155, 54493183⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [67108351,54493183,7995391,1048573,1048447,573763,19423,127], 164, 67108351⟩]
    (all_cons_true s2559 rfl) (by decide +kernel)

end SevenSegments
