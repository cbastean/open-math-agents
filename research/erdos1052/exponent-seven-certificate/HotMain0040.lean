import HotMain0021
import HotMain0022
import HotMain0023
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s2559 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [67108351,54493183,7995391,1048573,1048447,573763,19423,127], 164, 67108351⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [255852511,67108351,54493183,1048573,1048447,573763,19423,127], 169, 255852511⟩]
    (all_cons_true s2558 rfl) (by decide +kernel)

theorem s2562 : ShapeChecker.valid (HotList128.window) (fun _ => true) 17 ⟨0, [511705021,67108351,64600897,1048573,1048447,573763,127], 156, 511705021⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1023410041,67108351,64600897,1048573,1048447,573763,127], 157, 1023410041⟩]
    (all_cons_true s2561 rfl) (by decide +kernel)

theorem s2567 : ShapeChecker.valid (HotList128.window) (fun _ => true) 17 ⟨0, [511705021,73441663,67108351,1048573,1048447,19423,1663,127], 162, 511705021⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [536866807,511705021,73441663,1048573,1048447,19423,1663,127], 165, 536866807⟩]
    (all_cons_true s2566 rfl) (by decide +kernel)

theorem s2574 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [2096893,573763,524287,131071,19423,1663,127,61], 123, 2096893⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [3405823,2096893,573763,524287,131071,19423,127,61], 134, 3405823⟩]
    (all_cons_true s2573 rfl) (by decide +kernel)

theorem s2578 : ShapeChecker.valid (HotList128.window) (fun _ => true) 15 ⟨0, [49217527,33554167,15990781,2096893,1270531,1048573,19423,127], 166, 49217527⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [650511871,49217527,33554167,15990781,2096893,1048573,19423,127], 175, 650511871⟩]
    (all_cons_true s2577 rfl) (by decide +kernel)

theorem s2591 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [6152191,2096893,524287,499711,131071,19423,1663,191,127], 147, 6152191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16777183,6152191,2096893,499711,131071,19423,1663,191,127], 152, 16777183⟩]
    (all_cons_true s2590 rfl) (by decide +kernel)

theorem s2593 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [33554167,16777183,2096893,499711,19423,1663,751,191,127], 147, 33554167⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [54493183,33554167,16777183,2096893,499711,19423,751,191,127], 162, 54493183⟩]
    (all_cons_true s2592 rfl) (by decide +kernel)

theorem s2601 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [1270531,1048573,499711,131071,19423,8191,751,127], 129, 1270531⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [40656991,1048573,499711,131071,19423,8191,751,127], 134, 40656991⟩]
    (all_cons_true s2600 rfl) (by decide +kernel)

theorem s2605 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [573763,524287,499711,131071,19423,8191,1663,127], 128, 573763⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [63963007,573763,524287,131071,19423,8191,1663,127], 135, 63963007⟩, ⟨0, [54493183,573763,524287,499711,131071,19423,8191,127], 143, 54493183⟩]
    (all_cons_true s2603 (all_cons_true s2604 rfl)) (by decide +kernel)

theorem s2610 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [7995391,573763,262111,131071,19423,1663,127], 118, 7995391⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [54493183,7995391,573763,262111,131071,19423,127], 133, 54493183⟩, ⟨0, [64600897,7995391,573763,262111,131071,127], 119, 64600897⟩]
    (all_cons_true s2608 (all_cons_true s2609 rfl)) (by decide +kernel)

theorem s2615 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [1048447,776221,524287,155383,1663,751,61], 111, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [7995391,1048447,776221,524287,155383,1663,751], 128, 7995391⟩]
    (all_cons_true s2614 rfl) (by decide +kernel)

theorem s2617 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [6152191,1048573,776221,155383,8191,1663,61], 118, 6152191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [54493183,6152191,1048573,776221,155383,8191,61], 133, 54493183⟩]
    (all_cons_true s2616 rfl) (by decide +kernel)

theorem s2622 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [1048447,524287,388111,155383,1663,751,61], 110, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,1048447,388111,155383,1663,751,61], 111, 1048573⟩, ⟨0, [2096893,524287,388111,155383,1663,751,61], 111, 2096893⟩]
    (all_cons_true s2620 (all_cons_true s2621 rfl)) (by decide +kernel)

theorem s2626 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [524287,262111,155383,1663,751,191,127,61], 104, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,262111,155383,1663,751,191,127,61], 105, 1048573⟩]
    (all_cons_true s2625 rfl) (by decide +kernel)

theorem s2630 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [524287,499711,155383,8191,1663,751,191,127], 112, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [573763,524287,499711,155383,8191,1663,127], 114, 573763⟩]
    (all_cons_true s2629 rfl) (by decide +kernel)

theorem s2634 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [6152191,1048573,524221,499711,388111,19423,1663], 133, 6152191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [63963007,6152191,1048573,524221,388111,19423,1663], 140, 63963007⟩]
    (all_cons_true s2633 rfl) (by decide +kernel)

theorem s2645 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [7995391,1270531,1048573,16381,751,607,127], 112, 7995391⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [66572383,7995391,1270531,1048573,751,607], 117, 66572383⟩, ⟨0, [157878271,7995391,1270531,1048573,16381,751], 123, 157878271⟩]
    (all_cons_true s2643 (all_cons_true s2644 rfl)) (by decide +kernel)

theorem s2648 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [6152191,1854991,1048573,16381,1663,127,61], 110, 6152191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [7995391,6152191,1854991,1048573,16381,1663,127], 127, 7995391⟩]
    (all_cons_true s2647 rfl) (by decide +kernel)

theorem s2654 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [573763,524287,16381,1663,607,127,61], 94, 573763⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [7995391,573763,524287,16381,1663,607,127], 111, 7995391⟩, ⟨0, [16777183,573763,16381,1663,607,127,61], 99, 16777183⟩]
    (all_cons_true s2652 (all_cons_true s2653 rfl)) (by decide +kernel)

theorem s2661 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [33554167,16777183,1048447,499423,39727,19423,751,127], 143, 33554167⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [636452863,33554167,16777183,1048447,499423,39727,751,127], 158, 636452863⟩]
    (all_cons_true s2660 rfl) (by decide +kernel)

theorem s2670 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [131071,19423,15607,8191,751,191,127,13], 95, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [155383,131071,15607,8191,751,191,127,13], 98, 155383⟩]
    (all_cons_true s2669 rfl) (by decide +kernel)

theorem s2673 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [131071,63127,16381,15607,751,191,127], 94, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [388111,131071,63127,16381,15607,751], 98, 388111⟩]
    (all_cons_true s2672 rfl) (by decide +kernel)

theorem s2678 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [1048447,19423,9931,1951,751,127], 84, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [5084671,1048447,19423,1951,751,127], 93, 5084671⟩]
    (all_cons_true s2677 rfl) (by decide +kernel)

theorem s2683 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [6007,1951,607,191,127,13], 60, 6007⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [9931,6007,1951,607,127], 62, 9931⟩]
    (all_cons_true s2682 rfl) (by decide +kernel)

theorem s2689 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [524287,388111,131071,50647,16381,6007,19], 110, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [776221,524287,131071,50647,16381,6007,19], 111, 776221⟩]
    (all_cons_true s2688 rfl) (by decide +kernel)

theorem s2696 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [15583,8191,6007,191,127,19,13], 71, 15583⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,15583,8191,6007,191,127,19,13], 88, 131071⟩, ⟨0, [39727,15583,8191,6007,127,19], 75, 39727⟩]
    (all_cons_true s2694 (all_cons_true s2695 rfl)) (by decide +kernel)

theorem s2700 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [9931,8191,751,487,127,19], 65, 9931⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [15583,9931,8191,751,127,19], 70, 15583⟩]
    (all_cons_true s2699 rfl) (by decide +kernel)

theorem s2704 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [524287,388111,131071,19423,487,47,13], 96, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [770047,524287,388111,131071,19423,487,13], 110, 770047⟩]
    (all_cons_true s2703 rfl) (by decide +kernel)

theorem s2711 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [524287,15583,607,191,127,47,13], 75, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [770047,524287,15583,607,191,127,13], 89, 770047⟩]
    (all_cons_true s2710 rfl) (by decide +kernel)

theorem s2717 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [1048447,524287,12241,751,607,487,127,13], 100, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,1048447,12241,751,607,487,127,13], 101, 1048573⟩]
    (all_cons_true s2716 rfl) (by decide +kernel)

theorem s2723 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [131071,50647,19423,8191,6121,751,127], 98, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [262111,131071,50647,19423,6121,751,127], 103, 262111⟩]
    (all_cons_true s2722 rfl) (by decide +kernel)

theorem s2727 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [131071,19423,8191,6121,751,487,127,13], 95, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [155383,131071,8191,6121,751,487,127,13], 98, 155383⟩]
    (all_cons_true s2726 rfl) (by decide +kernel)

theorem s2730 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [190753,131071,15583,8191,6121,607,13], 96, 190753⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [262111,190753,131071,15583,6121,607,13], 101, 262111⟩]
    (all_cons_true s2729 rfl) (by decide +kernel)

theorem s2736 : ShapeChecker.valid (HotList128.window) (fun _ => true) 17 ⟨0, [67108351,6152191,1994623,1566847,524287,19423,127,13], 143, 67108351⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [536866807,6152191,1994623,1566847,524287,19423,127,13], 146, 536866807⟩]
    (all_cons_true s2735 rfl) (by decide +kernel)

theorem s2741 : ShapeChecker.valid (HotList128.window) (fun _ => true) 17 ⟨0, [6152191,4194271,3109213,1994623,524287,19423,13], 133, 6152191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16777183,6152191,4194271,3109213,1994623,19423,13], 138, 16777183⟩]
    (all_cons_true s2740 rfl) (by decide +kernel)

theorem s2747 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [6152191,1994623,391711,131071,19423,127,13], 113, 6152191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [196870111,1994623,391711,131071,19423,127,13], 118, 196870111⟩]
    (all_cons_true s2746 rfl) (by decide +kernel)

theorem s2757 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [15583,8191,6007,3061,607,127,13], 80, 15583⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,15583,8191,6007,3061,607,127,13], 97, 131071⟩]
    (all_cons_true s2756 rfl) (by decide +kernel)

theorem s2759 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [19423,8191,6007,3061,487,127,13], 80, 19423⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [50647,19423,8191,6007,3061,127], 83, 50647⟩]
    (all_cons_true s2758 rfl) (by decide +kernel)

theorem s2762 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [524287,131071,101293,6121,6007,607,127], 103, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [783487,524287,131071,101293,6007,607,127], 110, 783487⟩]
    (all_cons_true s2761 rfl) (by decide +kernel)

theorem s2770 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [524287,155383,131071,26407,8191,6007,1531,487], 122, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,524287,155383,131071,26407,6007,1531,487], 129, 1048447⟩]
    (all_cons_true s2769 rfl) (by decide +kernel)

end SevenSegments
