import HotMain0022
import HotMain0040
import HotMain0041
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s2563 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [255852511,67108351,64600897,1048573,1048447,573763,127], 155, 255852511⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [511705021,67108351,64600897,1048573,1048447,573763,127], 156, 511705021⟩]
    (all_cons_true s2562 rfl) (by decide +kernel)

theorem s2568 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [255852511,73441663,67108351,1048573,1048447,19423,1663,127], 161, 255852511⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [511705021,73441663,67108351,1048573,1048447,19423,1663,127], 162, 511705021⟩]
    (all_cons_true s2567 rfl) (by decide +kernel)

theorem s2579 : ShapeChecker.valid (HotList128.window) (fun _ => true) 16 ⟨0, [33554167,15990781,6152191,2096893,1270531,1048573,19423,127], 163, 33554167⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [49217527,33554167,15990781,2096893,1270531,1048573,19423,127], 166, 49217527⟩]
    (all_cons_true s2578 rfl) (by decide +kernel)

theorem s2594 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [16777183,4194271,2096893,499711,19423,1663,751,191,127], 144, 16777183⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [33554167,16777183,2096893,499711,19423,1663,751,191,127], 147, 33554167⟩]
    (all_cons_true s2593 rfl) (by decide +kernel)

theorem s2602 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [1048573,499711,131071,19423,8191,1663,751,191,127], 127, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1270531,1048573,499711,131071,19423,8191,751,127], 129, 1270531⟩]
    (all_cons_true s2601 rfl) (by decide +kernel)

theorem s2611 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [573763,262111,131071,19423,1663,127,61], 101, 573763⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [7995391,573763,262111,131071,19423,1663,127], 118, 7995391⟩]
    (all_cons_true s2610 rfl) (by decide +kernel)

theorem s2618 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [1048573,776221,155383,8191,1663,751,61], 105, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6152191,1048573,776221,155383,8191,1663,61], 118, 6152191⟩]
    (all_cons_true s2617 rfl) (by decide +kernel)

theorem s2628 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [262111,155383,1663,751,191,127,61], 85, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,262111,155383,1663,751,191,127,61], 104, 524287⟩, ⟨0, [388111,262111,155383,1663,751,61], 89, 388111⟩]
    (all_cons_true s2626 (all_cons_true s2627 rfl)) (by decide +kernel)

theorem s2631 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [499711,155383,8191,1663,751,191,127], 93, 499711⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,499711,155383,8191,1663,751,191,127], 112, 524287⟩]
    (all_cons_true s2630 rfl) (by decide +kernel)

theorem s2635 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [1048573,524221,499711,388111,19423,1663,751], 120, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6152191,1048573,524221,499711,388111,19423,1663], 133, 6152191⟩]
    (all_cons_true s2634 rfl) (by decide +kernel)

theorem s2646 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [1270531,1048573,16381,751,607,127,61], 95, 1270531⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [7995391,1270531,1048573,16381,751,607,127], 112, 7995391⟩]
    (all_cons_true s2645 rfl) (by decide +kernel)

theorem s2649 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [1854991,1048573,16381,1663,751,127,61], 97, 1854991⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6152191,1854991,1048573,16381,1663,127,61], 110, 6152191⟩]
    (all_cons_true s2648 rfl) (by decide +kernel)

theorem s2662 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [16777183,4194271,1048447,499423,39727,19423,751,127], 140, 16777183⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [33554167,16777183,1048447,499423,39727,19423,751,127], 143, 33554167⟩]
    (all_cons_true s2661 rfl) (by decide +kernel)

theorem s2674 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [63127,16381,15607,751,191,127], 77, 63127⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,63127,16381,15607,751,191,127], 94, 131071⟩]
    (all_cons_true s2673 rfl) (by decide +kernel)

theorem s2679 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [19423,9931,8191,1951,751,127], 77, 19423⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,19423,9931,1951,751,127], 84, 1048447⟩]
    (all_cons_true s2678 rfl) (by decide +kernel)

theorem s2690 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [388111,131071,50647,16381,6007,19], 91, 388111⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,388111,131071,50647,16381,6007,19], 110, 524287⟩]
    (all_cons_true s2689 rfl) (by decide +kernel)

theorem s2701 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [8191,751,487,191,127,19,13], 63, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [9931,8191,751,487,127,19], 65, 9931⟩]
    (all_cons_true s2700 rfl) (by decide +kernel)

theorem s2705 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [388111,131071,19423,487,47,13], 77, 388111⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,388111,131071,19423,487,47,13], 96, 524287⟩]
    (all_cons_true s2704 rfl) (by decide +kernel)

theorem s2712 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [15583,607,191,127,47,13], 56, 15583⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,15583,607,191,127,47,13], 75, 524287⟩]
    (all_cons_true s2711 rfl) (by decide +kernel)

theorem s2719 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [524287,12241,8191,751,607,487,127,13], 93, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,524287,12241,751,607,487,127,13], 100, 1048447⟩, ⟨0, [810367,524287,12241,8191,751,607,127], 100, 810367⟩]
    (all_cons_true s2717 (all_cons_true s2718 rfl)) (by decide +kernel)

theorem s2725 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [50647,19423,8191,6121,751,127], 81, 50647⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,50647,19423,8191,6121,751,127], 98, 131071⟩, ⟨0, [101293,19423,8191,6121,751,127], 82, 101293⟩]
    (all_cons_true s2723 (all_cons_true s2724 rfl)) (by decide +kernel)

theorem s2731 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [131071,15583,8191,6121,751,607,127,13], 95, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [190753,131071,15583,8191,6121,607,13], 96, 190753⟩]
    (all_cons_true s2730 rfl) (by decide +kernel)

theorem s2737 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [6152191,1994623,1566847,524287,131071,19423,127,13], 134, 6152191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [67108351,6152191,1994623,1566847,524287,19423,127,13], 143, 67108351⟩]
    (all_cons_true s2736 rfl) (by decide +kernel)

theorem s2742 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [4194271,3109213,1994623,524287,19423,751,13], 120, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6152191,4194271,3109213,1994623,524287,19423,13], 133, 6152191⟩]
    (all_cons_true s2741 rfl) (by decide +kernel)

theorem s2748 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [1994623,391711,131071,19423,751,127,13], 100, 1994623⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6152191,1994623,391711,131071,19423,127,13], 113, 6152191⟩]
    (all_cons_true s2747 rfl) (by decide +kernel)

theorem s2760 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [8191,6007,3061,607,487,127,13], 75, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [15583,8191,6007,3061,607,127,13], 80, 15583⟩, ⟨0, [19423,8191,6007,3061,487,127,13], 80, 19423⟩]
    (all_cons_true s2757 (all_cons_true s2759 rfl)) (by decide +kernel)

theorem s2763 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [131071,101293,6121,6007,607,127], 84, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,131071,101293,6121,6007,607,127], 103, 524287⟩]
    (all_cons_true s2762 rfl) (by decide +kernel)

theorem s2771 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [155383,131071,26407,8191,6007,1531,487], 103, 155383⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,155383,131071,26407,8191,6007,1531,487], 122, 524287⟩]
    (all_cons_true s2770 rfl) (by decide +kernel)

theorem s2777 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [15583,8191,6007,3301,1531,607], 80, 15583⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [26407,15583,8191,6007,1531,607], 83, 26407⟩]
    (all_cons_true s2776 rfl) (by decide +kernel)

theorem s2786 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [26407,16381,1213,751,487,383], 75, 26407⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,26407,16381,1213,751,487,383], 94, 524287⟩]
    (all_cons_true s2785 rfl) (by decide +kernel)

theorem s2794 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [1213,487,383,127,47,13], 53, 1213⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1531,1213,487,127,47,13], 55, 1531⟩]
    (all_cons_true s2793 rfl) (by decide +kernel)

theorem s2800 : ShapeChecker.valid (HotList128.window) (fun _ => true) 13 ⟨0, [63926143,6152191,2096893,524287,131071,24481,1663,1213,127], 157, 63926143⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [67108351,63926143,6152191,2096893,524287,24481,1663,1213,127], 166, 67108351⟩]
    (all_cons_true s2799 rfl) (by decide +kernel)

theorem s2809 : ShapeChecker.valid (HotList128.window) (fun _ => true) 14 ⟨0, [6152191,4194271,1048447,524287,499423,24481,1663,1213,127], 154, 6152191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6758431,6152191,4194271,1048447,524287,499423,24481,1213], 159, 6758431⟩]
    (all_cons_true s2808 rfl) (by decide +kernel)

theorem s2817 : ShapeChecker.valid (HotList128.window) (fun _ => true) 14 ⟨0, [6152191,4194271,1048573,499423,24481,8191,1663,1213,127], 148, 6152191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6758431,6152191,4194271,1048573,499423,24481,8191,1213], 153, 6758431⟩]
    (all_cons_true s2816 rfl) (by decide +kernel)

theorem s2825 : ShapeChecker.valid (HotList128.window) (fun _ => true) 16 ⟨0, [6152191,499423,308101,131071,24481,8191,1663], 124, 6152191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [9859231,6152191,499423,131071,24481,8191,1663], 129, 9859231⟩]
    (all_cons_true s2824 rfl) (by decide +kernel)

theorem s2831 : ShapeChecker.valid (HotList128.window) (fun _ => true) 16 ⟨0, [6152191,524287,308101,131071,24481,15607,8191,1663], 138, 6152191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [9859231,6152191,524287,131071,24481,15607,8191,1663], 143, 9859231⟩]
    (all_cons_true s2830 rfl) (by decide +kernel)

theorem s2840 : ShapeChecker.valid (HotList128.window) (fun _ => true) 16 ⟨0, [524221,499423,308101,24481,1663,751], 100, 524221⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,524221,499423,308101,24481,1663,751], 119, 524287⟩]
    (all_cons_true s2839 rfl) (by decide +kernel)

theorem s2848 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [24481,16381,1951,1663,1213,751,127], 86, 24481⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,24481,16381,1951,1663,1213,751,127], 103, 131071⟩]
    (all_cons_true s2847 rfl) (by decide +kernel)

theorem s2855 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [524287,131071,15607,12241,6007,1663,1213,127], 113, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16777183,131071,15607,12241,6007,1663,1213,127], 118, 16777183⟩]
    (all_cons_true s2854 rfl) (by decide +kernel)

theorem s2872 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [16381,1663,1123,607,487,127], 69, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [19423,16381,1663,1123,487,127], 74, 19423⟩]
    (all_cons_true s2871 rfl) (by decide +kernel)

end SevenSegments
