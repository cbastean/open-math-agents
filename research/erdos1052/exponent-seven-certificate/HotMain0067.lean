import HotMain0021
import HotMain0022
import HotMain0023
import HotMain0039
import HotMain0040
import HotMain0041
import HotMain0042
import HotMain0053
import HotMain0060
import HotMain0061
import HotMain0062
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s2543 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [3104887,524287,131071,19423,8191,1663,751,61], 120, 3104887⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [3405823,3104887,524287,131071,19423,8191,751,61], 131, 3405823⟩, ⟨0, [4194271,3104887,524287,19423,8191,1663,751,61], 125, 4194271⟩]
    (all_cons_true s2540 (all_cons_true s2542 rfl)) (by decide +kernel)

theorem s2550 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [2096893,776221,131071,19423,1663,751,61], 107, 2096893⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4194271,2096893,776221,19423,1663,751,61], 112, 4194271⟩, ⟨0, [6152191,2096893,776221,131071,19423,1663,61], 120, 6152191⟩]
    (all_cons_true s2548 (all_cons_true s2549 rfl)) (by decide +kernel)

theorem s2565 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [64600897,7995391,1048573,1048447,573763,131071,127], 141, 64600897⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [67108351,64600897,7995391,1048573,1048447,573763,127], 150, 67108351⟩]
    (all_cons_true s2564 rfl) (by decide +kernel)

theorem s2570 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [67108351,7995391,1048573,1048447,573763,19423,1663,127], 149, 67108351⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [73441663,67108351,7995391,1048573,1048447,19423,1663,127], 156, 73441663⟩]
    (all_cons_true s2569 rfl) (by decide +kernel)

theorem s2581 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [7995391,6152191,4194271,2096893,1270531,1048573,19423,127], 159, 7995391⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [15990781,6152191,4194271,2096893,1270531,1048573,19423,127], 160, 15990781⟩]
    (all_cons_true s2580 rfl) (by decide +kernel)

theorem s2596 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [2096893,524287,499711,131071,19423,1663,751,191,127], 134, 2096893⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6152191,2096893,524287,499711,131071,19423,1663,191,127], 147, 6152191⟩, ⟨0, [4194271,2096893,524287,499711,19423,1663,751,191,127], 139, 4194271⟩]
    (all_cons_true s2591 (all_cons_true s2595 rfl)) (by decide +kernel)

theorem s2623 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [524287,388111,155383,8191,1663,751,61], 103, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [776221,524287,155383,8191,1663,751,61], 104, 776221⟩, ⟨0, [1048447,524287,388111,155383,1663,751,61], 110, 1048447⟩]
    (all_cons_true s2619 (all_cons_true s2622 rfl)) (by decide +kernel)

theorem s2637 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [524221,499711,388111,19423,1663,751], 100, 524221⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,524221,499711,388111,19423,1663,751], 119, 524287⟩]
    (all_cons_true s2636 rfl) (by decide +kernel)

theorem s2655 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [524287,16381,1663,751,607,191,127,61], 92, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,16381,1663,751,607,191,127,61], 93, 1048573⟩, ⟨0, [573763,524287,16381,1663,607,127,61], 94, 573763⟩]
    (all_cons_true s2651 (all_cons_true s2654 rfl)) (by decide +kernel)

theorem s2664 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [1048447,524287,499423,131071,39727,19423,751,127], 130, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4194271,1048447,524287,499423,39727,19423,751,127], 135, 4194271⟩]
    (all_cons_true s2663 rfl) (by decide +kernel)

theorem s2692 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [50647,16381,6007,191,127,19], 70, 50647⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,50647,16381,6007,191,127,19], 87, 131071⟩]
    (all_cons_true s2691 rfl) (by decide +kernel)

theorem s2709 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [19423,487,191,127,47,13], 56, 19423⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,19423,487,191,127,47,13], 73, 131071⟩, ⟨0, [155383,487,191,127,47,13], 59, 155383⟩]
    (all_cons_true s2707 (all_cons_true s2708 rfl)) (by decide +kernel)

theorem s2734 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [8191,6121,751,607,487,127,13], 73, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [12241,8191,751,607,487,127,13], 74, 12241⟩, ⟨0, [19423,8191,6121,751,487,127,13], 78, 19423⟩, ⟨0, [15583,8191,6121,751,607,127,13], 78, 15583⟩]
    (all_cons_true s2721 (all_cons_true s2728 (all_cons_true s2733 rfl))) (by decide +kernel)

theorem s2739 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [1566847,524287,131071,19423,15583,751,127,13], 114, 1566847⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1994623,1566847,524287,131071,19423,751,127,13], 121, 1994623⟩]
    (all_cons_true s2738 rfl) (by decide +kernel)

theorem s2744 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [1994623,524287,131071,19423,12241,751,127,13], 114, 1994623⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [3109213,1994623,524287,131071,19423,751,13], 115, 3109213⟩]
    (all_cons_true s2743 rfl) (by decide +kernel)

theorem s2765 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [50647,6121,6007,607,127], 66, 50647⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [101293,6121,6007,607,127], 67, 101293⟩]
    (all_cons_true s2764 rfl) (by decide +kernel)

theorem s2773 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [26407,19423,8191,6007,1531,487], 83, 26407⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,26407,19423,8191,6007,1531,487], 100, 131071⟩]
    (all_cons_true s2772 rfl) (by decide +kernel)

theorem s2788 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [8191,3301,1213,751,487,383], 71, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16381,3301,1213,751,487,383], 72, 16381⟩]
    (all_cons_true s2787 rfl) (by decide +kernel)

theorem s2806 : ShapeChecker.valid (HotList128.window) (fun _ => true) 15 ⟨0, [2096893,524287,499423,131071,24481,1663,1213,751,127], 137, 2096893⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6152191,2096893,524287,499423,131071,24481,1663,1213,127], 150, 6152191⟩, ⟨0, [12534271,2096893,524287,499423,131071,1663,1213,751,127], 146, 12534271⟩]
    (all_cons_true s2804 (all_cons_true s2805 rfl)) (by decide +kernel)

theorem s2820 : ShapeChecker.valid (HotList128.window) (fun _ => true) 16 ⟨0, [1048573,499423,131071,24481,8191,1663,1213,751,127], 130, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4194271,1048573,499423,24481,8191,1663,1213,751,127], 135, 4194271⟩, ⟨0, [3405823,1048573,499423,131071,24481,8191,1213,751,127], 141, 3405823⟩]
    (all_cons_true s2818 (all_cons_true s2819 rfl)) (by decide +kernel)

theorem s2835 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [308101,131071,24481,15607,8191,1663,751], 106, 308101⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [499423,308101,131071,24481,8191,1663,751], 111, 499423⟩, ⟨0, [524287,308101,131071,24481,15607,8191,1663,751], 125, 524287⟩]
    (all_cons_true s2828 (all_cons_true s2834 rfl)) (by decide +kernel)

theorem s2842 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [308101,262111,24481,15607,1663,751], 94, 308101⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [499423,308101,262111,24481,1663,751], 99, 499423⟩]
    (all_cons_true s2841 rfl) (by decide +kernel)

theorem s2858 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [15607,12241,6007,1663,1213,127], 77, 15607⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,15607,12241,6007,1663,1213,127], 94, 131071⟩]
    (all_cons_true s2857 rfl) (by decide +kernel)

theorem s2877 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [1663,1123,607,487,127], 55, 1663⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,1663,1123,607,487,127], 68, 8191⟩]
    (all_cons_true s2876 rfl) (by decide +kernel)

theorem s2888 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [29023,15583,751,127,13], 58, 29023⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,29023,15583,751,127,13], 75, 131071⟩]
    (all_cons_true s2887 rfl) (by decide +kernel)

theorem s2907 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [524287,499711,155383,131071,12241,8191,6007,103], 127, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,524287,499711,155383,131071,12241,6007,103], 134, 1048447⟩, ⟨0, [1566847,524287,499711,155383,131071,8191,6007,103], 134, 1566847⟩]
    (all_cons_true s2905 (all_cons_true s2906 rfl)) (by decide +kernel)

theorem s2919 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [524287,524221,391711,131071,19423,6007,103,61], 122, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,524221,391711,131071,19423,6007,103,61], 123, 1048573⟩]
    (all_cons_true s2918 rfl) (by decide +kernel)

theorem s2966 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [16381,13183,12241,751,607,61], 75, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [19423,16381,13183,12241,751,61], 80, 19423⟩]
    (all_cons_true s2965 rfl) (by decide +kernel)

theorem s2976 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [1048447,524287,499423,131071,19423,6007,1531,103], 128, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,1048447,499423,131071,19423,6007,1531,103], 129, 1048573⟩]
    (all_cons_true s2975 rfl) (by decide +kernel)

theorem s2992 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [1048573,155383,131071,16381,6007,1951,1531,103], 118, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [3135487,1048573,155383,131071,16381,6007,1951,103], 129, 3135487⟩, ⟨0, [4194271,1048573,155383,16381,6007,1951,1531,103], 123, 4194271⟩]
    (all_cons_true s2989 (all_cons_true s2991 rfl)) (by decide +kernel)

theorem s3008 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [98047,16381,6007,823,607,61], 77, 98047⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,98047,16381,6007,823,607,61], 94, 131071⟩]
    (all_cons_true s3007 rfl) (by decide +kernel)

theorem s3030 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [3061,1951,823,607,47], 56, 3061⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,3061,1951,823,607,47], 69, 8191⟩]
    (all_cons_true s3029 rfl) (by decide +kernel)

theorem s3039 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [1213,823,383,61,47], 49, 1213⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1531,1213,823,61,47], 51, 1531⟩]
    (all_cons_true s3038 rfl) (by decide +kernel)

theorem s3051 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [15583,8191,1531,607,103,47], 68, 15583⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,15583,8191,1531,607,103,47], 85, 131071⟩, ⟨0, [48991,15583,8191,607,103,47], 73, 48991⟩]
    (all_cons_true s3047 (all_cons_true s3050 rfl)) (by decide +kernel)

theorem s3062 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [19423,8191,1531,487,103,47], 68, 19423⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [48991,19423,8191,487,103,47], 73, 48991⟩, ⟨0, [131071,19423,8191,1531,487,103,47], 85, 131071⟩]
    (all_cons_true s3059 (all_cons_true s3061 rfl)) (by decide +kernel)

theorem s3069 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [131071,13183,8191,1531,607,487,47], 87, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,131071,13183,8191,1531,607,487,47], 106, 524287⟩]
    (all_cons_true s3068 rfl) (by decide +kernel)

theorem s3080 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [1048447,524287,131071,15583,3061,751,103,19], 111, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,1048447,131071,15583,3061,751,103,19], 112, 1048573⟩]
    (all_cons_true s3079 rfl) (by decide +kernel)

theorem s3107 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [823,487,383,47,19], 46, 823⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1531,823,487,47,19], 48, 1531⟩]
    (all_cons_true s3106 rfl) (by decide +kernel)

theorem s3119 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [524287,131071,16381,6121,6007,1951,823,19], 109, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1685503,524287,131071,16381,6121,6007,1951,19], 120, 1685503⟩, ⟨0, [1048573,131071,16381,6121,6007,1951,823,19], 110, 1048573⟩]
    (all_cons_true s3113 (all_cons_true s3118 rfl)) (by decide +kernel)

theorem s3131 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [15607,12241,8191,823,751,19], 73, 15607⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [24481,15607,8191,823,751,19], 74, 24481⟩]
    (all_cons_true s3130 rfl) (by decide +kernel)

end SevenSegments
