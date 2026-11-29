import HotMain0005
import HotMain0006
import HotMain0030
import HotMain0031
import HotMain0045
import HotMain0046
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s467 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [63487,8191,1523,191,73,13], 66, 63487⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,63487,8191,1523,191,73,13], 83, 131071⟩]
    (all_cons_true s466 rfl) (by decide +kernel)

theorem s476 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [391711,190207,131071,9343,8191,1663,127], 106, 391711⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,391711,190207,131071,9343,8191,1663,127], 125, 524287⟩]
    (all_cons_true s475 rfl) (by decide +kernel)

theorem s483 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [262111,131071,12241,9343,1663,743,127], 98, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [391711,262111,131071,9343,1663,743,127], 103, 391711⟩]
    (all_cons_true s482 rfl) (by decide +kernel)

theorem s490 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [262111,131071,11887,9343,6121,1663,127], 101, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [380383,262111,131071,9343,6121,1663,127], 106, 380383⟩]
    (all_cons_true s489 rfl) (by decide +kernel)

theorem s502 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [11887,8191,6121,1663,127,73], 72, 11887⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [12241,11887,8191,1663,127,73], 73, 12241⟩, ⟨0, [16381,11887,6121,1663,127,73], 73, 16381⟩]
    (all_cons_true s499 (all_cons_true s501 rfl)) (by decide +kernel)

theorem s506 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [131071,18541,16381,12241,1663,743], 88, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,131071,18541,16381,12241,1663,743], 107, 524287⟩]
    (all_cons_true s505 rfl) (by decide +kernel)

theorem s516 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [9343,6121,1663,743,127], 62, 9343⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [11887,9343,6121,1663,127], 66, 11887⟩]
    (all_cons_true s515 rfl) (by decide +kernel)

theorem s522 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [95071,8191,3061,1663,127,73], 74, 95071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,95071,8191,3061,1663,127,73], 91, 131071⟩]
    (all_cons_true s521 rfl) (by decide +kernel)

theorem s526 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [95071,74167,8191,3061,1663], 77, 95071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,95071,74167,8191,3061,1663], 94, 131071⟩]
    (all_cons_true s525 rfl) (by decide +kernel)

theorem s540 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [97927,95071,52813,8191,73], 77, 97927⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,97927,95071,52813,8191,73], 94, 131071⟩]
    (all_cons_true s539 rfl) (by decide +kernel)

theorem s548 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [16381,12241,3301,2971,73], 66, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [95071,16381,12241,3301,73], 71, 95071⟩]
    (all_cons_true s547 rfl) (by decide +kernel)

theorem s557 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [26407,9343,8191,6121,2971], 74, 26407⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [95071,26407,9343,8191,6121], 79, 95071⟩]
    (all_cons_true s556 rfl) (by decide +kernel)

theorem s562 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [131071,52813,23767,16381,6121,73], 89, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,131071,52813,23767,16381,6121,73], 108, 524287⟩]
    (all_cons_true s561 rfl) (by decide +kernel)

theorem s580 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [9343,8191,7927,6121,6091,13], 77, 9343⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [12241,9343,8191,7927,6091,13], 78, 12241⟩]
    (all_cons_true s579 rfl) (by decide +kernel)

theorem s584 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [16381,12241,7927,6091,73,13], 72, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [24481,16381,7927,6091,73,13], 73, 24481⟩]
    (all_cons_true s583 rfl) (by decide +kernel)

theorem s591 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [8191,7591,6121,6091,991], 70, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [12241,8191,7591,6091,991], 71, 12241⟩]
    (all_cons_true s590 rfl) (by decide +kernel)

theorem s599 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [6121,1663,1523,991,73], 59, 6121⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,6121,1663,1523,991,73], 76, 131071⟩]
    (all_cons_true s598 rfl) (by decide +kernel)

theorem s604 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [7927,6091,1663,1531,73], 62, 7927⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,7927,6091,1663,1531,73], 75, 8191⟩]
    (all_cons_true s603 rfl) (by decide +kernel)

theorem s612 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [97927,24571,9343,8191,7927,1663,127], 97, 97927⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,97927,24571,9343,8191,7927,1663,127], 114, 131071⟩]
    (all_cons_true s611 rfl) (by decide +kernel)

theorem s617 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [16381,12241,9343,7927,6143,1663,127], 93, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [391711,16381,9343,7927,6143,1663,127], 98, 391711⟩]
    (all_cons_true s616 rfl) (by decide +kernel)

theorem s623 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [16381,12241,7927,6143,1663,127,73], 86, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [18541,16381,12241,7927,6143,1663], 87, 18541⟩]
    (all_cons_true s622 rfl) (by decide +kernel)

theorem s638 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [131071,126943,97927,1663,761,73], 86, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,131071,126943,97927,1663,761,73], 105, 524287⟩]
    (all_cons_true s637 rfl) (by decide +kernel)

theorem s644 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [391711,149503,131071,126943,1663,761], 99, 391711⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,391711,149503,131071,126943,1663,761], 118, 524287⟩]
    (all_cons_true s643 rfl) (by decide +kernel)

theorem s659 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [9343,8191,6121,1663,761,31], 73, 9343⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [12241,9343,8191,1663,761,31], 74, 12241⟩]
    (all_cons_true s658 rfl) (by decide +kernel)

theorem s676 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [131071,63487,16381,383,311,127,73], 86, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,131071,63487,16381,383,311,127,73], 105, 524287⟩]
    (all_cons_true s675 rfl) (by decide +kernel)

theorem s694 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [8126431,2096893,524287,131071,13183,12241,6143,73], 135, 8126431⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16777183,8126431,2096893,131071,13183,12241,6143,73], 140, 16777183⟩, ⟨0, [16252861,2096893,524287,131071,13183,12241,6143,73], 136, 16252861⟩]
    (all_cons_true s692 (all_cons_true s693 rfl)) (by decide +kernel)

theorem s713 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [1048447,783421,524287,131071,13183,6143,73,31], 122, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [2096893,783421,524287,131071,13183,6143,73,31], 123, 2096893⟩, ⟨0, [1572607,1048447,783421,524287,131071,13183,73,31], 130, 1572607⟩]
    (all_cons_true s709 (all_cons_true s712 rfl)) (by decide +kernel)

theorem s738 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [1048573,253951,210943,131071,97927,16381,6143,73], 131, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4194271,1048573,253951,210943,97927,16381,6143,73], 136, 4194271⟩]
    (all_cons_true s737 rfl) (by decide +kernel)

theorem s750 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [783421,524287,131071,63487,16381,6143,103,73], 120, 783421⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1572607,783421,524287,131071,63487,16381,103,73], 128, 1572607⟩]
    (all_cons_true s749 rfl) (by decide +kernel)

theorem s759 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [391711,253951,210943,149503,131071,16381,6143], 124, 391711⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,391711,253951,210943,149503,131071,16381,6143], 143, 524287⟩]
    (all_cons_true s758 rfl) (by decide +kernel)

theorem s775 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [24571,24481,8191,103,73,31], 69, 24571⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [253951,24571,24481,8191,103,73], 82, 253951⟩, ⟨0, [131071,24571,24481,8191,103,73,31], 86, 131071⟩, ⟨0, [210943,24571,24481,8191,73,31], 80, 210943⟩, ⟨0, [262111,24571,24481,103,73,31], 74, 262111⟩, ⟨0, [240607,24571,24481,8191,31], 74, 240607⟩]
    (all_cons_true s768 (all_cons_true s771 (all_cons_true s772 (all_cons_true s773 (all_cons_true s774 rfl))))) (by decide +kernel)

theorem s787 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [24571,12241,8191,103,73,31], 68, 24571⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [63487,24571,12241,8191,103,73], 79, 63487⟩, ⟨0, [97927,24571,8191,103,73,31], 71, 97927⟩, ⟨0, [131071,24571,12241,8191,103,73,31], 85, 131071⟩]
    (all_cons_true s781 (all_cons_true s784 (all_cons_true s786 rfl))) (by decide +kernel)

theorem s793 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [210943,131071,24571,9343,8191,6121,31], 102, 210943⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [253951,210943,131071,24571,9343,8191,6121], 115, 253951⟩, ⟨0, [262111,210943,131071,24571,9343,6121,31], 107, 262111⟩]
    (all_cons_true s791 (all_cons_true s792 rfl)) (by decide +kernel)

theorem s813 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨1, [4194271,524287,16381,13183,12241,9343,31], 111, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [33548287,4194271,524287,13183,12241,9343,31], 122, 33548287⟩, ⟨1, [16777183,4194271,16381,13183,12241,9343,31], 116, 16777183⟩, ⟨1, [32505793,4194271,16381,13183,12241,9343], 112, 32505793⟩]
    (all_cons_true s810 (all_cons_true s811 (all_cons_true s812 rfl))) (by decide +kernel)

theorem s820 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [253951,16381,13183,12241,9343], 83, 253951⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [391711,253951,16381,13183,9343], 88, 391711⟩]
    (all_cons_true s819 rfl) (by decide +kernel)

theorem s837 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [524287,210943,131071,126943,16381,6121,73], 114, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [12535807,524287,210943,131071,126943,16381,73], 125, 12535807⟩]
    (all_cons_true s836 rfl) (by decide +kernel)

theorem s850 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [524287,131071,79103,16381,6121,3967,73], 106, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [12535807,524287,131071,79103,16381,3967,73], 117, 12535807⟩]
    (all_cons_true s849 rfl) (by decide +kernel)

theorem s857 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [149503,131071,16381,6121,3967,103], 90, 149503⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [210943,149503,131071,16381,6121,3967], 101, 210943⟩]
    (all_cons_true s856 rfl) (by decide +kernel)

theorem s874 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [131071,12241,9343,3967,103], 73, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [210943,131071,12241,9343,3967], 84, 210943⟩, ⟨1, [391711,131071,9343,3967,103], 78, 391711⟩]
    (all_cons_true s872 (all_cons_true s873 rfl)) (by decide +kernel)

theorem s882 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [12241,3967,103,73], 49, 12241⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [13183,12241,3967,73], 56, 13183⟩]
    (all_cons_true s881 rfl) (by decide +kernel)

end SevenSegments
