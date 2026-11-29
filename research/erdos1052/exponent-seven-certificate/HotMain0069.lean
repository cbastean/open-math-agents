import HotMain0000
import HotMain0001
import HotMain0002
import HotMain0004
import HotMain0005
import HotMain0028
import HotMain0030
import HotMain0044
import HotMain0045
import HotMain0055
import HotMain0056
import HotMain0063
import HotMain0064
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s42 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [8126431,4194271,524287,149503,16381,1663,191,127], 131, 8126431⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [33554167,8126431,524287,149503,16381,1663,191,127], 134, 33554167⟩, ⟨1, [16777183,8126431,4194271,149503,16381,1663,191,127], 136, 16777183⟩, ⟨1, [33548287,8126431,4194271,524287,149503,1663,191,127], 142, 33548287⟩, ⟨1, [54493183,8126431,4194271,524287,149503,16381,191,127], 146, 54493183⟩]
    (all_cons_true s13 (all_cons_true s29 (all_cons_true s40 (all_cons_true s41 rfl)))) (by decide +kernel)

theorem s64 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [3405823,524287,253951,149503,131071,16381,191,127], 132, 3405823⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [8126431,3405823,524287,149503,131071,16381,191,127], 137, 8126431⟩, ⟨1, [16777183,3405823,253951,149503,131071,16381,191,127], 137, 16777183⟩]
    (all_cons_true s61 (all_cons_true s63 rfl)) (by decide +kernel)

theorem s96 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [388111,149503,131071,16381,1663,31], 93, 388111⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,388111,149503,131071,16381,1663,31], 112, 524287⟩]
    (all_cons_true s95 rfl) (by decide +kernel)

theorem s108 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨1, [4194271,1048573,776221,507901,16381,1663,73], 122, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [33548287,4194271,1048573,776221,507901,1663,73], 133, 33548287⟩, ⟨1, [33554167,1048573,776221,507901,16381,1663,73], 125, 33554167⟩]
    (all_cons_true s105 (all_cons_true s107 rfl)) (by decide +kernel)

theorem s141 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [524287,388111,253951,242797,131071,16381], 115, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [4194271,524287,388111,253951,242797,16381], 120, 4194271⟩, ⟨1, [3104887,524287,253951,242797,131071,16381], 118, 3104887⟩, ⟨0, [3145721,388111,253951,242797,131071,16381], 116, 3145721⟩]
    (all_cons_true s138 (all_cons_true s139 (all_cons_true s140 rfl))) (by decide +kernel)

theorem s158 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [524287,485593,388111,131071,16381,31], 103, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [776221,524287,485593,131071,16381,31], 104, 776221⟩]
    (all_cons_true s157 rfl) (by decide +kernel)

theorem s170 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [524287,253951,223087,131071,16381,1663,127], 114, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [786431,524287,253951,223087,131071,16381,1663,127], 132, 786431⟩, ⟨0, [780287,524287,253951,223087,131071,16381,1663], 125, 780287⟩]
    (all_cons_true s166 (all_cons_true s169 rfl)) (by decide +kernel)

theorem s185 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [1270531,1048573,253951,195071,131071,16381,73], 122, 1270531⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8126431,1270531,1048573,195071,131071,16381,73], 127, 8126431⟩]
    (all_cons_true s184 rfl) (by decide +kernel)

theorem s241 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [524287,131071,63487,18541,8191,1663,191], 108, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1048447,524287,131071,63487,18541,1663,191], 115, 1048447⟩, ⟨1, [1048573,131071,63487,18541,8191,1663,191], 109, 1048573⟩, ⟨0, [786431,524287,131071,63487,18541,8191,1663,191], 126, 786431⟩]
    (all_cons_true s236 (all_cons_true s239 (all_cons_true s240 rfl))) (by decide +kernel)

theorem s250 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [79823,18541,8191,191,31], 65, 79823⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,79823,18541,8191,191,31], 82, 131071⟩]
    (all_cons_true s249 rfl) (by decide +kernel)

theorem s278 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [524287,131071,126943,24571,9931,9343,8191,127], 123, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,524287,131071,126943,24571,9931,9343,127], 130, 1048447⟩, ⟨0, [786271,524287,131071,126943,9931,9343,8191,127], 128, 786271⟩]
    (all_cons_true s273 (all_cons_true s277 rfl)) (by decide +kernel)

theorem s296 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [131071,24571,18541,16381,9931,3967], 94, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,131071,24571,18541,16381,9931,3967], 113, 524287⟩]
    (all_cons_true s295 rfl) (by decide +kernel)

theorem s305 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [18541,9931,8191,6143,3967], 74, 18541⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [19861,18541,8191,6143,3967], 75, 19861⟩]
    (all_cons_true s304 rfl) (by decide +kernel)

theorem s315 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [131071,63463,18541,16381,6143,191,13], 94, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,131071,63463,18541,16381,6143,191,13], 113, 524287⟩]
    (all_cons_true s314 rfl) (by decide +kernel)

theorem s323 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [24571,16381,7933,191,127,73,13], 75, 24571⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [63463,24571,16381,191,127,73,13], 78, 63463⟩]
    (all_cons_true s322 rfl) (by decide +kernel)

theorem s330 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [131071,63463,9343,8191,6143,191,127,13], 99, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [262111,131071,63463,9343,6143,191,127,13], 104, 262111⟩]
    (all_cons_true s329 rfl) (by decide +kernel)

theorem s352 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [16381,7591,6143,3967,191,127], 75, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [24571,16381,7591,3967,191,127], 77, 24571⟩]
    (all_cons_true s351 rfl) (by decide +kernel)

theorem s361 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [63463,16381,4583,127,73,13], 68, 63463⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,63463,16381,4583,127,73,13], 85, 131071⟩]
    (all_cons_true s360 rfl) (by decide +kernel)

theorem s393 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [52813,16381,3967,191,73], 66, 52813⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [131071,52813,16381,3967,191,73], 83, 131071⟩, ⟨1, [126943,52813,16381,191,73], 71, 126943⟩]
    (all_cons_true s388 (all_cons_true s392 rfl)) (by decide +kernel)

theorem s406 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [52813,23801,8191,191,73], 66, 52813⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [95203,52813,8191,191,73], 68, 95203⟩]
    (all_cons_true s405 rfl) (by decide +kernel)

theorem s419 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [1048447,786271,524287,131071,52813,9343,191,31], 126, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [2096893,786271,524287,131071,52813,9343,191,31], 127, 2096893⟩]
    (all_cons_true s418 rfl) (by decide +kernel)

theorem s436 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [8191,4583,3301,73,31], 57, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [9343,8191,4583,3301,31], 64, 9343⟩]
    (all_cons_true s435 rfl) (by decide +kernel)

theorem s454 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [8191,1487,191,127,73,13], 57, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,8191,1487,191,127,73,13], 74, 131071⟩, ⟨0, [149503,8191,1487,191,127,13], 68, 149503⟩]
    (all_cons_true s452 (all_cons_true s453 rfl)) (by decide +kernel)

theorem s461 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [149503,131071,8191,1523,191,31,13], 83, 149503⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [253951,149503,131071,8191,1523,191,13], 96, 253951⟩]
    (all_cons_true s460 rfl) (by decide +kernel)

theorem s484 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [131071,12241,9343,8191,1663,743,127], 93, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [190207,131071,12241,9343,8191,1663,127], 101, 190207⟩, ⟨0, [262111,131071,12241,9343,1663,743,127], 98, 262111⟩]
    (all_cons_true s479 (all_cons_true s483 rfl)) (by decide +kernel)

theorem s494 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [11887,9343,8191,6121,1663,127], 79, 11887⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,11887,9343,8191,6121,1663,127], 96, 131071⟩]
    (all_cons_true s493 rfl) (by decide +kernel)

theorem s510 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [16381,12241,1663,743,127,73], 70, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [18541,16381,12241,1663,743], 71, 18541⟩]
    (all_cons_true s509 rfl) (by decide +kernel)

theorem s528 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [8191,3061,2971,1663,127,73], 69, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [95071,8191,3061,1663,127,73], 74, 95071⟩, ⟨0, [74167,8191,3061,2971,1663], 72, 74167⟩]
    (all_cons_true s522 (all_cons_true s527 rfl)) (by decide +kernel)

theorem s543 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [52813,12241,8191,2971,73], 69, 52813⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [95071,52813,12241,8191,73], 74, 95071⟩, ⟨0, [131071,52813,12241,8191,2971,73], 86, 131071⟩]
    (all_cons_true s541 (all_cons_true s542 rfl)) (by decide +kernel)

theorem s564 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [26407,23767,16381,6121,73], 71, 26407⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [52813,23767,16381,6121,73], 72, 52813⟩]
    (all_cons_true s563 rfl) (by decide +kernel)

theorem s586 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [8191,7927,6121,6091,73,13], 70, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [9343,8191,7927,6121,6091,13], 77, 9343⟩, ⟨0, [12241,8191,7927,6091,73,13], 71, 12241⟩]
    (all_cons_true s580 (all_cons_true s585 rfl)) (by decide +kernel)

theorem s606 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [1663,1531,1523,991,73], 57, 1663⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [3061,1663,1523,991,73], 58, 3061⟩, ⟨0, [6091,1663,1531,991,73], 59, 6091⟩]
    (all_cons_true s600 (all_cons_true s605 rfl)) (by decide +kernel)

theorem s618 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [12241,9343,8191,7927,6143,1663,127], 92, 12241⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [24571,12241,9343,8191,7927,1663,127], 94, 24571⟩, ⟨0, [16381,12241,9343,7927,6143,1663,127], 93, 16381⟩]
    (all_cons_true s613 (all_cons_true s617 rfl)) (by decide +kernel)

theorem s640 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [97927,3967,1663,761,73], 64, 97927⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [126943,97927,1663,761,73], 69, 126943⟩]
    (all_cons_true s639 rfl) (by decide +kernel)

theorem s646 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [131071,126943,12241,1663,761,73], 83, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [149503,131071,126943,12241,1663,761], 94, 149503⟩]
    (all_cons_true s645 rfl) (by decide +kernel)

theorem s661 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [6121,1663,761,73,31], 53, 6121⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,6121,1663,761,73,31], 66, 8191⟩]
    (all_cons_true s660 rfl) (by decide +kernel)

theorem s681 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [16381,383,311,127,73,31], 58, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [63487,16381,383,311,127,73], 69, 63487⟩, ⟨0, [74167,16381,383,311,31], 61, 74167⟩, ⟨0, [98047,16381,311,127,73,31], 66, 98047⟩]
    (all_cons_true s677 (all_cons_true s679 (all_cons_true s680 rfl))) (by decide +kernel)

theorem s698 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [1048447,524287,253951,131071,13183,12241,6143,73], 129, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [2096893,524287,253951,131071,13183,12241,6143,73], 130, 2096893⟩, ⟨0, [1572607,1048447,524287,253951,131071,13183,12241,73], 137, 1572607⟩, ⟨0, [4194271,1048447,524287,253951,13183,12241,6143,73], 134, 4194271⟩]
    (all_cons_true s695 (all_cons_true s696 (all_cons_true s697 rfl))) (by decide +kernel)

theorem s719 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [524287,391711,131071,13183,8191,6143,73,31], 114, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [783421,524287,131071,13183,8191,6143,73,31], 115, 783421⟩, ⟨0, [1048447,524287,391711,131071,13183,6143,73,31], 121, 1048447⟩]
    (all_cons_true s717 (all_cons_true s718 rfl)) (by decide +kernel)

theorem s740 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [253951,210943,131071,97927,16381,6143,73], 111, 253951⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,253951,210943,131071,97927,16381,6143,73], 130, 524287⟩]
    (all_cons_true s739 rfl) (by decide +kernel)

end SevenSegments
