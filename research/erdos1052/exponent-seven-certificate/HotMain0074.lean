import HotMain0000
import HotMain0001
import HotMain0002
import HotMain0003
import HotMain0004
import HotMain0005
import HotMain0007
import HotMain0008
import HotMain0031
import HotMain0032
import HotMain0046
import HotMain0055
import HotMain0056
import HotMain0063
import HotMain0064
import HotMain0069
import HotMain0070
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s51 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [4194271,524287,253951,149503,16381,1663,191,127], 126, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [8126431,4194271,524287,149503,16381,1663,191,127], 131, 8126431⟩, ⟨1, [16777183,4194271,253951,149503,16381,1663,191,127], 131, 16777183⟩, ⟨0, [12189647,4194271,524287,149503,16381,1663,191,127], 130, 12189647⟩, ⟨1, [6758431,4194271,524287,253951,149503,16381,191], 131, 6758431⟩, ⟨1, [32505727,4194271,524287,149503,16381,1663,191,127], 133, 32505727⟩]
    (all_cons_true s42 (all_cons_true s47 (all_cons_true s48 (all_cons_true s49 (all_cons_true s50 rfl))))) (by decide +kernel)

theorem s115 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [1048573,776221,507901,131071,16381,1663,73], 117, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [4194271,1048573,776221,507901,16381,1663,73], 122, 4194271⟩, ⟨1, [3405823,1048573,776221,507901,131071,16381,73], 128, 3405823⟩]
    (all_cons_true s108 (all_cons_true s114 rfl)) (by decide +kernel)

theorem s143 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [388111,253951,242797,131071,16381], 96, 388111⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,388111,253951,242797,131071,16381], 115, 524287⟩, ⟨1, [507901,388111,242797,131071,16381], 97, 507901⟩]
    (all_cons_true s141 (all_cons_true s142 rfl)) (by decide +kernel)

theorem s159 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [485593,388111,131071,16381,31], 84, 485593⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,485593,388111,131071,16381,31], 103, 524287⟩]
    (all_cons_true s158 rfl) (by decide +kernel)

theorem s178 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [253951,223087,131071,16381,1663,127], 95, 253951⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,253951,223087,131071,16381,1663,127], 114, 524287⟩, ⟨1, [507901,223087,131071,16381,1663,127], 96, 507901⟩]
    (all_cons_true s170 (all_cons_true s177 rfl)) (by decide +kernel)

theorem s186 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [1048573,253951,195071,131071,16381,1663,191,73], 120, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1270531,1048573,253951,195071,131071,16381,73], 122, 1270531⟩]
    (all_cons_true s185 rfl) (by decide +kernel)

theorem s243 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [131071,63487,18541,8191,1663,191], 89, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,131071,63487,18541,8191,1663,191], 108, 524287⟩, ⟨1, [262111,131071,63487,18541,1663,191], 94, 262111⟩]
    (all_cons_true s241 (all_cons_true s242 rfl)) (by decide +kernel)

theorem s279 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [131071,126943,24571,9931,9343,8191,127], 104, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,131071,126943,24571,9931,9343,8191,127], 123, 524287⟩]
    (all_cons_true s278 rfl) (by decide +kernel)

theorem s297 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [24571,18541,16381,9931,3967], 77, 24571⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,24571,18541,16381,9931,3967], 94, 131071⟩]
    (all_cons_true s296 rfl) (by decide +kernel)

theorem s316 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [63463,18541,16381,6143,191,13], 77, 63463⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,63463,18541,16381,6143,191,13], 94, 131071⟩]
    (all_cons_true s315 rfl) (by decide +kernel)

theorem s331 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [63463,9343,8191,6143,191,127,13], 82, 63463⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,63463,9343,8191,6143,191,127,13], 99, 131071⟩]
    (all_cons_true s330 rfl) (by decide +kernel)

theorem s353 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [8191,7591,6143,3967,191,127], 74, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16381,7591,6143,3967,191,127], 75, 16381⟩]
    (all_cons_true s352 rfl) (by decide +kernel)

theorem s363 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [16381,7933,4583,127,73,13], 65, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [63463,16381,4583,127,73,13], 68, 63463⟩, ⟨0, [73327,16381,7933,127,73,13], 69, 73327⟩]
    (all_cons_true s361 (all_cons_true s362 rfl)) (by decide +kernel)

theorem s394 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [26407,16381,3967,191,73], 65, 26407⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [52813,16381,3967,191,73], 66, 52813⟩]
    (all_cons_true s393 rfl) (by decide +kernel)

theorem s407 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [26407,23801,8191,191,73], 65, 26407⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [52813,23801,8191,191,73], 66, 52813⟩]
    (all_cons_true s406 rfl) (by decide +kernel)

theorem s420 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [786271,524287,131071,52813,9343,8191,191,31], 119, 786271⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,786271,524287,131071,52813,9343,191,31], 126, 1048447⟩]
    (all_cons_true s419 rfl) (by decide +kernel)

theorem s437 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [4583,3301,73,31], 44, 4583⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,4583,3301,73,31], 57, 8191⟩]
    (all_cons_true s436 rfl) (by decide +kernel)

theorem s455 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [1487,191,127,73,13], 44, 1487⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,1487,191,127,73,13], 57, 8191⟩]
    (all_cons_true s454 rfl) (by decide +kernel)

theorem s463 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [131071,8191,1523,191,73,31,13], 72, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [149503,131071,8191,1523,191,31,13], 83, 149503⟩, ⟨0, [223087,131071,8191,1523,31,13], 76, 223087⟩]
    (all_cons_true s461 (all_cons_true s462 rfl)) (by decide +kernel)

theorem s486 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [12241,9343,8191,1663,743,127], 76, 12241⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,12241,9343,8191,1663,743,127], 93, 131071⟩, ⟨0, [97927,9343,8191,1663,743,127], 79, 97927⟩]
    (all_cons_true s484 (all_cons_true s485 rfl)) (by decide +kernel)

theorem s511 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [12241,8191,1663,743,127,73], 69, 12241⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16381,12241,1663,743,127,73], 70, 16381⟩]
    (all_cons_true s510 rfl) (by decide +kernel)

theorem s529 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [3061,2971,1663,127,73], 56, 3061⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,3061,2971,1663,127,73], 69, 8191⟩]
    (all_cons_true s528 rfl) (by decide +kernel)

theorem s544 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [26407,12241,8191,2971,73], 68, 26407⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [52813,12241,8191,2971,73], 69, 52813⟩]
    (all_cons_true s543 rfl) (by decide +kernel)

theorem s565 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [23767,16381,6121,3301,73], 68, 23767⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [26407,23767,16381,6121,73], 71, 26407⟩]
    (all_cons_true s564 rfl) (by decide +kernel)

theorem s587 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [7927,6121,6091,73,13], 57, 7927⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,7927,6121,6091,73,13], 70, 8191⟩]
    (all_cons_true s586 rfl) (by decide +kernel)

theorem s619 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [9343,8191,7927,6143,6121,1663,127], 91, 9343⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [12241,9343,8191,7927,6143,1663,127], 92, 12241⟩]
    (all_cons_true s618 rfl) (by decide +kernel)

theorem s647 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [126943,12241,1663,761,73], 66, 126943⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,126943,12241,1663,761,73], 83, 131071⟩]
    (all_cons_true s646 rfl) (by decide +kernel)

theorem s686 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [8191,383,311,127,73,31], 57, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16381,383,311,127,73,31], 58, 16381⟩, ⟨0, [18541,8191,383,311,31], 58, 18541⟩]
    (all_cons_true s681 (all_cons_true s685 rfl)) (by decide +kernel)

theorem s701 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [524287,253951,131071,13183,12241,8191,6143,73], 122, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,524287,253951,131071,13183,12241,6143,73], 129, 1048447⟩, ⟨0, [1048573,253951,131071,13183,12241,8191,6143,73], 123, 1048573⟩]
    (all_cons_true s698 (all_cons_true s700 rfl)) (by decide +kernel)

theorem s720 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [391711,131071,13183,8191,6143,73,31], 95, 391711⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,391711,131071,13183,8191,6143,73,31], 114, 524287⟩]
    (all_cons_true s719 rfl) (by decide +kernel)

theorem s741 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [210943,131071,97927,16381,6143,73,31], 98, 210943⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [253951,210943,131071,97927,16381,6143,73], 111, 253951⟩]
    (all_cons_true s740 rfl) (by decide +kernel)

theorem s754 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [131071,63487,16381,12241,6143,103,73], 95, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [391711,131071,63487,16381,6143,103,73], 100, 391711⟩, ⟨0, [240607,131071,63487,16381,12241,6143], 100, 240607⟩]
    (all_cons_true s752 (all_cons_true s753 rfl)) (by decide +kernel)

theorem s762 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [149503,131071,16381,12241,6143,103,31], 95, 149503⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [210943,149503,131071,16381,12241,6143,31], 106, 210943⟩]
    (all_cons_true s761 rfl) (by decide +kernel)

theorem s802 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [9343,8191,6143,6121,103,31], 72, 9343⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [24571,9343,8191,6121,103,31], 74, 24571⟩, ⟨0, [16381,9343,6143,6121,103,31], 73, 16381⟩]
    (all_cons_true s799 (all_cons_true s801 rfl)) (by decide +kernel)

theorem s821 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [16381,13183,12241,9343,31], 70, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [131071,16381,13183,12241,9343,31], 87, 131071⟩, ⟨1, [253951,16381,13183,12241,9343], 83, 253951⟩]
    (all_cons_true s816 (all_cons_true s820 rfl)) (by decide +kernel)

theorem s846 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [126943,16381,6121,103,73], 67, 126943⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [131071,126943,16381,6121,103,73], 84, 131071⟩]
    (all_cons_true s845 rfl) (by decide +kernel)

theorem s906 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [131071,9343,8191,7933,3061,103], 85, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,131071,9343,8191,7933,3061,103], 104, 524287⟩, ⟨1, [262111,131071,9343,7933,3061,103], 90, 262111⟩, ⟨1, [210943,131071,9343,8191,7933,3061], 96, 210943⟩]
    (all_cons_true s901 (all_cons_true s904 (all_cons_true s905 rfl))) (by decide +kernel)

theorem s925 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [8191,6143,3967,3061,103,73], 71, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16381,6143,3967,3061,103,73], 72, 16381⟩, ⟨0, [13183,8191,6143,3967,3061,73], 78, 13183⟩]
    (all_cons_true s922 (all_cons_true s924 rfl)) (by decide +kernel)

theorem s948 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [6121,4943,73,31], 45, 6121⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,6121,4943,73,31], 58, 8191⟩]
    (all_cons_true s947 rfl) (by decide +kernel)

theorem s1022 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [524287,131071,8191,3967,823,383,73], 96, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1048447,524287,131071,3967,823,383,73], 103, 1048447⟩, ⟨0, [786431,524287,131071,8191,3967,823,383,73], 114, 786431⟩, ⟨1, [1048573,131071,8191,3967,823,383,73], 97, 1048573⟩, ⟨0, [720947,524287,131071,8191,3967,383], 98, 720947⟩, ⟨1, [1568767,524287,131071,8191,3967,823,73], 108, 1568767⟩]
    (all_cons_true s998 (all_cons_true s1009 (all_cons_true s1018 (all_cons_true s1020 (all_cons_true s1021 rfl))))) (by decide +kernel)

end SevenSegments
