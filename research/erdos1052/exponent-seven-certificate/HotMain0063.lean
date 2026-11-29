import HotMain0001
import HotMain0003
import HotMain0028
import HotMain0029
import HotMain0030
import HotMain0044
import HotMain0045
import HotMain0055
import HotMain0056
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s29 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [16777183,8126431,4194271,149503,16381,1663,191,127], 136, 16777183⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [2147483647,16777183,8126431,4194271,149503,16381,1663,191,127], 167, 2147483647⟩]
    (all_cons_true s28 rfl) (by decide +kernel)

theorem s61 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [8126431,3405823,524287,149503,131071,16381,191,127], 137, 8126431⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [260045791,3405823,524287,149503,131071,16381,191,127], 142, 260045791⟩, ⟨0, [229636607,8126431,3405823,524287,131071,16381,191,127], 146, 229636607⟩]
    (all_cons_true s58 (all_cons_true s60 rfl)) (by decide +kernel)

theorem s95 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [524287,388111,149503,131071,16381,1663,31], 112, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1048573,388111,149503,131071,16381,1663,31], 113, 1048573⟩, ⟨1, [776221,524287,149503,131071,16381,1663,31], 113, 776221⟩, ⟨0, [786431,524287,388111,149503,131071,16381,1663,31], 130, 786431⟩]
    (all_cons_true s90 (all_cons_true s93 (all_cons_true s94 rfl))) (by decide +kernel)

theorem s105 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨1, [33548287,4194271,1048573,776221,507901,1663,73], 133, 33548287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [33554167,33548287,1048573,776221,507901,1663,73], 136, 33554167⟩]
    (all_cons_true s104 rfl) (by decide +kernel)

theorem s138 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [4194271,524287,388111,253951,242797,16381], 120, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [8126431,4194271,524287,388111,242797,16381], 125, 8126431⟩, ⟨1, [16777183,4194271,388111,253951,242797,16381], 125, 16777183⟩]
    (all_cons_true s136 (all_cons_true s137 rfl)) (by decide +kernel)

theorem s157 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [776221,524287,485593,131071,16381,31], 104, 776221⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1048573,776221,485593,131071,16381,31], 105, 1048573⟩]
    (all_cons_true s156 rfl) (by decide +kernel)

theorem s166 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [786431,524287,253951,223087,131071,16381,1663,127], 132, 786431⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,786431,253951,223087,131071,16381,1663,127], 133, 1048573⟩]
    (all_cons_true s165 rfl) (by decide +kernel)

theorem s177 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [507901,223087,131071,16381,1663,127], 96, 507901⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,507901,223087,131071,16381,1663,127], 115, 524287⟩]
    (all_cons_true s176 rfl) (by decide +kernel)

theorem s184 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [8126431,1270531,1048573,195071,131071,16381,73], 127, 8126431⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [12484543,8126431,1270531,1048573,131071,16381,73], 133, 12484543⟩]
    (all_cons_true s183 rfl) (by decide +kernel)

theorem s197 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [74167,16381,1663,191,31], 64, 74167⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [253951,74167,16381,1663,191], 77, 253951⟩]
    (all_cons_true s196 rfl) (by decide +kernel)

theorem s236 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [1048447,524287,131071,63487,18541,1663,191], 115, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1048573,1048447,131071,63487,18541,1663,191], 116, 1048573⟩, ⟨1, [1270531,1048447,524287,131071,63487,18541], 117, 1270531⟩, ⟨1, [2096893,524287,131071,63487,18541,1663,191], 116, 2096893⟩]
    (all_cons_true s228 (all_cons_true s232 (all_cons_true s235 rfl))) (by decide +kernel)

theorem s249 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [131071,79823,18541,8191,191,31], 82, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [253951,131071,79823,18541,8191,191], 95, 253951⟩]
    (all_cons_true s248 rfl) (by decide +kernel)

theorem s273 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [1048447,524287,131071,126943,24571,9931,9343,127], 130, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,1048447,131071,126943,24571,9931,9343,127], 131, 1048573⟩, ⟨0, [2096893,524287,131071,126943,24571,9931,9343,127], 131, 2096893⟩]
    (all_cons_true s271 (all_cons_true s272 rfl)) (by decide +kernel)

theorem s286 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [19861,9343,8191,6143,3967,127], 81, 19861⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,19861,9343,8191,6143,3967,127], 98, 131071⟩]
    (all_cons_true s285 rfl) (by decide +kernel)

theorem s295 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [524287,131071,24571,18541,16381,9931,3967], 113, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [786271,524287,131071,18541,16381,9931,3967], 118, 786271⟩, ⟨0, [1048573,131071,24571,18541,16381,9931,3967], 114, 1048573⟩]
    (all_cons_true s292 (all_cons_true s294 rfl)) (by decide +kernel)

theorem s304 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [19861,18541,8191,6143,3967], 75, 19861⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [24571,19861,18541,8191,3967], 77, 24571⟩]
    (all_cons_true s303 rfl) (by decide +kernel)

theorem s314 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [524287,131071,63463,18541,16381,6143,191,13], 113, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,131071,63463,18541,16381,6143,191,13], 114, 1048573⟩]
    (all_cons_true s313 rfl) (by decide +kernel)

theorem s322 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [63463,24571,16381,191,127,73,13], 78, 63463⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [74167,63463,24571,16381,191,13], 81, 74167⟩]
    (all_cons_true s321 rfl) (by decide +kernel)

theorem s329 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [262111,131071,63463,9343,6143,191,127,13], 104, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [388111,262111,131071,63463,9343,6143,13], 108, 388111⟩]
    (all_cons_true s328 rfl) (by decide +kernel)

theorem s351 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [24571,16381,7591,3967,191,127], 77, 24571⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [60727,24571,16381,3967,191,127], 80, 60727⟩]
    (all_cons_true s350 rfl) (by decide +kernel)

theorem s360 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [131071,63463,16381,4583,127,73,13], 85, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,131071,63463,16381,4583,127,73,13], 104, 524287⟩]
    (all_cons_true s359 rfl) (by decide +kernel)

theorem s377 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨1, [7933,191,127,73,13], 48, 7933⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [8191,7933,191,127,73,13], 61, 8191⟩]
    (all_cons_true s376 rfl) (by decide +kernel)

theorem s388 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [131071,52813,16381,3967,191,73], 83, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,131071,52813,16381,3967,191,73], 102, 524287⟩]
    (all_cons_true s387 rfl) (by decide +kernel)

theorem s400 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [9343,8191,3967,3301,191], 68, 9343⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [126943,9343,8191,3301,191], 73, 126943⟩]
    (all_cons_true s399 rfl) (by decide +kernel)

theorem s405 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [95203,52813,8191,191,73], 68, 95203⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,95203,52813,8191,191,73], 85, 131071⟩]
    (all_cons_true s404 rfl) (by decide +kernel)

theorem s418 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [2096893,786271,524287,131071,52813,9343,191,31], 127, 2096893⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4194271,2096893,786271,524287,52813,9343,191,31], 132, 4194271⟩]
    (all_cons_true s417 rfl) (by decide +kernel)

theorem s435 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [9343,8191,4583,3301,31], 64, 9343⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [26407,9343,8191,4583,31], 67, 26407⟩]
    (all_cons_true s434 rfl) (by decide +kernel)

theorem s452 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [131071,8191,1487,191,127,73,13], 74, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,131071,8191,1487,191,127,73,13], 93, 524287⟩, ⟨0, [388111,131071,8191,1487,73,13], 78, 388111⟩]
    (all_cons_true s449 (all_cons_true s451 rfl)) (by decide +kernel)

theorem s460 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [253951,149503,131071,8191,1523,191,13], 96, 253951⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [262111,253951,149503,131071,1523,191,13], 101, 262111⟩]
    (all_cons_true s459 rfl) (by decide +kernel)

theorem s479 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [190207,131071,12241,9343,8191,1663,127], 101, 190207⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [391711,190207,131071,9343,8191,1663,127], 106, 391711⟩, ⟨0, [262111,190207,131071,12241,9343,1663,127], 106, 262111⟩]
    (all_cons_true s476 (all_cons_true s478 rfl)) (by decide +kernel)

theorem s493 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [131071,11887,9343,8191,6121,1663,127], 96, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [262111,131071,11887,9343,6121,1663,127], 101, 262111⟩, ⟨0, [380383,131071,9343,8191,6121,1663,127], 101, 380383⟩]
    (all_cons_true s490 (all_cons_true s492 rfl)) (by decide +kernel)

theorem s509 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [18541,16381,12241,1663,743], 71, 18541⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,18541,16381,12241,1663,743], 88, 131071⟩, ⟨0, [190207,18541,16381,12241,1663], 79, 190207⟩]
    (all_cons_true s506 (all_cons_true s508 rfl)) (by decide +kernel)

theorem s527 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [74167,8191,3061,2971,1663], 72, 74167⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [95071,74167,8191,3061,1663], 77, 95071⟩]
    (all_cons_true s526 rfl) (by decide +kernel)

theorem s541 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [95071,52813,12241,8191,73], 74, 95071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,95071,52813,12241,8191,73], 91, 131071⟩, ⟨0, [97927,95071,52813,8191,73], 77, 97927⟩]
    (all_cons_true s536 (all_cons_true s540 rfl)) (by decide +kernel)

theorem s558 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [9343,8191,6121,3301,2971], 71, 9343⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [26407,9343,8191,6121,2971], 74, 26407⟩]
    (all_cons_true s557 rfl) (by decide +kernel)

theorem s563 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [52813,23767,16381,6121,73], 72, 52813⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,52813,23767,16381,6121,73], 89, 131071⟩]
    (all_cons_true s562 rfl) (by decide +kernel)

theorem s585 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [12241,8191,7927,6091,73,13], 71, 12241⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16381,12241,7927,6091,73,13], 72, 16381⟩]
    (all_cons_true s584 rfl) (by decide +kernel)

theorem s592 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [7591,6121,6091,991], 57, 7591⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,7591,6121,6091,991], 70, 8191⟩]
    (all_cons_true s591 rfl) (by decide +kernel)

theorem s600 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [3061,1663,1523,991,73], 58, 3061⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6121,1663,1523,991,73], 59, 6121⟩]
    (all_cons_true s599 rfl) (by decide +kernel)

theorem s605 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [6091,1663,1531,991,73], 59, 6091⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [7927,6091,1663,1531,73], 62, 7927⟩]
    (all_cons_true s604 rfl) (by decide +kernel)

end SevenSegments
