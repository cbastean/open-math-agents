import HotMain0003
import HotMain0004
import HotMain0029
import HotMain0030
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s358 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [16777183,131071,63463,16381,4583,127,73,13], 109, 16777183⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [18771967,16777183,131071,63463,16381,127,73,13], 121, 18771967⟩]
    (all_cons_true s357 rfl) (by decide +kernel)

theorem s366 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [63463,18541,8191,4583,13], 68, 63463⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,63463,18541,8191,4583,13], 85, 131071⟩]
    (all_cons_true s365 rfl) (by decide +kernel)

theorem s375 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [9343,8191,7933,191,127,13], 68, 9343⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [9931,9343,8191,7933,127], 70, 9931⟩]
    (all_cons_true s374 rfl) (by decide +kernel)

theorem s385 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [4194271,524287,52813,16381,3967,191,73], 107, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [16777183,4194271,52813,16381,3967,191,73], 112, 16777183⟩, ⟨1, [12123151,4194271,524287,52813,16381,73], 111, 12123151⟩, ⟨0, [9388031,4194271,524287,52813,16381,3967,73], 121, 9388031⟩]
    (all_cons_true s381 (all_cons_true s383 (all_cons_true s384 rfl))) (by decide +kernel)

theorem s392 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [126943,52813,16381,191,73], 71, 126943⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,126943,52813,16381,191,73], 90, 524287⟩]
    (all_cons_true s391 rfl) (by decide +kernel)

theorem s398 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [131071,126943,9343,8191,3301,191], 90, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,131071,126943,9343,8191,3301,191], 109, 524287⟩]
    (all_cons_true s397 rfl) (by decide +kernel)

theorem s403 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [149503,131071,95203,52813,8191,191], 96, 149503⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,149503,131071,95203,52813,8191,191], 115, 524287⟩]
    (all_cons_true s402 rfl) (by decide +kernel)

theorem s416 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [16777183,4194271,2096893,786271,52813,9343,191,31], 137, 16777183⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [33554167,16777183,2096893,786271,52813,9343,191,31], 140, 33554167⟩]
    (all_cons_true s415 rfl) (by decide +kernel)

theorem s433 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [131071,26407,9343,8191,4583,31], 84, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [253951,131071,26407,9343,8191,4583], 97, 253951⟩]
    (all_cons_true s432 rfl) (by decide +kernel)

theorem s448 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [1048447,524287,131071,1487,191,127,73,13], 100, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [97452031,1048447,524287,131071,191,127,73,13], 116, 97452031⟩, ⟨0, [99356671,1048447,524287,131071,1487,73,13], 112, 99356671⟩]
    (all_cons_true s446 (all_cons_true s447 rfl)) (by decide +kernel)

theorem s458 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [524221,253951,149503,131071,1523,191,13], 102, 524221⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,524221,253951,149503,131071,1523,191,13], 121, 524287⟩]
    (all_cons_true s457 rfl) (by decide +kernel)

theorem s466 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [131071,63487,8191,1523,191,73,13], 83, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,131071,63487,8191,1523,191,73,13], 102, 524287⟩]
    (all_cons_true s465 rfl) (by decide +kernel)

theorem s475 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [524287,391711,190207,131071,9343,8191,1663,127], 125, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [783421,524287,190207,131071,9343,8191,1663,127], 126, 783421⟩]
    (all_cons_true s474 rfl) (by decide +kernel)

theorem s482 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [391711,262111,131071,9343,1663,743,127], 103, 391711⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524221,391711,131071,9343,1663,743,127], 104, 524221⟩]
    (all_cons_true s481 rfl) (by decide +kernel)

theorem s489 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [380383,262111,131071,9343,6121,1663,127], 106, 380383⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,380383,262111,131071,9343,6121,1663,127], 125, 524287⟩]
    (all_cons_true s488 rfl) (by decide +kernel)

theorem s499 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [12241,11887,8191,1663,127,73], 73, 12241⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [74167,12241,11887,8191,1663], 76, 74167⟩, ⟨0, [97927,11887,8191,1663,127,73], 76, 97927⟩]
    (all_cons_true s497 (all_cons_true s498 rfl)) (by decide +kernel)

theorem s505 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [524287,131071,18541,16381,12241,1663,743], 107, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,131071,18541,16381,12241,1663,743], 108, 1048573⟩]
    (all_cons_true s504 rfl) (by decide +kernel)

theorem s515 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [11887,9343,6121,1663,127], 66, 11887⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [12241,11887,9343,1663,127], 67, 12241⟩]
    (all_cons_true s514 rfl) (by decide +kernel)

theorem s521 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [131071,95071,8191,3061,1663,127,73], 91, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [149503,131071,95071,8191,3061,1663,127], 102, 149503⟩]
    (all_cons_true s520 rfl) (by decide +kernel)

theorem s525 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [131071,95071,74167,8191,3061,1663], 94, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,131071,95071,74167,8191,3061,1663], 113, 524287⟩]
    (all_cons_true s524 rfl) (by decide +kernel)

theorem s536 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [131071,95071,52813,12241,8191,73], 91, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [149503,131071,95071,52813,12241,8191], 102, 149503⟩, ⟨0, [262111,131071,95071,52813,12241,73], 96, 262111⟩]
    (all_cons_true s533 (all_cons_true s535 rfl)) (by decide +kernel)

theorem s539 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [131071,97927,95071,52813,8191,73], 94, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,131071,97927,95071,52813,8191,73], 113, 524287⟩]
    (all_cons_true s538 rfl) (by decide +kernel)

theorem s547 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [95071,16381,12241,3301,73], 71, 95071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,95071,16381,12241,3301,73], 88, 131071⟩]
    (all_cons_true s546 rfl) (by decide +kernel)

theorem s551 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [23767,12241,8191,3301,73], 68, 23767⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [47533,12241,8191,3301,73], 69, 47533⟩]
    (all_cons_true s550 rfl) (by decide +kernel)

theorem s556 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [95071,26407,9343,8191,6121], 79, 95071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,95071,26407,9343,8191,6121], 96, 131071⟩]
    (all_cons_true s555 rfl) (by decide +kernel)

theorem s561 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [524287,131071,52813,23767,16381,6121,73], 108, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4194271,524287,52813,23767,16381,6121,73], 113, 4194271⟩]
    (all_cons_true s560 rfl) (by decide +kernel)

theorem s579 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [12241,9343,8191,7927,6091,13], 78, 12241⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,12241,9343,8191,7927,6091,13], 95, 131071⟩, ⟨0, [97927,9343,8191,7927,6091,13], 81, 97927⟩]
    (all_cons_true s577 (all_cons_true s578 rfl)) (by decide +kernel)

theorem s583 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [24481,16381,7927,6091,73,13], 73, 24481⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,24481,16381,7927,6091,73,13], 90, 131071⟩]
    (all_cons_true s582 rfl) (by decide +kernel)

theorem s590 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [12241,8191,7591,6091,991], 71, 12241⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16381,12241,7591,6091,991], 72, 16381⟩]
    (all_cons_true s589 rfl) (by decide +kernel)

theorem s598 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [131071,6121,1663,1523,991,73], 76, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,131071,6121,1663,1523,991,73], 95, 524287⟩]
    (all_cons_true s597 rfl) (by decide +kernel)

theorem s603 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [8191,7927,6091,1663,1531,73], 75, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16381,7927,6091,1663,1531,73], 76, 16381⟩]
    (all_cons_true s602 rfl) (by decide +kernel)

theorem s611 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [131071,97927,24571,9343,8191,7927,1663,127], 114, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [262111,131071,97927,24571,9343,7927,1663,127], 119, 262111⟩]
    (all_cons_true s610 rfl) (by decide +kernel)

theorem s616 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [391711,16381,9343,7927,6143,1663,127], 98, 391711⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,391711,16381,9343,7927,6143,1663,127], 117, 524287⟩]
    (all_cons_true s615 rfl) (by decide +kernel)

theorem s622 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [18541,16381,12241,7927,6143,1663], 87, 18541⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [24571,18541,16381,12241,7927,1663], 89, 24571⟩]
    (all_cons_true s621 rfl) (by decide +kernel)

theorem s637 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [524287,131071,126943,97927,1663,761,73], 105, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4194271,524287,126943,97927,1663,761,73], 110, 4194271⟩]
    (all_cons_true s636 rfl) (by decide +kernel)

theorem s643 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [524287,391711,149503,131071,126943,1663,761], 118, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [783421,524287,149503,131071,126943,1663,761], 119, 783421⟩]
    (all_cons_true s642 rfl) (by decide +kernel)

theorem s654 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [7933,3061,1663,761,73], 60, 7933⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,7933,3061,1663,761,73], 73, 8191⟩]
    (all_cons_true s653 rfl) (by decide +kernel)

theorem s658 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [12241,9343,8191,1663,761,31], 74, 12241⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [24481,9343,8191,1663,761,31], 75, 24481⟩]
    (all_cons_true s657 rfl) (by decide +kernel)

theorem s667 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [991,761,383,73,13], 47, 991⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1531,991,761,73,13], 49, 1531⟩]
    (all_cons_true s666 rfl) (by decide +kernel)

theorem s671 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [1523,383,73,31,13], 43, 1523⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1531,1523,73,31,13], 45, 1531⟩]
    (all_cons_true s670 rfl) (by decide +kernel)

end SevenSegments
