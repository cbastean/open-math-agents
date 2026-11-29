import HotMain0004
import HotMain0005
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s465 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [524287,131071,63487,8191,1523,191,73,13], 102, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,524287,131071,63487,1523,191,73,13], 109, 1048447⟩]
    (all_cons_true s464 rfl) (by decide +kernel)

theorem s474 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [783421,524287,190207,131071,9343,8191,1663,127], 126, 783421⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [3405823,783421,524287,190207,131071,9343,8191,127], 137, 3405823⟩]
    (all_cons_true s473 rfl) (by decide +kernel)

theorem s478 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [262111,190207,131071,12241,9343,1663,127], 106, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,262111,190207,131071,12241,9343,1663,127], 125, 524287⟩]
    (all_cons_true s477 rfl) (by decide +kernel)

theorem s481 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [524221,391711,131071,9343,1663,743,127], 104, 524221⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,524221,391711,131071,9343,1663,743,127], 123, 524287⟩]
    (all_cons_true s480 rfl) (by decide +kernel)

theorem s488 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [524287,380383,262111,131071,9343,6121,1663,127], 125, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1554733,524287,380383,262111,131071,9343,1663], 126, 1554733⟩]
    (all_cons_true s487 rfl) (by decide +kernel)

theorem s492 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [380383,131071,9343,8191,6121,1663,127], 101, 380383⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,380383,131071,9343,8191,6121,1663,127], 120, 524287⟩]
    (all_cons_true s491 rfl) (by decide +kernel)

theorem s497 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [74167,12241,11887,8191,1663], 76, 74167⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [97927,74167,11887,8191,1663], 79, 97927⟩]
    (all_cons_true s496 rfl) (by decide +kernel)

theorem s501 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [16381,11887,6121,1663,127,73], 73, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [18541,16381,11887,6121,1663], 74, 18541⟩]
    (all_cons_true s500 rfl) (by decide +kernel)

theorem s504 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [1048573,131071,18541,16381,12241,1663,743], 108, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1566847,1048573,131071,18541,16381,1663,743], 115, 1566847⟩]
    (all_cons_true s503 rfl) (by decide +kernel)

theorem s508 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [190207,18541,16381,12241,1663], 79, 190207⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [391711,190207,18541,16381,1663], 84, 391711⟩]
    (all_cons_true s507 rfl) (by decide +kernel)

theorem s514 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [12241,11887,9343,1663,127], 67, 12241⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [23773,12241,9343,1663,127], 68, 23773⟩]
    (all_cons_true s513 rfl) (by decide +kernel)

theorem s520 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [149503,131071,95071,8191,3061,1663,127], 102, 149503⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [262111,149503,131071,95071,3061,1663,127], 107, 262111⟩]
    (all_cons_true s519 rfl) (by decide +kernel)

theorem s524 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [524287,131071,95071,74167,8191,3061,1663], 113, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [760567,524287,131071,74167,8191,3061,1663], 116, 760567⟩]
    (all_cons_true s523 rfl) (by decide +kernel)

theorem s533 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [149503,131071,95071,52813,12241,8191], 102, 149503⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [391711,149503,131071,95071,52813,8191], 107, 391711⟩]
    (all_cons_true s532 rfl) (by decide +kernel)

theorem s535 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [262111,131071,95071,52813,12241,73], 96, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [391711,262111,131071,95071,52813,73], 101, 391711⟩]
    (all_cons_true s534 rfl) (by decide +kernel)

theorem s538 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [524287,131071,97927,95071,52813,8191,73], 113, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,131071,97927,95071,52813,8191,73], 114, 1048573⟩]
    (all_cons_true s537 rfl) (by decide +kernel)

theorem s546 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [131071,95071,16381,12241,3301,73], 88, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [149503,131071,95071,16381,12241,3301], 99, 149503⟩]
    (all_cons_true s545 rfl) (by decide +kernel)

theorem s550 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [47533,12241,8191,3301,73], 69, 47533⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,47533,12241,8191,3301,73], 86, 131071⟩]
    (all_cons_true s549 rfl) (by decide +kernel)

theorem s555 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [131071,95071,26407,9343,8191,6121], 96, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,131071,95071,26407,9343,8191,6121], 115, 524287⟩]
    (all_cons_true s554 rfl) (by decide +kernel)

theorem s560 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [4194271,524287,52813,23767,16381,6121,73], 113, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16777183,4194271,52813,23767,16381,6121,73], 118, 16777183⟩]
    (all_cons_true s559 rfl) (by decide +kernel)

theorem s573 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [3061,743,127,73,13], 47, 3061⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [3301,3061,743,73], 48, 3301⟩]
    (all_cons_true s572 rfl) (by decide +kernel)

theorem s577 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [131071,12241,9343,8191,7927,6091,13], 95, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,131071,12241,9343,8191,7927,6091,13], 114, 524287⟩]
    (all_cons_true s576 rfl) (by decide +kernel)

theorem s582 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [131071,24481,16381,7927,6091,73,13], 90, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [194911,131071,24481,16381,7927,73,13], 95, 194911⟩]
    (all_cons_true s581 rfl) (by decide +kernel)

theorem s589 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [16381,12241,7591,6091,991], 72, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [60727,16381,12241,6091,991], 75, 60727⟩]
    (all_cons_true s588 rfl) (by decide +kernel)

theorem s597 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [524287,131071,6121,1663,1523,991,73], 95, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [2029567,524287,131071,6121,1663,1523,73], 106, 2029567⟩]
    (all_cons_true s596 rfl) (by decide +kernel)

theorem s602 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [16381,7927,6091,1663,1531,73], 76, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,16381,7927,6091,1663,1531,73], 93, 131071⟩]
    (all_cons_true s601 rfl) (by decide +kernel)

theorem s610 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [262111,131071,97927,24571,9343,7927,1663,127], 119, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524221,131071,97927,24571,9343,7927,1663,127], 120, 524221⟩]
    (all_cons_true s609 rfl) (by decide +kernel)

theorem s615 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [524287,391711,16381,9343,7927,6143,1663,127], 117, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [783421,524287,16381,9343,7927,6143,1663,127], 118, 783421⟩]
    (all_cons_true s614 rfl) (by decide +kernel)

theorem s621 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [24571,18541,16381,12241,7927,1663], 89, 24571⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [97927,24571,18541,16381,7927,1663], 92, 97927⟩]
    (all_cons_true s620 rfl) (by decide +kernel)

theorem s632 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [3061,991,127,73,13], 49, 3061⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [3301,3061,991,73], 50, 3301⟩]
    (all_cons_true s631 rfl) (by decide +kernel)

theorem s636 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [4194271,524287,126943,97927,1663,761,73], 110, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [5062171,4194271,524287,126943,97927,73], 112, 5062171⟩]
    (all_cons_true s635 rfl) (by decide +kernel)

theorem s642 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [783421,524287,149503,131071,126943,1663,761], 119, 783421⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6267367,524287,149503,131071,126943,1663,761], 122, 6267367⟩]
    (all_cons_true s641 rfl) (by decide +kernel)

theorem s650 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [9343,6121,3967,1663,761], 67, 9343⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,9343,6121,3967,1663,761], 86, 524287⟩]
    (all_cons_true s649 rfl) (by decide +kernel)

theorem s653 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [8191,7933,3061,1663,761,73], 73, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [63463,8191,3061,1663,761,73], 76, 63463⟩]
    (all_cons_true s652 rfl) (by decide +kernel)

theorem s657 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [24481,9343,8191,1663,761,31], 75, 24481⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [253951,24481,9343,8191,1663,761], 88, 253951⟩]
    (all_cons_true s656 rfl) (by decide +kernel)

theorem s666 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [1531,991,761,73,13], 49, 1531⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [7927,1531,761,73,13], 52, 7927⟩]
    (all_cons_true s665 rfl) (by decide +kernel)

theorem s670 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [1531,1523,73,31,13], 45, 1531⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1663,1531,1523,73,31], 52, 1663⟩]
    (all_cons_true s669 rfl) (by decide +kernel)

theorem s674 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [4194271,524287,63487,16381,383,311,127,73], 110, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16777183,4194271,63487,16381,383,311,127,73], 115, 16777183⟩]
    (all_cons_true s673 rfl) (by decide +kernel)

theorem s679 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [74167,16381,383,311,31], 61, 74167⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,74167,16381,383,311,31], 78, 131071⟩]
    (all_cons_true s678 rfl) (by decide +kernel)

theorem s683 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [47491,18541,8191,311], 60, 47491⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,47491,18541,8191,311], 77, 131071⟩]
    (all_cons_true s682 rfl) (by decide +kernel)

end SevenSegments
