import HotMain0012
import HotMain0013
import HotMain0014
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s1452 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [18793,1663,383,61], 50, 18793⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,18793,1663,383,61], 69, 524287⟩]
    (all_cons_true s1451 rfl) (by decide +kernel)

theorem s1455 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [7103,1663,383,127,61], 54, 7103⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [98047,7103,1663,127,61], 62, 98047⟩]
    (all_cons_true s1454 rfl) (by decide +kernel)

theorem s1457 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [6143,1663,383,127,61,37], 59, 6143⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [3405823,6143,383,127,61,37], 70, 3405823⟩]
    (all_cons_true s1456 rfl) (by decide +kernel)

theorem s1460 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [67108351,3135487,524287,246247,127,61], 108, 67108351⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [100335583,67108351,524287,246247,127,61], 113, 100335583⟩]
    (all_cons_true s1459 rfl) (by decide +kernel)

theorem s1465 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [4194271,524287,246247,1531,127,61], 93, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [16777183,4194271,246247,1531,127,61], 98, 16777183⟩]
    (all_cons_true s1464 rfl) (by decide +kernel)

theorem s1469 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [499711,246247,131071,1531,127], 82, 499711⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [4194271,499711,246247,1531,127], 87, 4194271⟩]
    (all_cons_true s1468 rfl) (by decide +kernel)

theorem s1475 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [31231,15391,1531,127], 57, 31231⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [131071,31231,15391,1531,127], 74, 131071⟩]
    (all_cons_true s1474 rfl) (by decide +kernel)

theorem s1477 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [48991,15391,127,61], 53, 48991⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [123127,48991,127,61], 56, 123127⟩]
    (all_cons_true s1476 rfl) (by decide +kernel)

theorem s1480 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [131071,31231,14207,1531,127,13], 76, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [909247,131071,31231,1531,127,13], 82, 909247⟩]
    (all_cons_true s1479 rfl) (by decide +kernel)

theorem s1485 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [18371,127,61,37,13], 45, 18371⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [31231,18371,127,37,13], 54, 31231⟩]
    (all_cons_true s1484 rfl) (by decide +kernel)

theorem s1487 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨1, [9397,1531,61,13], 44, 9397⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [499711,9397,1531,13], 57, 499711⟩]
    (all_cons_true s1486 rfl) (by decide +kernel)

theorem s1493 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [1048573,131071,37591,16381,9187,61,13], 98, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [33548287,1048573,131071,37591,9187,61,13], 109, 33548287⟩, ⟨0, [67108351,1048573,37591,16381,9187,61,13], 107, 67108351⟩]
    (all_cons_true s1491 (all_cons_true s1492 rfl)) (by decide +kernel)

theorem s1502 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [31231,18793,8191,2297,13], 66, 31231⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,31231,18793,8191,2297,13], 83, 131071⟩]
    (all_cons_true s1501 rfl) (by decide +kernel)

theorem s1509 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [52813,24571,16381,383,61,37], 73, 52813⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [98047,52813,24571,16381,61,37], 81, 98047⟩]
    (all_cons_true s1508 rfl) (by decide +kernel)

theorem s1516 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨1, [4513,3301,383], 43, 4513⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [8191,4513,3301,383], 56, 8191⟩]
    (all_cons_true s1515 rfl) (by decide +kernel)

theorem s1521 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [524287,131071,30781,1523,383,61], 85, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1568767,524287,131071,30781,1523,61], 97, 1568767⟩, ⟨0, [1048573,131071,30781,1523,383,61], 86, 1048573⟩]
    (all_cons_true s1519 (all_cons_true s1520 rfl)) (by decide +kernel)

theorem s1530 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [33554167,1048573,16381,887,487,127,13], 99, 33554167⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [14881390591,33554167,1048573,16381,487,127,13], 123, 14881390591⟩]
    (all_cons_true s1529 rfl) (by decide +kernel)

theorem s1539 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [16777183,908287,131071,16381,487,127,13], 105, 16777183⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [33548287,16777183,908287,131071,487,127,13], 116, 33548287⟩, ⟨1, [33292033,16777183,908287,16381,487,13], 106, 33292033⟩]
    (all_cons_true s1537 (all_cons_true s1538 rfl)) (by decide +kernel)

theorem s1547 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [524287,524221,15583,887,127,13], 83, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [414881791,524287,524221,887,127], 94, 414881791⟩, ⟨0, [805304831,524221,15583,887,127,13], 92, 805304831⟩]
    (all_cons_true s1545 (all_cons_true s1546 rfl)) (by decide +kernel)

theorem s1554 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [131071,15583,8191,887,127,13], 75, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [414881791,131071,8191,887,127], 86, 414881791⟩, ⟨0, [382967807,131071,8191,887,127,13], 88, 382967807⟩, ⟨0, [402650111,15583,8191,887,127,13], 85, 402650111⟩]
    (all_cons_true s1551 (all_cons_true s1552 (all_cons_true s1553 rfl))) (by decide +kernel)

theorem s1556 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [524287,15583,8191,887,127,13], 77, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [786431,524287,15583,8191,887,127,13], 95, 786431⟩]
    (all_cons_true s1555 rfl) (by decide +kernel)

theorem s1561 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [50647,48767,8191,887], 63, 50647⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [56767,50647,48767,8191], 69, 56767⟩]
    (all_cons_true s1560 rfl) (by decide +kernel)

theorem s1564 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [56767,50647,8191,127], 62, 56767⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [101293,56767,8191,127], 63, 101293⟩]
    (all_cons_true s1563 rfl) (by decide +kernel)

theorem s1568 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [6143,887,487,127,13], 51, 6143⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [56767,6143,487,127,13], 57, 56767⟩]
    (all_cons_true s1567 rfl) (by decide +kernel)

theorem s1571 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [30781,24571,15583,8191,6091], 78, 30781⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,30781,24571,15583,8191,6091], 95, 131071⟩]
    (all_cons_true s1570 rfl) (by decide +kernel)

theorem s1581 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨1, [3847,1523,487], 42, 3847⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [6091,3847,487], 44, 6091⟩]
    (all_cons_true s1580 rfl) (by decide +kernel)

theorem s1583 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [8191,6091,5843,37,13], 56, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [15391,8191,6091,5843], 61, 15391⟩]
    (all_cons_true s1582 rfl) (by decide +kernel)

theorem s1589 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [75181,15583,8191,4603,13], 68, 75181⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [262111,75181,15583,4603,13], 73, 262111⟩, ⟨0, [131071,75181,15583,8191,4603,13], 85, 131071⟩]
    (all_cons_true s1587 (all_cons_true s1588 rfl)) (by decide +kernel)

theorem s1593 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [131071,75181,16381,4603,487,13], 81, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,131071,75181,16381,4603,487,13], 100, 524287⟩]
    (all_cons_true s1592 rfl) (by decide +kernel)

theorem s1603 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [524287,150343,131071,24571,23371,8191,1663], 115, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [747871,524287,150343,131071,24571,8191,1663], 120, 747871⟩]
    (all_cons_true s1602 rfl) (by decide +kernel)

theorem s1619 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [56701,52813,15607,8191], 69, 56701⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [499423,56701,52813,8191], 74, 499423⟩]
    (all_cons_true s1618 rfl) (by decide +kernel)

theorem s1624 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [26407,16381,15607,443], 62, 26407⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [131071,26407,16381,15607,443], 79, 131071⟩]
    (all_cons_true s1623 rfl) (by decide +kernel)

theorem s1630 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [131071,8191,6143,3301,1951,443], 83, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [262111,131071,6143,3301,1951,443], 88, 262111⟩]
    (all_cons_true s1629 rfl) (by decide +kernel)

theorem s1635 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [1048447,524287,131071,10627,1951,127,13], 100, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,1048447,131071,10627,1951,127,13], 101, 1048573⟩]
    (all_cons_true s1634 rfl) (by decide +kernel)

theorem s1643 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [1048447,524287,170047,131071,1663,127,61], 106, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,1048447,170047,131071,1663,127,61], 107, 1048573⟩]
    (all_cons_true s1642 rfl) (by decide +kernel)

theorem s1650 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [131071,28351,8191,2927,1663,127], 83, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [262111,131071,28351,2927,1663,127], 88, 262111⟩]
    (all_cons_true s1649 rfl) (by decide +kernel)

theorem s1655 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [8191,6143,1663,443,127,61], 67, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [15493,8191,6143,1663,443], 68, 15493⟩]
    (all_cons_true s1654 rfl) (by decide +kernel)

theorem s1662 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [2096893,524287,499711,131071,37591,311], 110, 2096893⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [2147483647,2096893,524287,499711,131071,37591,311], 141, 2147483647⟩]
    (all_cons_true s1661 rfl) (by decide +kernel)

theorem s1664 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [4194271,1048447,524287,499711,37591,311], 114, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [4811647,4194271,1048447,524287,499711,311], 121, 4811647⟩]
    (all_cons_true s1663 rfl) (by decide +kernel)

theorem s1670 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [1048447,955391,524287,131071,37591,61], 106, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,1048447,955391,131071,37591,61], 107, 1048573⟩]
    (all_cons_true s1669 rfl) (by decide +kernel)

end SevenSegments
