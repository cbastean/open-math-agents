import HotMain0011
import HotMain0012
import HotMain0013
import HotMain0014
import HotMain0015
import HotMain0034
import HotMain0035
import HotMain0036
import HotMain0048
import HotMain0049
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s1322 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [4194271,1568767,524287,262111,37591,1663,61], 122, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [7995391,4194271,1568767,524287,262111,37591,1663], 139, 7995391⟩, ⟨1, [4811647,4194271,1568767,524287,262111,1663,61], 129, 4811647⟩]
    (all_cons_true s1319 (all_cons_true s1321 rfl)) (by decide +kernel)

theorem s1340 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [524221,131071,37591,1663,383,61], 87, 524221⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1568767,524221,131071,37591,1663,61], 99, 1568767⟩, ⟨1, [1495231,524221,131071,37591,1663], 93, 1495231⟩]
    (all_cons_true s1338 (all_cons_true s1339 rfl)) (by decide +kernel)

theorem s1349 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [2096893,1048573,499711,131071,37591,1663,383], 122, 2096893⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [3405823,2096893,1048573,499711,131071,37591,383], 133, 3405823⟩, ⟨1, [4194271,2096893,1048573,499711,37591,1663,383], 127, 4194271⟩]
    (all_cons_true s1346 (all_cons_true s1348 rfl)) (by decide +kernel)

theorem s1362 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [786431,524287,499711,131071,37591,8191,1663,383], 131, 786431⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,786431,524287,499711,131071,37591,1663,383], 138, 1048447⟩]
    (all_cons_true s1361 rfl) (by decide +kernel)

theorem s1369 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [524287,374783,131071,37591,8191,1663,383], 111, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,524287,374783,131071,37591,1663,383], 118, 1048447⟩]
    (all_cons_true s1368 rfl) (by decide +kernel)

theorem s1374 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [786431,524287,131071,37591,8191,1663,383,61], 118, 786431⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,786431,524287,131071,37591,1663,383,61], 125, 1048447⟩]
    (all_cons_true s1373 rfl) (by decide +kernel)

theorem s1383 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [524287,98047,37591,8191,1663,61], 91, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1048447,524287,98047,37591,1663,61], 98, 1048447⟩]
    (all_cons_true s1382 rfl) (by decide +kernel)

theorem s1403 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [2096893,131071,31231,1663,383,127,37], 95, 2096893⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [25100287,2096893,131071,31231,1663,127,37], 111, 25100287⟩, ⟨1, [36977503,2096893,131071,1663,383,127], 100, 36977503⟩]
    (all_cons_true s1401 (all_cons_true s1402 rfl)) (by decide +kernel)

theorem s1417 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [262111,31231,1663,383,127,37], 75, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524221,31231,1663,383,127,37], 76, 524221⟩, ⟨1, [524287,262111,31231,1663,383,127,37], 94, 524287⟩]
    (all_cons_true s1415 (all_cons_true s1416 rfl)) (by decide +kernel)

theorem s1429 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [1048447,524287,499711,131071,36767,1663,127,37], 122, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,1048447,499711,131071,36767,1663,127,37], 123, 1048573⟩]
    (all_cons_true s1428 rfl) (by decide +kernel)

theorem s1437 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [131071,98047,48767,8191,1663,61,37], 93, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,131071,98047,48767,8191,1663,61,37], 112, 524287⟩]
    (all_cons_true s1436 rfl) (by decide +kernel)

theorem s1445 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [98047,72223,8191,1663,127], 74, 98047⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [131071,98047,72223,8191,1663,127], 91, 131071⟩]
    (all_cons_true s1444 rfl) (by decide +kernel)

theorem s1467 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [524287,246247,131071,1531,127,61], 88, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [3135487,524287,246247,131071,127,61], 99, 3135487⟩, ⟨1, [4194271,524287,246247,1531,127,61], 93, 4194271⟩, ⟨0, [3145721,246247,131071,1531,127,61], 89, 3145721⟩]
    (all_cons_true s1463 (all_cons_true s1465 (all_cons_true s1466 rfl))) (by decide +kernel)

theorem s1483 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [14207,1531,127,61,13], 50, 14207⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [31231,14207,1531,127,13], 59, 31231⟩, ⟨0, [48991,14207,127,61,13], 55, 48991⟩]
    (all_cons_true s1481 (all_cons_true s1482 rfl)) (by decide +kernel)

theorem s1496 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [131071,37591,16381,9187,61,13], 78, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,131071,37591,16381,9187,61,13], 97, 524287⟩]
    (all_cons_true s1495 rfl) (by decide +kernel)

theorem s1504 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [9397,8191,2297,61,13], 56, 9397⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [18793,8191,2297,61,13], 57, 18793⟩]
    (all_cons_true s1503 rfl) (by decide +kernel)

theorem s1511 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [24571,16381,3301,383,61,37], 69, 24571⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [26407,24571,16381,383,61,37], 72, 26407⟩]
    (all_cons_true s1510 rfl) (by decide +kernel)

theorem s1523 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [30781,1523,383,61], 49, 30781⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,30781,1523,383,61], 66, 131071⟩]
    (all_cons_true s1522 rfl) (by decide +kernel)

theorem s1536 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [1048573,131071,16381,887,487,127,13], 91, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [4194271,1048573,16381,887,487,127,13], 96, 4194271⟩, ⟨0, [6291437,131071,16381,887,487,127,13], 92, 6291437⟩]
    (all_cons_true s1534 (all_cons_true s1535 rfl)) (by decide +kernel)

theorem s1550 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [262111,15583,887,127,13], 63, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524221,15583,887,127,13], 64, 524221⟩, ⟨1, [524287,262111,15583,887,127,13], 82, 524287⟩]
    (all_cons_true s1548 (all_cons_true s1549 rfl)) (by decide +kernel)

theorem s1574 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [15583,15391,8191,6143,6091], 75, 15583⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [24571,15583,15391,8191,6091], 77, 24571⟩, ⟨0, [30781,15583,8191,6143,6091], 76, 30781⟩]
    (all_cons_true s1572 (all_cons_true s1573 rfl)) (by decide +kernel)

theorem s1585 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [5843,1523,37,13], 41, 5843⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6091,5843,37,13], 43, 6091⟩]
    (all_cons_true s1584 rfl) (by decide +kernel)

theorem s1591 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [15583,8191,4603,127,37,13], 64, 15583⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [37591,15583,8191,4603,13], 67, 37591⟩]
    (all_cons_true s1590 rfl) (by decide +kernel)

theorem s1595 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [37591,16381,4603,487,13], 63, 37591⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [75181,16381,4603,487,13], 64, 75181⟩]
    (all_cons_true s1594 rfl) (by decide +kernel)

theorem s1605 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [131071,24571,23371,18793,8191,1663], 93, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [150343,131071,24571,23371,8191,1663], 96, 150343⟩]
    (all_cons_true s1604 rfl) (by decide +kernel)

theorem s1621 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [28351,26407,15607,8191], 67, 28351⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [52813,28351,15607,8191], 68, 52813⟩]
    (all_cons_true s1620 rfl) (by decide +kernel)

theorem s1632 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [6143,3301,1951,443], 53, 6143⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,6143,3301,1951,443], 66, 8191⟩]
    (all_cons_true s1631 rfl) (by decide +kernel)

theorem s1637 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [131071,10627,8191,1951,127,13], 74, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,131071,10627,8191,1951,127,13], 93, 524287⟩]
    (all_cons_true s1636 rfl) (by decide +kernel)

theorem s1645 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [170047,131071,8191,1663,127,61], 80, 170047⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,170047,131071,8191,1663,127,61], 99, 524287⟩]
    (all_cons_true s1644 rfl) (by decide +kernel)

theorem s1652 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [8191,2927,1663,443,127], 60, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [28351,8191,2927,1663,127], 66, 28351⟩]
    (all_cons_true s1651 rfl) (by decide +kernel)

theorem s1667 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [524287,499711,131071,37591,8191,311], 102, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1048447,524287,499711,131071,37591,311], 109, 1048447⟩, ⟨1, [1048573,499711,131071,37591,8191,311], 103, 1048573⟩]
    (all_cons_true s1665 (all_cons_true s1666 rfl)) (by decide +kernel)

theorem s1673 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [524287,131071,37591,8191,311,61], 89, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [955391,524287,131071,37591,8191,61], 99, 955391⟩, ⟨0, [786431,524287,131071,37591,8191,311,61], 107, 786431⟩]
    (all_cons_true s1671 (all_cons_true s1672 rfl)) (by decide +kernel)

theorem s1694 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [8191,3547,1951,761,13], 58, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,8191,3547,1951,761,13], 75, 131071⟩]
    (all_cons_true s1693 rfl) (by decide +kernel)

theorem s1702 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [16381,3547,1951,1663,1523], 67, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,16381,3547,1951,1663,1523], 84, 131071⟩]
    (all_cons_true s1701 rfl) (by decide +kernel)

theorem s1712 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [8191,1951,1867,127,37], 56, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [37591,8191,1951,1867], 59, 37591⟩]
    (all_cons_true s1711 rfl) (by decide +kernel)

theorem s1731 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨1, [7995391,4194271,2096893,1685503,786271,524287,37], 141, 7995391⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [16777183,7995391,4194271,2096893,1685503,786271,37], 146, 16777183⟩]
    (all_cons_true s1730 rfl) (by decide +kernel)

theorem s1743 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [974431,786271,524287,131071,8191,61], 105, 974431⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1048447,974431,786271,524287,131071,61], 112, 1048447⟩, ⟨1, [1948861,786271,524287,131071,8191,61], 106, 1948861⟩, ⟨1, [1048573,974431,786271,131071,8191,61], 106, 1048573⟩]
    (all_cons_true s1738 (all_cons_true s1741 (all_cons_true s1742 rfl))) (by decide +kernel)

theorem s1751 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [3897721,2096893,524287,131071,24571,61], 110, 3897721⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [4194271,3897721,2096893,524287,24571,61], 115, 4194271⟩]
    (all_cons_true s1750 rfl) (by decide +kernel)

theorem s1775 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [1048447,524287,499711,131071,24571,823,37], 115, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [2096893,524287,499711,131071,24571,823,37], 116, 2096893⟩, ⟨1, [1685503,1048447,524287,499711,131071,24571,37], 126, 1685503⟩]
    (all_cons_true s1772 (all_cons_true s1774 rfl)) (by decide +kernel)

theorem s1788 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [262111,131071,24571,823,61,37], 81, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [786271,262111,131071,823,61,37], 86, 786271⟩, ⟨1, [974431,262111,131071,24571,61], 86, 974431⟩]
    (all_cons_true s1784 (all_cons_true s1787 rfl)) (by decide +kernel)

end SevenSegments
