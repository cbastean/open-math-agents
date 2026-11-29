import HotMain0011
import HotMain0012
import HotMain0013
import HotMain0015
import HotMain0016
import HotMain0034
import HotMain0035
import HotMain0036
import HotMain0048
import HotMain0057
import HotMain0058
import HotMain0059
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s1297 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [50200573,7995391,1048573,262111,131071,37591,1663], 140, 50200573⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [54493183,50200573,7995391,1048573,262111,131071,37591], 155, 54493183⟩]
    (all_cons_true s1296 rfl) (by decide +kernel)

theorem s1328 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [1568767,524287,262111,131071,37591,1663,61], 117, 1568767⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [4194271,1568767,524287,262111,37591,1663,61], 122, 4194271⟩, ⟨1, [3405823,1568767,524287,262111,131071,37591,61], 128, 3405823⟩, ⟨1, [4811647,1568767,524287,262111,131071,1663,61], 124, 4811647⟩, ⟨0, [3145721,1568767,262111,131071,37591,1663,61], 118, 3145721⟩]
    (all_cons_true s1322 (all_cons_true s1325 (all_cons_true s1326 (all_cons_true s1327 rfl)))) (by decide +kernel)

theorem s1354 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [1048573,1048447,499711,131071,37591,1663,383], 121, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [2096893,1048573,499711,131071,37591,1663,383], 122, 2096893⟩, ⟨1, [1568767,1048573,1048447,499711,131071,37591,1663], 133, 1568767⟩]
    (all_cons_true s1349 (all_cons_true s1353 rfl)) (by decide +kernel)

theorem s1370 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [374783,131071,37591,8191,1663,383], 92, 374783⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,374783,131071,37591,8191,1663,383], 111, 524287⟩]
    (all_cons_true s1369 rfl) (by decide +kernel)

theorem s1377 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [524287,131071,37591,8191,1663,383,61], 100, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [786431,524287,131071,37591,8191,1663,383,61], 118, 786431⟩, ⟨1, [1048447,524287,131071,37591,1663,383,61], 107, 1048447⟩]
    (all_cons_true s1374 (all_cons_true s1376 rfl)) (by decide +kernel)

theorem s1385 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [98047,37591,8191,1663,61], 72, 98047⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,98047,37591,8191,1663,61], 91, 524287⟩, ⟨1, [499711,98047,37591,8191,1663], 85, 499711⟩]
    (all_cons_true s1383 (all_cons_true s1384 rfl)) (by decide +kernel)

theorem s1407 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [1048447,131071,31231,1663,383,127,37], 94, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [2096893,131071,31231,1663,383,127,37], 95, 2096893⟩, ⟨1, [3405823,1048447,131071,31231,383,127,37], 105, 3405823⟩, ⟨1, [4194271,1048447,31231,1663,383,127,37], 99, 4194271⟩]
    (all_cons_true s1403 (all_cons_true s1405 (all_cons_true s1406 rfl))) (by decide +kernel)

theorem s1430 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [524287,499711,131071,36767,8191,1663,127,37], 115, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,524287,499711,131071,36767,1663,127,37], 122, 1048447⟩]
    (all_cons_true s1429 rfl) (by decide +kernel)

theorem s1438 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [98047,48767,8191,1663,61,37], 76, 98047⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,98047,48767,8191,1663,61,37], 93, 131071⟩]
    (all_cons_true s1437 rfl) (by decide +kernel)

theorem s1446 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [72223,8191,1663,383,127], 66, 72223⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [98047,72223,8191,1663,127], 74, 98047⟩]
    (all_cons_true s1445 rfl) (by decide +kernel)

theorem s1470 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [246247,131071,1531,127,61], 69, 246247⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,246247,131071,1531,127,61], 88, 524287⟩, ⟨1, [499711,246247,131071,1531,127], 82, 499711⟩]
    (all_cons_true s1467 (all_cons_true s1469 rfl)) (by decide +kernel)

theorem s1497 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [37591,16381,9187,61,13], 61, 37591⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,37591,16381,9187,61,13], 78, 131071⟩]
    (all_cons_true s1496 rfl) (by decide +kernel)

theorem s1512 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [16381,6143,3301,383,61,37], 67, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [24571,16381,3301,383,61,37], 69, 24571⟩]
    (all_cons_true s1511 rfl) (by decide +kernel)

theorem s1524 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [15391,1523,383,61], 48, 15391⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [30781,1523,383,61], 49, 30781⟩]
    (all_cons_true s1523 rfl) (by decide +kernel)

theorem s1541 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [524287,131071,16381,887,487,127,13], 90, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1048573,131071,16381,887,487,127,13], 91, 1048573⟩, ⟨1, [908287,524287,131071,16381,487,127,13], 100, 908287⟩]
    (all_cons_true s1536 (all_cons_true s1540 rfl)) (by decide +kernel)

theorem s1559 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [15583,8191,887,127,13], 58, 15583⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [262111,15583,887,127,13], 63, 262111⟩, ⟨1, [131071,15583,8191,887,127,13], 75, 131071⟩, ⟨1, [524287,15583,8191,887,127,13], 77, 524287⟩, ⟨0, [195071,15583,8191,887,13], 67, 195071⟩, ⟨1, [405157,8191,887,127], 59, 405157⟩]
    (all_cons_true s1550 (all_cons_true s1554 (all_cons_true s1556 (all_cons_true s1557 (all_cons_true s1558 rfl))))) (by decide +kernel)

theorem s1576 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [15391,8191,6143,6091,487], 70, 15391⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [15583,15391,8191,6143,6091], 75, 15583⟩, ⟨0, [16381,15391,6143,6091,487], 71, 16381⟩]
    (all_cons_true s1574 (all_cons_true s1575 rfl)) (by decide +kernel)

theorem s1596 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [16381,4603,487,127,37,13], 60, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [37591,16381,4603,487,13], 63, 37591⟩]
    (all_cons_true s1595 rfl) (by decide +kernel)

theorem s1606 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [24571,23371,18793,8191,1663], 76, 24571⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,24571,23371,18793,8191,1663], 93, 131071⟩]
    (all_cons_true s1605 rfl) (by decide +kernel)

theorem s1622 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [26407,15607,8191,443], 61, 26407⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [28351,26407,15607,8191], 67, 28351⟩]
    (all_cons_true s1621 rfl) (by decide +kernel)

theorem s1638 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [10627,8191,1951,127,13], 57, 10627⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,10627,8191,1951,127,13], 74, 131071⟩]
    (all_cons_true s1637 rfl) (by decide +kernel)

theorem s1646 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [131071,8191,2657,1663,127,61], 74, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [170047,131071,8191,1663,127,61], 80, 170047⟩]
    (all_cons_true s1645 rfl) (by decide +kernel)

theorem s1653 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [2927,1663,443,127], 47, 2927⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,2927,1663,443,127], 60, 8191⟩]
    (all_cons_true s1652 rfl) (by decide +kernel)

theorem s1668 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [499711,131071,37591,8191,311], 83, 499711⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,499711,131071,37591,8191,311], 102, 524287⟩]
    (all_cons_true s1667 rfl) (by decide +kernel)

theorem s1695 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [3547,1951,761,13], 45, 3547⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,3547,1951,761,13], 58, 8191⟩]
    (all_cons_true s1694 rfl) (by decide +kernel)

theorem s1703 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [8191,3547,1951,1663,1523], 66, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16381,3547,1951,1663,1523], 67, 16381⟩]
    (all_cons_true s1702 rfl) (by decide +kernel)

theorem s1713 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [1951,1867,127,37], 43, 1951⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,1951,1867,127,37], 56, 8191⟩]
    (all_cons_true s1712 rfl) (by decide +kernel)

theorem s1732 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [4194271,2096893,1685503,786271,524287,61,37], 124, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [7995391,4194271,2096893,1685503,786271,524287,37], 141, 7995391⟩]
    (all_cons_true s1731 rfl) (by decide +kernel)

theorem s1752 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [2096893,1948861,524287,131071,24571,61], 109, 2096893⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [3897721,2096893,524287,131071,24571,61], 110, 3897721⟩]
    (all_cons_true s1751 rfl) (by decide +kernel)

theorem s1778 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [524287,499711,131071,24571,8191,823,37], 108, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1048447,524287,499711,131071,24571,823,37], 115, 1048447⟩, ⟨1, [786271,524287,499711,131071,8191,823,37], 113, 786271⟩, ⟨1, [1048573,499711,131071,24571,8191,823,37], 109, 1048573⟩]
    (all_cons_true s1775 (all_cons_true s1776 (all_cons_true s1777 rfl))) (by decide +kernel)

theorem s1823 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [1048447,524287,315967,131071,61,37], 96, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [2096893,524287,315967,131071,61,37], 97, 2096893⟩, ⟨1, [4194271,1048447,524287,315967,61,37], 101, 4194271⟩]
    (all_cons_true s1821 (all_cons_true s1822 rfl)) (by decide +kernel)

theorem s1845 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨1, [7103,823,61], 39, 7103⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [8191,7103,823,61], 52, 8191⟩]
    (all_cons_true s1844 rfl) (by decide +kernel)

theorem s1854 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨1, [8191,3547,103,61], 48, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [131071,8191,3547,103,61], 65, 131071⟩, ⟨0, [79103,8191,3547,61], 56, 79103⟩]
    (all_cons_true s1851 (all_cons_true s1853 rfl)) (by decide +kernel)

theorem s1860 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [6143,887,103,61], 44, 6143⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,6143,887,103,61], 57, 8191⟩]
    (all_cons_true s1859 rfl) (by decide +kernel)

theorem s1865 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [56767,16381,4943,61], 57, 56767⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [79087,56767,16381,61], 61, 79087⟩]
    (all_cons_true s1864 rfl) (by decide +kernel)

theorem s1882 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [3061,487,191,37,13], 46, 3061⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6121,487,191,37,13], 47, 6121⟩, ⟨0, [8191,3061,487,191,37,13], 59, 8191⟩]
    (all_cons_true s1880 (all_cons_true s1881 rfl)) (by decide +kernel)

theorem s1894 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [1048447,524287,391711,131071,61561,991,751], 119, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,1048447,391711,131071,61561,991,751], 120, 1048573⟩]
    (all_cons_true s1893 rfl) (by decide +kernel)

theorem s1901 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [524287,262111,131071,61561,12241,991,751], 112, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,262111,131071,61561,12241,991,751], 113, 1048573⟩]
    (all_cons_true s1900 rfl) (by decide +kernel)

theorem s1917 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [123127,24481,8191,991,751], 73, 123127⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,123127,24481,8191,991,751], 90, 131071⟩]
    (all_cons_true s1916 rfl) (by decide +kernel)

theorem s1927 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [15391,8191,7927,6121,751], 71, 15391⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [123127,8191,7927,6121,751], 74, 123127⟩]
    (all_cons_true s1926 rfl) (by decide +kernel)

end SevenSegments
