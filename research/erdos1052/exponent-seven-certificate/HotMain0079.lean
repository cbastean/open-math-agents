import HotMain0013
import HotMain0014
import HotMain0016
import HotMain0018
import HotMain0020
import HotMain0021
import HotMain0035
import HotMain0036
import HotMain0038
import HotMain0040
import HotMain0048
import HotMain0049
import HotMain0050
import HotMain0051
import HotMain0058
import HotMain0060
import HotMain0065
import HotMain0066
import HotMain0071
import HotMain0072
import HotMain0075
import HotMain0076
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s1433 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [36767,8191,1663,127,61,37], 66, 36767⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,36767,8191,1663,127,61,37], 83, 131071⟩]
    (all_cons_true s1432 rfl) (by decide +kernel)

theorem s1478 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨1, [15391,1531,127,61], 48, 15391⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [30781,1531,127,61], 49, 30781⟩, ⟨1, [31231,15391,1531,127], 57, 31231⟩, ⟨1, [48991,15391,127,61], 53, 48991⟩]
    (all_cons_true s1473 (all_cons_true s1475 (all_cons_true s1477 rfl))) (by decide +kernel)

theorem s1505 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [8191,2297,127,61,37,13], 55, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [9187,8191,127,61,37,13], 57, 9187⟩, ⟨0, [9397,8191,2297,61,13], 56, 9397⟩]
    (all_cons_true s1500 (all_cons_true s1504 rfl)) (by decide +kernel)

theorem s1518 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨1, [3301,383,61,37], 42, 3301⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6143,3301,383,61,37], 53, 6143⟩, ⟨1, [4513,3301,383], 43, 4513⟩, ⟨0, [7103,3301,383,61], 48, 7103⟩]
    (all_cons_true s1514 (all_cons_true s1516 (all_cons_true s1517 rfl))) (by decide +kernel)

theorem s1566 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨1, [8191,887,487,127,13], 53, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [16381,887,487,127,13], 54, 16381⟩, ⟨1, [15583,8191,887,127,13], 58, 15583⟩, ⟨0, [48767,8191,887,487,13], 60, 48767⟩, ⟨1, [50647,8191,887,127], 56, 50647⟩]
    (all_cons_true s1544 (all_cons_true s1559 (all_cons_true s1562 (all_cons_true s1565 rfl)))) (by decide +kernel)

theorem s1579 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨1, [6091,487,37,13], 41, 6091⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6143,6091,487,37,13], 52, 6143⟩]
    (all_cons_true s1578 rfl) (by decide +kernel)

theorem s1601 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [1151,487,127,37,13], 44, 1151⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4603,487,127,37,13], 46, 4603⟩, ⟨0, [3847,1151,487,127], 47, 3847⟩]
    (all_cons_true s1599 (all_cons_true s1600 rfl)) (by decide +kernel)

theorem s1610 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [9397,8191,6143,5843,1663], 71, 9397⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [18793,8191,6143,5843,1663], 72, 18793⟩, ⟨0, [16381,9397,6143,5843,1663], 72, 16381⟩]
    (all_cons_true s1608 (all_cons_true s1609 rfl)) (by decide +kernel)

theorem s1633 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨1, [3301,1951,443], 42, 3301⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [8191,3301,1951,443], 55, 8191⟩, ⟨0, [6143,3301,1951,443], 53, 6143⟩]
    (all_cons_true s1628 (all_cons_true s1632 rfl)) (by decide +kernel)

theorem s1658 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨1, [1663,443,127,61], 43, 1663⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [2657,1663,127,61], 44, 2657⟩, ⟨0, [2927,1663,443,127], 47, 2927⟩, ⟨0, [6143,1663,443,127,61], 54, 6143⟩, ⟨1, [1951,1663,443,127], 48, 1951⟩]
    (all_cons_true s1648 (all_cons_true s1653 (all_cons_true s1656 (all_cons_true s1657 rfl)))) (by decide +kernel)

theorem s1687 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨1, [8191,311,127,61,37], 50, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [37591,8191,311,61], 53, 37591⟩, ⟨0, [48767,8191,311,61,37], 57, 48767⟩, ⟨1, [46027,8191,127,61], 52, 46027⟩, ⟨1, [31231,8191,311,127,37], 59, 31231⟩, ⟨1, [131071,8191,311,127,61,37], 67, 131071⟩, ⟨1, [75883,8191,127,37], 52, 75883⟩]
    (all_cons_true s1675 (all_cons_true s1678 (all_cons_true s1681 (all_cons_true s1684 (all_cons_true s1685 (all_cons_true s1686 rfl)))))) (by decide +kernel)

theorem s1698 : ShapeChecker.valid (HotList128.window) (fun _ => true) 32 ⟨1, [761,61,37,13], 35, 761⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [887,761,61,13], 38, 887⟩]
    (all_cons_true s1697 rfl) (by decide +kernel)

theorem s1706 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [1663,1523,887,61], 46, 1663⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1951,1663,1523,887], 51, 1951⟩]
    (all_cons_true s1705 rfl) (by decide +kernel)

theorem s1736 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [1048447,786271,524287,131071,823,61,37], 107, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1048573,1048447,786271,131071,823,61,37], 108, 1048573⟩, ⟨1, [1685503,1048447,786271,524287,131071,61,37], 118, 1685503⟩]
    (all_cons_true s1727 (all_cons_true s1735 rfl)) (by decide +kernel)

theorem s1760 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [974431,524287,131071,24571,8191,61], 100, 974431⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1048447,974431,524287,131071,24571,61], 107, 1048447⟩]
    (all_cons_true s1759 rfl) (by decide +kernel)

theorem s1832 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [131071,8191,4937,61,37], 64, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [315967,131071,8191,61,37], 70, 315967⟩, ⟨1, [499711,131071,8191,4937,37], 77, 499711⟩, ⟨1, [262111,131071,4937,61,37], 69, 262111⟩, ⟨0, [374783,131071,8191,4937,37], 75, 374783⟩]
    (all_cons_true s1825 (all_cons_true s1828 (all_cons_true s1830 (all_cons_true s1831 rfl)))) (by decide +kernel)

theorem s1868 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [4943,887,61], 37, 4943⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,4943,887,61], 50, 8191⟩]
    (all_cons_true s1867 rfl) (by decide +kernel)

theorem s1885 : ShapeChecker.valid (HotList128.window) (fun _ => true) 32 ⟨0, [383,191,61,37,13], 40, 383⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [487,383,191,37,13], 43, 487⟩]
    (all_cons_true s1884 rfl) (by decide +kernel)

theorem s1904 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [131071,61561,12241,8191,991,751], 88, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [391711,131071,61561,8191,991,751], 93, 391711⟩, ⟨0, [262111,131071,61561,12241,991,751], 93, 262111⟩, ⟨0, [492487,131071,12241,8191,991,751], 91, 492487⟩]
    (all_cons_true s1896 (all_cons_true s1902 (all_cons_true s1903 rfl))) (by decide +kernel)

theorem s1950 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [7933,6121,6007,1663,37], 63, 7933⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,7933,6121,6007,1663,37], 76, 8191⟩]
    (all_cons_true s1949 rfl) (by decide +kernel)

theorem s1985 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [3967,1531,823,191,127,37], 61, 3967⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [126943,1531,823,191,127,37], 66, 126943⟩, ⟨0, [131071,3967,1531,823,191,127,37], 78, 131071⟩]
    (all_cons_true s1979 (all_cons_true s1984 rfl)) (by decide +kernel)

theorem s2007 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [48991,16381,7927,7621,191,127], 79, 48991⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,48991,16381,7927,7621,191,127], 96, 131071⟩]
    (all_cons_true s2006 rfl) (by decide +kernel)

theorem s2097 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [524287,499711,131071,115931,8191,1663,751,127], 121, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,524287,499711,131071,115931,1663,751,127], 128, 1048447⟩, ⟨0, [1048573,499711,131071,115931,8191,1663,751,127], 122, 1048573⟩]
    (all_cons_true s2088 (all_cons_true s2096 rfl)) (by decide +kernel)

theorem s2149 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [9011,8191,4831,1663,127,61], 71, 9011⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,9011,8191,4831,1663,127,61], 88, 131071⟩, ⟨0, [154591,9011,8191,1663,127,61], 76, 154591⟩]
    (all_cons_true s2144 (all_cons_true s2148 rfl)) (by decide +kernel)

theorem s2161 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [31231,24571,4831,1663,751,127], 78, 31231⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,31231,24571,4831,1663,751,127], 95, 131071⟩]
    (all_cons_true s2160 rfl) (by decide +kernel)

theorem s2215 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [154591,24571,8191,1951,751,127,13], 85, 154591⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,154591,24571,8191,1951,751,127,13], 104, 524287⟩, ⟨0, [786271,154591,8191,1951,751,127,13], 90, 786271⟩, ⟨0, [262111,154591,24571,1951,751,127,13], 90, 262111⟩]
    (all_cons_true s2212 (all_cons_true s2213 (all_cons_true s2214 rfl))) (by decide +kernel)

theorem s2240 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [154591,131071,48767,8191,6007,1951,13], 99, 154591⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [249727,154591,131071,48767,8191,6007,13], 106, 249727⟩]
    (all_cons_true s2239 rfl) (by decide +kernel)

theorem s2283 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [26407,15607,8191,751,151], 69, 26407⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [131071,26407,15607,8191,751,151], 86, 131071⟩]
    (all_cons_true s2282 rfl) (by decide +kernel)

theorem s2303 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [15607,8191,3623,751,127,13], 68, 15607⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16381,15607,3623,751,127,13], 69, 16381⟩]
    (all_cons_true s2302 rfl) (by decide +kernel)

theorem s2328 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [24571,8191,6007,4831,3301,61], 79, 24571⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [26407,24571,8191,6007,4831,61], 82, 26407⟩, ⟨0, [31231,24571,8191,6007,4831,3301], 88, 31231⟩]
    (all_cons_true s2325 (all_cons_true s2327 rfl)) (by decide +kernel)

theorem s2346 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [115903,52813,8191,751,61], 70, 115903⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,115903,52813,8191,751,61], 87, 131071⟩]
    (all_cons_true s2345 rfl) (by decide +kernel)

theorem s2371 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [1523,751,151,61,13], 46, 1523⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4831,1523,751,61,13], 51, 4831⟩, ⟨0, [6091,751,151,61,13], 48, 6091⟩]
    (all_cons_true s2369 (all_cons_true s2370 rfl)) (by decide +kernel)

theorem s2440 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [8191,7247,487,127,47,13], 60, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [15583,8191,7247,127,47,13], 65, 15583⟩, ⟨0, [16381,7247,487,127,47,13], 61, 16381⟩]
    (all_cons_true s2436 (all_cons_true s2439 rfl)) (by decide +kernel)

theorem s2465 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [9007,8191,4831,127,61,13], 64, 9007⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [9661,9007,8191,127,61,13], 65, 9661⟩]
    (all_cons_true s2464 rfl) (by decide +kernel)

theorem s2507 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [4831,1951,1663,1523,47], 59, 4831⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6091,4831,1951,1663,47], 61, 6091⟩]
    (all_cons_true s2506 rfl) (by decide +kernel)

theorem s2557 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [388111,131071,19423,8191,1663,751,61], 98, 388111⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,388111,131071,19423,8191,1663,751,61], 117, 524287⟩, ⟨0, [776221,131071,19423,8191,1663,751,61], 99, 776221⟩, ⟨0, [499711,388111,131071,19423,8191,1663,751], 111, 499711⟩]
    (all_cons_true s2544 (all_cons_true s2552 (all_cons_true s2556 rfl))) (by decide +kernel)

theorem s2575 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [1048447,573763,524287,131071,19423,1663,127,61], 122, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,1048447,573763,131071,19423,1663,127,61], 123, 1048573⟩, ⟨0, [2096893,573763,524287,131071,19423,1663,127,61], 123, 2096893⟩]
    (all_cons_true s2572 (all_cons_true s2574 rfl)) (by decide +kernel)

theorem s2585 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [2096893,1270531,1048573,131071,19423,751,127,61], 124, 2096893⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4194271,2096893,1270531,1048573,19423,751,127,61], 129, 4194271⟩, ⟨0, [2541061,2096893,1048573,131071,19423,751,127,61], 125, 2541061⟩]
    (all_cons_true s2583 (all_cons_true s2584 rfl)) (by decide +kernel)

theorem s2607 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [499711,131071,19423,8191,1663,751,191,127], 107, 499711⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,499711,131071,19423,8191,1663,751,191,127], 126, 524287⟩]
    (all_cons_true s2606 rfl) (by decide +kernel)

theorem s2640 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [262111,19423,1663,751,191,127,61], 82, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [388111,262111,19423,1663,751,61], 86, 388111⟩]
    (all_cons_true s2639 rfl) (by decide +kernel)

end SevenSegments
