import HotMain0015
import HotMain0016
import HotMain0035
import HotMain0036
import HotMain0037
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s1604 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [150343,131071,24571,23371,8191,1663], 96, 150343⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,150343,131071,24571,23371,8191,1663], 115, 524287⟩]
    (all_cons_true s1603 rfl) (by decide +kernel)

theorem s1620 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [52813,28351,15607,8191], 68, 52813⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [56701,52813,15607,8191], 69, 56701⟩]
    (all_cons_true s1619 rfl) (by decide +kernel)

theorem s1625 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [16381,15607,3301,443], 59, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [26407,16381,15607,443], 62, 26407⟩]
    (all_cons_true s1624 rfl) (by decide +kernel)

theorem s1631 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [8191,6143,3301,1951,443], 66, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,8191,6143,3301,1951,443], 83, 131071⟩]
    (all_cons_true s1630 rfl) (by decide +kernel)

theorem s1636 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [524287,131071,10627,8191,1951,127,13], 93, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,524287,131071,10627,1951,127,13], 100, 1048447⟩]
    (all_cons_true s1635 rfl) (by decide +kernel)

theorem s1644 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [524287,170047,131071,8191,1663,127,61], 99, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,524287,170047,131071,1663,127,61], 106, 1048447⟩]
    (all_cons_true s1643 rfl) (by decide +kernel)

theorem s1651 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [28351,8191,2927,1663,127], 66, 28351⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,28351,8191,2927,1663,127], 83, 131071⟩]
    (all_cons_true s1650 rfl) (by decide +kernel)

theorem s1656 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [6143,1663,443,127,61], 54, 6143⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,6143,1663,443,127,61], 67, 8191⟩]
    (all_cons_true s1655 rfl) (by decide +kernel)

theorem s1665 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [1048447,524287,499711,131071,37591,311], 109, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [2096893,524287,499711,131071,37591,311], 110, 2096893⟩, ⟨1, [4194271,1048447,524287,499711,37591,311], 114, 4194271⟩]
    (all_cons_true s1662 (all_cons_true s1664 rfl)) (by decide +kernel)

theorem s1671 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [955391,524287,131071,37591,8191,61], 99, 955391⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,955391,524287,131071,37591,61], 106, 1048447⟩]
    (all_cons_true s1670 rfl) (by decide +kernel)

theorem s1678 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [48767,8191,311,61,37], 57, 48767⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,48767,8191,311,61,37], 74, 131071⟩]
    (all_cons_true s1677 rfl) (by decide +kernel)

theorem s1681 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨1, [46027,8191,127,61], 52, 46027⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [131071,46027,8191,127,61], 69, 131071⟩]
    (all_cons_true s1680 rfl) (by decide +kernel)

theorem s1693 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [131071,8191,3547,1951,761,13], 75, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [262111,131071,3547,1951,761,13], 80, 262111⟩, ⟨0, [249727,131071,8191,3547,761,13], 82, 249727⟩]
    (all_cons_true s1690 (all_cons_true s1692 rfl)) (by decide +kernel)

theorem s1701 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [131071,16381,3547,1951,1663,1523], 84, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,131071,16381,3547,1951,1663,1523], 103, 524287⟩]
    (all_cons_true s1700 rfl) (by decide +kernel)

theorem s1711 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [37591,8191,1951,1867], 59, 37591⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [59743,37591,8191,1951], 64, 59743⟩]
    (all_cons_true s1710 rfl) (by decide +kernel)

theorem s1727 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [1048573,1048447,786271,131071,823,61,37], 108, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1685503,1048573,1048447,786271,131071,61,37], 119, 1685503⟩, ⟨1, [2096893,1048573,786271,131071,823,61,37], 109, 2096893⟩]
    (all_cons_true s1725 (all_cons_true s1726 rfl)) (by decide +kernel)

theorem s1730 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨1, [16777183,7995391,4194271,2096893,1685503,786271,37], 146, 16777183⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [33554167,16777183,7995391,2096893,1685503,786271,37], 149, 33554167⟩]
    (all_cons_true s1729 rfl) (by decide +kernel)

theorem s1741 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [1948861,786271,524287,131071,8191,61], 106, 1948861⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [3897721,786271,524287,131071,8191,61], 107, 3897721⟩]
    (all_cons_true s1740 rfl) (by decide +kernel)

theorem s1750 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨1, [4194271,3897721,2096893,524287,24571,61], 115, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [7795441,4194271,2096893,524287,24571,61], 116, 7795441⟩]
    (all_cons_true s1749 rfl) (by decide +kernel)

theorem s1758 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [1048573,1048447,974431,131071,24571,61], 108, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1948861,1048573,1048447,131071,24571,61], 109, 1948861⟩]
    (all_cons_true s1757 rfl) (by decide +kernel)

theorem s1764 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [786431,524287,131071,24571,8191,823,61,37], 113, 786431⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,786431,524287,131071,24571,823,61,37], 120, 1048447⟩, ⟨0, [974431,786431,524287,131071,24571,8191,61], 118, 974431⟩]
    (all_cons_true s1762 (all_cons_true s1763 rfl)) (by decide +kernel)

theorem s1767 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [1048447,524287,131071,24571,823,61,37], 102, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1048573,1048447,131071,24571,823,61,37], 103, 1048573⟩]
    (all_cons_true s1766 rfl) (by decide +kernel)

theorem s1772 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [2096893,524287,499711,131071,24571,823,37], 116, 2096893⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [4194271,2096893,524287,499711,24571,823,37], 121, 4194271⟩]
    (all_cons_true s1771 rfl) (by decide +kernel)

theorem s1787 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [974431,262111,131071,24571,61], 86, 974431⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1948861,262111,131071,24571,61], 87, 1948861⟩]
    (all_cons_true s1786 rfl) (by decide +kernel)

theorem s1801 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [262111,24571,823,61,37], 64, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [499711,262111,24571,823,37], 77, 499711⟩, ⟨1, [524221,24571,823,61,37], 65, 524221⟩, ⟨0, [374783,262111,24571,823,37], 75, 374783⟩]
    (all_cons_true s1798 (all_cons_true s1799 (all_cons_true s1800 rfl))) (by decide +kernel)

theorem s1807 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [131071,31231,8191,6143,823,37], 83, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [262111,131071,31231,6143,823,37], 88, 262111⟩]
    (all_cons_true s1806 rfl) (by decide +kernel)

theorem s1813 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [36857,8191,823,61,37], 58, 36857⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [60901,36857,8191,61], 59, 60901⟩, ⟨0, [72223,36857,8191,823], 63, 72223⟩]
    (all_cons_true s1811 (all_cons_true s1812 rfl)) (by decide +kernel)

theorem s1820 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [10110943,2096893,524287,131071,61,37], 102, 10110943⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [67108351,10110943,2096893,524287,61,37], 111, 67108351⟩]
    (all_cons_true s1819 rfl) (by decide +kernel)

theorem s1828 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [499711,131071,8191,4937,37], 77, 499711⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,499711,131071,8191,4937,37], 96, 524287⟩]
    (all_cons_true s1827 rfl) (by decide +kernel)

theorem s1840 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [28411,8191,823,61], 54, 28411⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [31231,28411,8191,823], 63, 31231⟩, ⟨1, [56821,8191,823,61], 55, 56821⟩]
    (all_cons_true s1838 (all_cons_true s1839 rfl)) (by decide +kernel)

theorem s1849 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [210943,131071,8191,3547,61], 76, 210943⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [262111,210943,131071,3547,61], 81, 262111⟩]
    (all_cons_true s1848 rfl) (by decide +kernel)

theorem s1858 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [13183,8191,6143,887,61], 64, 13183⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [24571,13183,8191,887,61], 66, 24571⟩]
    (all_cons_true s1857 rfl) (by decide +kernel)

theorem s1863 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [131071,79087,56767,16381,61], 78, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,131071,79087,56767,16381,61], 97, 524287⟩]
    (all_cons_true s1862 rfl) (by decide +kernel)

theorem s1877 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [8191,6121,487,191,37,13], 60, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [15583,8191,6121,191,37,13], 65, 15583⟩, ⟨0, [16381,6121,487,191,37,13], 61, 16381⟩, ⟨0, [36037,8191,6121,191,13], 61, 36037⟩]
    (all_cons_true s1873 (all_cons_true s1875 (all_cons_true s1876 rfl))) (by decide +kernel)

theorem s1892 : ShapeChecker.valid (HotList128.window) (fun _ => true) 17 ⟨0, [2029567,1048573,1048447,391711,131071,61561,751], 131, 2029567⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [2096893,2029567,1048573,391711,131071,61561,751], 132, 2096893⟩]
    (all_cons_true s1891 rfl) (by decide +kernel)

theorem s1899 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [2029567,1048573,262111,131071,61561,12241,751], 124, 2029567⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6152191,2029567,1048573,262111,131071,61561,12241], 137, 6152191⟩]
    (all_cons_true s1898 rfl) (by decide +kernel)

theorem s1908 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [123121,12241,8191,991,751], 72, 123121⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [391711,123121,8191,991,751], 77, 391711⟩, ⟨0, [262111,123121,12241,991,751], 77, 262111⟩]
    (all_cons_true s1906 (all_cons_true s1907 rfl)) (by decide +kernel)

theorem s1915 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [262111,131071,123127,24481,991,751], 95, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,262111,131071,123127,24481,991,751], 114, 524287⟩]
    (all_cons_true s1914 rfl) (by decide +kernel)

theorem s1925 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [131071,123127,8191,7927,6121,751], 91, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,131071,123127,8191,7927,6121,751], 110, 524287⟩]
    (all_cons_true s1924 rfl) (by decide +kernel)

theorem s1931 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [12241,7927,751,37,13], 54, 12241⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [15391,12241,7927,751], 59, 15391⟩]
    (all_cons_true s1930 rfl) (by decide +kernel)

end SevenSegments
