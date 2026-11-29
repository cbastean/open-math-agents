import HotMain0014
import HotMain0015
import HotMain0016
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s1677 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [131071,48767,8191,311,61,37], 74, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [262111,131071,48767,311,61,37], 79, 262111⟩]
    (all_cons_true s1676 rfl) (by decide +kernel)

theorem s1680 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [131071,46027,8191,127,61], 69, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [262111,131071,46027,127,61], 74, 262111⟩]
    (all_cons_true s1679 rfl) (by decide +kernel)

theorem s1684 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨1, [31231,8191,311,127,37], 59, 31231⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,31231,8191,311,127,37], 78, 524287⟩, ⟨1, [262111,31231,311,127,37], 64, 262111⟩]
    (all_cons_true s1682 (all_cons_true s1683 rfl)) (by decide +kernel)

theorem s1690 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [262111,131071,3547,1951,761,13], 80, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524221,131071,3547,1951,761,13], 81, 524221⟩]
    (all_cons_true s1689 rfl) (by decide +kernel)

theorem s1692 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [249727,131071,8191,3547,761,13], 82, 249727⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,249727,131071,8191,3547,761,13], 101, 524287⟩]
    (all_cons_true s1691 rfl) (by decide +kernel)

theorem s1700 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [524287,131071,16381,3547,1951,1663,1523], 103, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1816063,524287,131071,16381,1951,1663,1523], 112, 1816063⟩]
    (all_cons_true s1699 rfl) (by decide +kernel)

theorem s1710 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [59743,37591,8191,1951], 64, 59743⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [75181,59743,8191,1951], 65, 75181⟩]
    (all_cons_true s1709 rfl) (by decide +kernel)

theorem s1725 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [1685503,1048573,1048447,786271,131071,61,37], 119, 1685503⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [402650111,1685503,1048573,1048447,786271,61,37], 129, 402650111⟩, ⟨1, [1610283007,1685503,1048573,1048447,131071,61,37], 130, 1610283007⟩, ⟨0, [402603647,1685503,1048573,786271,131071,61,37], 126, 402603647⟩, ⟨1, [591654493,1685503,1048573,1048447,786271], 120, 591654493⟩, ⟨0, [465567743,1685503,1048573,1048447,786271,131071,61], 141, 465567743⟩, ⟨0, [465564191,1685503,1048573,1048447,786271,61], 124, 465564191⟩, ⟨1, [511703623,1685503,1048447,786271,131071,37], 122, 511703623⟩, ⟨1, [310377607,1685503,1048447,786271,131071,61], 122, 310377607⟩]
    (all_cons_true s1717 (all_cons_true s1718 (all_cons_true s1719 (all_cons_true s1720 (all_cons_true s1721 (all_cons_true s1722 (all_cons_true s1723 (all_cons_true s1724 rfl)))))))) (by decide +kernel)

theorem s1729 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨1, [33554167,16777183,7995391,2096893,1685503,786271,37], 149, 33554167⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [100663097,33554167,7995391,2096893,1685503,786271,37], 150, 100663097⟩]
    (all_cons_true s1728 rfl) (by decide +kernel)

theorem s1738 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [1048447,974431,786271,524287,131071,61], 112, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [4194271,1048447,974431,786271,524287,61], 117, 4194271⟩]
    (all_cons_true s1737 rfl) (by decide +kernel)

theorem s1740 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [3897721,786271,524287,131071,8191,61], 107, 3897721⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [4194271,3897721,786271,524287,8191,61], 112, 4194271⟩]
    (all_cons_true s1739 rfl) (by decide +kernel)

theorem s1746 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [786431,786271,524287,131071,8191,823,61,37], 118, 786431⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,786431,786271,131071,8191,823,61,37], 119, 1048573⟩, ⟨0, [1048447,786431,786271,524287,131071,823,61,37], 125, 1048447⟩]
    (all_cons_true s1744 (all_cons_true s1745 rfl)) (by decide +kernel)

theorem s1749 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨1, [7795441,4194271,2096893,524287,24571,61], 116, 7795441⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [7995391,7795441,4194271,2096893,524287,24571], 133, 7995391⟩]
    (all_cons_true s1748 rfl) (by decide +kernel)

theorem s1757 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [1948861,1048573,1048447,131071,24571,61], 109, 1948861⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [4194271,1948861,1048573,1048447,24571,61], 114, 4194271⟩, ⟨0, [6291437,1948861,1048447,131071,24571,61], 110, 6291437⟩]
    (all_cons_true s1755 (all_cons_true s1756 rfl)) (by decide +kernel)

theorem s1762 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [1048447,786431,524287,131071,24571,823,61,37], 120, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,1048447,786431,131071,24571,823,61,37], 121, 1048573⟩]
    (all_cons_true s1761 rfl) (by decide +kernel)

theorem s1766 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [1048573,1048447,131071,24571,823,61,37], 103, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1685503,1048573,1048447,131071,24571,61,37], 114, 1685503⟩]
    (all_cons_true s1765 rfl) (by decide +kernel)

theorem s1771 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [4194271,2096893,524287,499711,24571,823,37], 121, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [16777183,4194271,2096893,499711,24571,823,37], 126, 16777183⟩]
    (all_cons_true s1770 rfl) (by decide +kernel)

theorem s1774 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [1685503,1048447,524287,499711,131071,24571,37], 126, 1685503⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [10113017,1048447,524287,499711,131071,24571,37], 127, 10113017⟩]
    (all_cons_true s1773 rfl) (by decide +kernel)

theorem s1780 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [786271,499711,131071,8191,823,37], 94, 786271⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1048447,786271,499711,131071,823,37], 101, 1048447⟩]
    (all_cons_true s1779 rfl) (by decide +kernel)

theorem s1784 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [786271,262111,131071,823,61,37], 86, 786271⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1685503,786271,262111,131071,61,37], 97, 1685503⟩]
    (all_cons_true s1783 rfl) (by decide +kernel)

theorem s1786 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [1948861,262111,131071,24571,61], 87, 1948861⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [4194271,1948861,262111,24571,61], 92, 4194271⟩]
    (all_cons_true s1785 rfl) (by decide +kernel)

theorem s1791 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [374783,131071,24571,8191,823,37], 87, 374783⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [786271,374783,131071,8191,823,37], 92, 786271⟩, ⟨0, [524287,374783,131071,24571,8191,823,37], 106, 524287⟩]
    (all_cons_true s1789 (all_cons_true s1790 rfl)) (by decide +kernel)

theorem s1793 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [786271,131071,8191,823,61,37], 81, 786271⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [786431,786271,131071,8191,823,61,37], 99, 786431⟩]
    (all_cons_true s1792 rfl) (by decide +kernel)

theorem s1798 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [499711,262111,24571,823,37], 77, 499711⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524221,499711,24571,823,37], 78, 524221⟩]
    (all_cons_true s1797 rfl) (by decide +kernel)

theorem s1806 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [262111,131071,31231,6143,823,37], 88, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524221,131071,31231,6143,823,37], 89, 524221⟩]
    (all_cons_true s1805 rfl) (by decide +kernel)

theorem s1811 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [60901,36857,8191,61], 59, 60901⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,60901,36857,8191,61], 76, 131071⟩]
    (all_cons_true s1810 rfl) (by decide +kernel)

theorem s1815 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [19751,8191,6143,61,37], 60, 19751⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,19751,8191,6143,61,37], 79, 524287⟩]
    (all_cons_true s1814 rfl) (by decide +kernel)

theorem s1819 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [67108351,10110943,2096893,524287,61,37], 111, 67108351⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [536866807,10110943,2096893,524287,61,37], 114, 536866807⟩]
    (all_cons_true s1818 rfl) (by decide +kernel)

theorem s1827 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [524287,499711,131071,8191,4937,37], 96, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [786431,524287,499711,131071,8191,4937,37], 114, 786431⟩]
    (all_cons_true s1826 rfl) (by decide +kernel)

theorem s1830 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [262111,131071,4937,61,37], 69, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,262111,131071,4937,61,37], 88, 524287⟩]
    (all_cons_true s1829 rfl) (by decide +kernel)

theorem s1838 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [31231,28411,8191,823], 63, 31231⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [262111,31231,28411,823], 68, 262111⟩, ⟨1, [524287,31231,28411,8191,823], 82, 524287⟩]
    (all_cons_true s1836 (all_cons_true s1837 rfl)) (by decide +kernel)

theorem s1842 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [16381,7103,823,61], 53, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [131071,16381,7103,823,61], 70, 131071⟩]
    (all_cons_true s1841 rfl) (by decide +kernel)

theorem s1848 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [262111,210943,131071,3547,61], 81, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524221,210943,131071,3547,61], 82, 524221⟩]
    (all_cons_true s1847 rfl) (by decide +kernel)

theorem s1853 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [79103,8191,3547,61], 56, 79103⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,79103,8191,3547,61], 73, 131071⟩]
    (all_cons_true s1852 rfl) (by decide +kernel)

theorem s1857 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [24571,13183,8191,887,61], 66, 24571⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [56767,24571,13183,8191,61], 72, 56767⟩]
    (all_cons_true s1856 rfl) (by decide +kernel)

theorem s1862 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [524287,131071,79087,56767,16381,61], 97, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,131071,79087,56767,16381,61], 98, 1048573⟩]
    (all_cons_true s1861 rfl) (by decide +kernel)

theorem s1873 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [15583,8191,6121,191,37,13], 65, 15583⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,15583,8191,6121,191,37,13], 84, 524287⟩]
    (all_cons_true s1872 rfl) (by decide +kernel)

theorem s1875 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [16381,6121,487,191,37,13], 61, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,16381,6121,487,191,37,13], 78, 131071⟩]
    (all_cons_true s1874 rfl) (by decide +kernel)

theorem s1879 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [12241,487,191,37,13], 48, 12241⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [15391,12241,487,191], 53, 15391⟩]
    (all_cons_true s1878 rfl) (by decide +kernel)

theorem s1889 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [783421,524287,131071,61561,8191,991,751], 113, 783421⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,783421,524287,131071,61561,991,751], 120, 1048447⟩]
    (all_cons_true s1888 rfl) (by decide +kernel)

end SevenSegments
