import HotMain0009
import HotMain0012
import HotMain0013
import HotMain0014
import HotMain0017
import HotMain0018
import HotMain0033
import HotMain0034
import HotMain0037
import HotMain0048
import HotMain0049
import HotMain0050
import HotMain0057
import HotMain0058
import HotMain0066
import HotMain0070
import HotMain0071
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s1100 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [524287,249727,131071,61561,8191,383,127], 109, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1048447,524287,249727,131071,61561,383,127], 116, 1048447⟩, ⟨0, [780287,524287,249727,131071,61561,8191,383], 120, 780287⟩]
    (all_cons_true s1098 (all_cons_true s1099 rfl)) (by decide +kernel)

theorem s1202 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [98047,75181,15607,8191,13], 74, 98047⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [131071,98047,75181,15607,8191,13], 91, 131071⟩]
    (all_cons_true s1201 rfl) (by decide +kernel)

theorem s1248 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [9397,8191,1951,383,13], 60, 9397⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [98047,9397,8191,1951,13], 68, 98047⟩, ⟨1, [131071,9397,8191,1951,383,13], 77, 131071⟩]
    (all_cons_true s1243 (all_cons_true s1247 rfl)) (by decide +kernel)

theorem s1277 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [6143,1951,383,127,37,13], 57, 6143⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [24571,1951,383,127,37,13], 59, 24571⟩, ⟨0, [15391,6143,1951,383,127], 62, 15391⟩, ⟨0, [15607,6143,383,127,37,13], 60, 15607⟩]
    (all_cons_true s1265 (all_cons_true s1272 (all_cons_true s1276 rfl))) (by decide +kernel)

theorem s1285 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [15607,9397,383,13], 50, 15607⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [18793,15607,383,13], 51, 18793⟩]
    (all_cons_true s1284 rfl) (by decide +kernel)

theorem s1304 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [7995391,1048573,262111,131071,37591,1663,383], 123, 7995391⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [25100287,7995391,1048573,262111,131071,37591,1663], 139, 25100287⟩, ⟨1, [15990781,1048573,262111,131071,37591,1663,383], 124, 15990781⟩, ⟨0, [14434943,7995391,1048573,262111,131071,1663,383], 130, 14434943⟩]
    (all_cons_true s1298 (all_cons_true s1301 (all_cons_true s1303 rfl))) (by decide +kernel)

theorem s1363 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [524287,499711,131071,37591,8191,1663,383], 113, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1048447,524287,499711,131071,37591,1663,383], 120, 1048447⟩, ⟨0, [786431,524287,499711,131071,37591,8191,1663,383], 131, 786431⟩]
    (all_cons_true s1358 (all_cons_true s1362 rfl)) (by decide +kernel)

theorem s1422 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [31231,8191,1663,383,127,37], 70, 31231⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [131071,31231,8191,1663,383,127,37], 87, 131071⟩, ⟨1, [262111,31231,1663,383,127,37], 75, 262111⟩, ⟨0, [195071,31231,8191,1663,383,37], 79, 195071⟩, ⟨1, [524287,31231,8191,1663,383,127,37], 89, 524287⟩, ⟨0, [196583,31231,1663,383,127,37], 73, 196583⟩]
    (all_cons_true s1411 (all_cons_true s1417 (all_cons_true s1419 (all_cons_true s1420 (all_cons_true s1421 rfl))))) (by decide +kernel)

theorem s1432 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [131071,36767,8191,1663,127,61,37], 83, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [262111,131071,36767,1663,127,61,37], 88, 262111⟩, ⟨0, [499711,131071,36767,8191,1663,127,37], 96, 499711⟩]
    (all_cons_true s1425 (all_cons_true s1431 rfl)) (by decide +kernel)

theorem s1473 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [30781,1531,127,61], 49, 30781⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [131071,30781,1531,127,61], 66, 131071⟩]
    (all_cons_true s1472 rfl) (by decide +kernel)

theorem s1500 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [9187,8191,127,61,37,13], 57, 9187⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16381,9187,127,61,37,13], 58, 16381⟩, ⟨0, [15391,9187,8191,127,61], 62, 15391⟩]
    (all_cons_true s1498 (all_cons_true s1499 rfl)) (by decide +kernel)

theorem s1514 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [6143,3301,383,61,37], 53, 6143⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,6143,3301,383,61,37], 66, 8191⟩]
    (all_cons_true s1513 rfl) (by decide +kernel)

theorem s1544 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [16381,887,487,127,13], 54, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [131071,16381,887,487,127,13], 71, 131071⟩]
    (all_cons_true s1543 rfl) (by decide +kernel)

theorem s1578 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [6143,6091,487,37,13], 52, 6143⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,6143,6091,487,37,13], 65, 8191⟩]
    (all_cons_true s1577 rfl) (by decide +kernel)

theorem s1599 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [4603,487,127,37,13], 46, 4603⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,4603,487,127,37,13], 59, 8191⟩]
    (all_cons_true s1598 rfl) (by decide +kernel)

theorem s1608 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [18793,8191,6143,5843,1663], 72, 18793⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [23371,18793,8191,6143,1663], 74, 23371⟩]
    (all_cons_true s1607 rfl) (by decide +kernel)

theorem s1628 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [8191,3301,1951,443], 55, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [15607,8191,3301,443], 58, 15607⟩, ⟨1, [16381,3301,1951,443], 56, 16381⟩]
    (all_cons_true s1626 (all_cons_true s1627 rfl)) (by decide +kernel)

theorem s1640 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [2657,1951,127,13], 42, 2657⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,2657,1951,127,13], 55, 8191⟩]
    (all_cons_true s1639 rfl) (by decide +kernel)

theorem s1648 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [2657,1663,127,61], 44, 2657⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,2657,1663,127,61], 57, 8191⟩]
    (all_cons_true s1647 rfl) (by decide +kernel)

theorem s1675 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨1, [37591,8191,311,61], 53, 37591⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [131071,37591,8191,311,61], 70, 131071⟩]
    (all_cons_true s1674 rfl) (by decide +kernel)

theorem s1697 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [887,761,61,13], 38, 887⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1951,887,761,13], 43, 1951⟩]
    (all_cons_true s1696 rfl) (by decide +kernel)

theorem s1705 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [1951,1663,1523,887], 51, 1951⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [3547,1951,1663,1523], 53, 3547⟩]
    (all_cons_true s1704 rfl) (by decide +kernel)

theorem s1715 : ShapeChecker.valid (HotList128.window) (fun _ => true) 32 ⟨0, [467,127,61,37], 36, 467⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1867,127,61,37], 38, 1867⟩]
    (all_cons_true s1714 rfl) (by decide +kernel)

theorem s1735 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [1685503,1048447,786271,524287,131071,61,37], 118, 1685503⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [2096893,1685503,786271,524287,131071,61,37], 119, 2096893⟩]
    (all_cons_true s1734 rfl) (by decide +kernel)

theorem s1759 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [1048447,974431,524287,131071,24571,61], 107, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1948861,1048447,524287,131071,24571,61], 108, 1948861⟩, ⟨1, [1048573,1048447,974431,131071,24571,61], 108, 1048573⟩]
    (all_cons_true s1754 (all_cons_true s1758 rfl)) (by decide +kernel)

theorem s1825 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [315967,131071,8191,61,37], 70, 315967⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,315967,131071,8191,61,37], 89, 524287⟩]
    (all_cons_true s1824 rfl) (by decide +kernel)

theorem s1867 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [8191,4943,887,61], 50, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16381,4943,887,61], 51, 16381⟩]
    (all_cons_true s1866 rfl) (by decide +kernel)

theorem s1884 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [487,383,191,37,13], 43, 487⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1531,487,191,37,13], 45, 1531⟩]
    (all_cons_true s1883 rfl) (by decide +kernel)

theorem s1896 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [391711,131071,61561,8191,991,751], 93, 391711⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,391711,131071,61561,8191,991,751], 112, 524287⟩]
    (all_cons_true s1895 rfl) (by decide +kernel)

theorem s1932 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [7927,6121,751,37,13], 53, 7927⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,7927,6121,751,37,13], 66, 8191⟩, ⟨0, [12241,7927,751,37,13], 54, 12241⟩]
    (all_cons_true s1928 (all_cons_true s1931 rfl)) (by decide +kernel)

theorem s1949 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [8191,7933,6121,6007,1663,37], 76, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16381,7933,6121,6007,1663,37], 77, 16381⟩]
    (all_cons_true s1948 rfl) (by decide +kernel)

theorem s1979 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [126943,1531,823,191,127,37], 66, 126943⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,126943,1531,823,191,127,37], 83, 131071⟩]
    (all_cons_true s1978 rfl) (by decide +kernel)

theorem s2006 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [131071,48991,16381,7927,7621,191,127], 96, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [243871,131071,48991,16381,7927,191,127], 101, 243871⟩]
    (all_cons_true s2005 rfl) (by decide +kernel)

theorem s2037 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [443,191,127,103,31], 44, 443⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [823,443,191,127,31], 47, 823⟩]
    (all_cons_true s2036 rfl) (by decide +kernel)

theorem s2076 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [131071,9661,8191,1663,751,127,61], 87, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [190753,131071,9661,8191,1663,61], 88, 190753⟩, ⟨0, [195071,131071,9661,8191,1663,751,61], 96, 195071⟩, ⟨1, [262111,131071,9661,1663,751,127,61], 92, 262111⟩, ⟨0, [288383,131071,9661,8191,1663,127,61], 94, 288383⟩]
    (all_cons_true s2056 (all_cons_true s2066 (all_cons_true s2074 (all_cons_true s2075 rfl)))) (by decide +kernel)

theorem s2088 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [1048447,524287,499711,131071,115931,1663,751,127], 128, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4194271,1048447,524287,499711,115931,1663,751,127], 133, 4194271⟩, ⟨0, [3405823,1048447,524287,499711,131071,115931,751,127], 139, 3405823⟩, ⟨0, [6152191,1048447,524287,499711,131071,115931,1663,127], 141, 6152191⟩, ⟨0, [2096893,524287,499711,131071,115931,1663,751,127], 129, 2096893⟩]
    (all_cons_true s2082 (all_cons_true s2084 (all_cons_true s2086 (all_cons_true s2087 rfl)))) (by decide +kernel)

theorem s2144 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [131071,9011,8191,4831,1663,127,61], 88, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [499711,131071,9011,8191,4831,1663,127], 101, 499711⟩, ⟨0, [262111,131071,9011,4831,1663,127,61], 93, 262111⟩, ⟨0, [524287,131071,9011,8191,4831,1663,127,61], 107, 524287⟩]
    (all_cons_true s2134 (all_cons_true s2138 (all_cons_true s2143 rfl))) (by decide +kernel)

theorem s2160 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [131071,31231,24571,4831,1663,751,127], 95, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,131071,31231,24571,4831,1663,751,127], 114, 524287⟩]
    (all_cons_true s2159 rfl) (by decide +kernel)

theorem s2187 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [6007,1663,151,127,61], 54, 6007⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6143,6007,1663,151,127,61], 65, 6143⟩]
    (all_cons_true s2186 rfl) (by decide +kernel)

theorem s2212 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [524287,154591,24571,8191,1951,751,127,13], 104, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,524287,154591,24571,1951,751,127,13], 111, 1048447⟩, ⟨0, [1048573,154591,24571,8191,1951,751,127,13], 105, 1048573⟩]
    (all_cons_true s2210 (all_cons_true s2211 rfl)) (by decide +kernel)

end SevenSegments
