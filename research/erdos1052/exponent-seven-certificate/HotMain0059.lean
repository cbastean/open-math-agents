import HotMain0015
import HotMain0016
import HotMain0017
import HotMain0018
import HotMain0036
import HotMain0037
import HotMain0038
import HotMain0049
import HotMain0050
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s1809 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [31231,8191,6143,823,37], 66, 31231⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [131071,31231,8191,6143,823,37], 83, 131071⟩, ⟨1, [60901,31231,8191,6143], 67, 60901⟩]
    (all_cons_true s1807 (all_cons_true s1808 rfl)) (by decide +kernel)

theorem s1821 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [2096893,524287,315967,131071,61,37], 97, 2096893⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [10110943,2096893,524287,131071,61,37], 102, 10110943⟩]
    (all_cons_true s1820 rfl) (by decide +kernel)

theorem s1844 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨1, [8191,7103,823,61], 52, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [28411,8191,823,61], 54, 28411⟩, ⟨1, [16381,7103,823,61], 53, 16381⟩, ⟨0, [19751,8191,7103,61], 55, 19751⟩]
    (all_cons_true s1840 (all_cons_true s1842 (all_cons_true s1843 rfl))) (by decide +kernel)

theorem s1851 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [131071,8191,3547,103,61], 65, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [210943,131071,8191,3547,61], 76, 210943⟩, ⟨1, [262111,131071,3547,103,61], 70, 262111⟩]
    (all_cons_true s1849 (all_cons_true s1850 rfl)) (by decide +kernel)

theorem s1859 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [8191,6143,887,103,61], 57, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [13183,8191,6143,887,61], 64, 13183⟩]
    (all_cons_true s1858 rfl) (by decide +kernel)

theorem s1864 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [79087,56767,16381,61], 61, 79087⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,79087,56767,16381,61], 78, 131071⟩]
    (all_cons_true s1863 rfl) (by decide +kernel)

theorem s1880 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [6121,487,191,37,13], 47, 6121⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,6121,487,191,37,13], 60, 8191⟩, ⟨0, [12241,487,191,37,13], 48, 12241⟩]
    (all_cons_true s1877 (all_cons_true s1879 rfl)) (by decide +kernel)

theorem s1893 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [1048573,1048447,391711,131071,61561,991,751], 120, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [2029567,1048573,1048447,391711,131071,61561,751], 131, 2029567⟩]
    (all_cons_true s1892 rfl) (by decide +kernel)

theorem s1900 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [1048573,262111,131071,61561,12241,991,751], 113, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [2029567,1048573,262111,131071,61561,12241,751], 124, 2029567⟩]
    (all_cons_true s1899 rfl) (by decide +kernel)

theorem s1916 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [131071,123127,24481,8191,991,751], 90, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [262111,131071,123127,24481,991,751], 95, 262111⟩]
    (all_cons_true s1915 rfl) (by decide +kernel)

theorem s1926 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [123127,8191,7927,6121,751], 74, 123127⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,123127,8191,7927,6121,751], 91, 131071⟩]
    (all_cons_true s1925 rfl) (by decide +kernel)

theorem s1937 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [6007,3061,991,37,13], 52, 6007⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6121,6007,991,37,13], 53, 6121⟩]
    (all_cons_true s1936 rfl) (by decide +kernel)

theorem s1946 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [524287,131071,16381,7933,6121,6007,1663,37], 113, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1015423,524287,131071,16381,6121,6007,1663,37], 120, 1015423⟩, ⟨0, [783487,524287,131071,16381,7933,6007,1663,37], 120, 783487⟩]
    (all_cons_true s1943 (all_cons_true s1945 rfl)) (by decide +kernel)

theorem s1965 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [8191,991,191,47,37,13], 54, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16381,991,191,47,37,13], 55, 16381⟩]
    (all_cons_true s1964 rfl) (by decide +kernel)

theorem s1975 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [524287,388111,131071,126943,1531,823,37], 106, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [776221,524287,131071,126943,1531,823,37], 107, 776221⟩, ⟨0, [974431,524287,388111,131071,126943,1531], 111, 974431⟩, ⟨0, [1685503,524287,388111,131071,126943,1531,37], 117, 1685503⟩]
    (all_cons_true s1971 (all_cons_true s1973 (all_cons_true s1974 rfl))) (by decide +kernel)

theorem s1983 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [195967,131071,3967,823,191,127,37], 85, 195967⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [388111,195967,131071,3967,823,37], 89, 388111⟩]
    (all_cons_true s1982 rfl) (by decide +kernel)

theorem s1994 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [7873,1531,823,191,37], 55, 7873⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,7873,1531,823,191,37], 68, 8191⟩]
    (all_cons_true s1993 rfl) (by decide +kernel)

theorem s2003 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [487741,388111,131071,48991,16381,7927], 106, 487741⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,487741,388111,131071,48991,16381,7927], 125, 524287⟩]
    (all_cons_true s2002 rfl) (by decide +kernel)

theorem s2012 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [15241,8191,7927,1531,191,127], 74, 15241⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [48991,15241,8191,7927,191,127], 79, 48991⟩]
    (all_cons_true s2011 rfl) (by decide +kernel)

theorem s2023 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [7927,1531,191,127,103,37], 59, 7927⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,7927,1531,191,127,103,37], 72, 8191⟩]
    (all_cons_true s2022 rfl) (by decide +kernel)

theorem s2029 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [1531,191,127,103,37,31], 51, 1531⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [3061,191,127,103,37,31], 52, 3061⟩]
    (all_cons_true s2028 rfl) (by decide +kernel)

theorem s2034 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [7927,823,443,191,127], 55, 7927⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,7927,823,443,191,127], 68, 8191⟩]
    (all_cons_true s2033 rfl) (by decide +kernel)

theorem s2048 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [524221,190753,131071,9661,1663,61], 94, 524221⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,524221,190753,131071,9661,1663,61], 113, 524287⟩]
    (all_cons_true s2047 rfl) (by decide +kernel)

theorem s2061 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [524221,195071,131071,9661,1663,751,61], 102, 524221⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,524221,195071,131071,9661,1663,751,61], 121, 524287⟩]
    (all_cons_true s2060 rfl) (by decide +kernel)

theorem s2070 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [499711,288383,262111,131071,9661,1663,127], 112, 499711⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524221,499711,288383,131071,9661,1663,127], 113, 524221⟩]
    (all_cons_true s2069 rfl) (by decide +kernel)

theorem s2080 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [7419583,6152191,4194271,1048447,524287,499711,1663,127], 152, 7419583⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [33554167,7419583,6152191,1048447,524287,499711,1663,127], 155, 33554167⟩]
    (all_cons_true s2079 rfl) (by decide +kernel)

theorem s2093 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [6152191,4194271,1048573,499711,115931,8191,1663,127], 140, 6152191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [7419583,6152191,4194271,1048573,499711,8191,1663,127], 146, 7419583⟩]
    (all_cons_true s2092 rfl) (by decide +kernel)

theorem s2103 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [1048573,1048447,131071,115931,1663,751,127,61], 116, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1689607,1048573,1048447,131071,115931,751,61], 119, 1689607⟩, ⟨0, [2096893,1048573,131071,115931,1663,751,127,61], 117, 2096893⟩]
    (all_cons_true s2101 (all_cons_true s2102 rfl)) (by decide +kernel)

theorem s2114 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [131071,91621,9661,8191,1663,127], 88, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,131071,91621,9661,8191,1663,127], 107, 524287⟩, ⟨1, [732967,131071,9661,8191,1663,127], 91, 732967⟩]
    (all_cons_true s2112 (all_cons_true s2113 rfl)) (by decide +kernel)

theorem s2132 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [1048447,524287,499711,131071,9011,4831,1663,127], 127, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,1048447,499711,131071,9011,4831,1663,127], 128, 1048573⟩]
    (all_cons_true s2131 rfl) (by decide +kernel)

theorem s2142 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [576703,524287,131071,8191,4831,1663,127,61], 113, 576703⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,576703,524287,131071,4831,1663,127,61], 120, 1048447⟩]
    (all_cons_true s2141 rfl) (by decide +kernel)

theorem s2157 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [1048573,786271,131071,31231,4831,1663,751,127], 120, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [54493183,1048573,786271,131071,31231,4831,751,127], 135, 54493183⟩]
    (all_cons_true s2156 rfl) (by decide +kernel)

theorem s2168 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [15493,6007,4831,1663], 60, 15493⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [131071,15493,6007,4831,1663], 77, 131071⟩]
    (all_cons_true s2167 rfl) (by decide +kernel)

theorem s2184 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [524287,8191,6143,6007,1663,151,127,61], 97, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,524287,6143,6007,1663,151,127,61], 104, 1048447⟩, ⟨0, [1048573,8191,6143,6007,1663,151,127,61], 98, 1048573⟩, ⟨0, [1572607,524287,8191,6007,1663,151,127,61], 105, 1572607⟩, ⟨0, [1689607,524287,8191,6143,6007,151,61], 100, 1689607⟩]
    (all_cons_true s2175 (all_cons_true s2180 (all_cons_true s2182 (all_cons_true s2183 rfl)))) (by decide +kernel)

theorem s2191 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [131071,6007,3623,1663,127,61], 74, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [499711,131071,6007,3623,1663,127], 87, 499711⟩]
    (all_cons_true s2190 rfl) (by decide +kernel)

theorem s2196 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [8191,3623,1663,751,127,61], 67, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [31231,8191,3623,1663,751,127], 76, 31231⟩]
    (all_cons_true s2195 rfl) (by decide +kernel)

theorem s2205 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [6152191,1048573,1048447,154591,24571,1951,127,13], 125, 6152191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [109051903,6152191,1048573,1048447,154591,24571,1951,127], 148, 109051903⟩, ⟨0, [196870111,1048573,1048447,154591,24571,1951,127,13], 130, 196870111⟩]
    (all_cons_true s2202 (all_cons_true s2204 rfl)) (by decide +kernel)

theorem s2220 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [524287,131071,24571,8191,4831,1951,751,127,13], 116, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [3995647,524287,131071,24571,8191,4831,751,127,13], 127, 3995647⟩, ⟨0, [4194271,524287,24571,8191,4831,1951,751,127,13], 121, 4194271⟩]
    (all_cons_true s2218 (all_cons_true s2219 rfl)) (by decide +kernel)

theorem s2236 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [524287,524221,249727,154591,131071,48767,6007,13], 131, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1236727,524287,524221,249727,131071,48767,6007,13], 134, 1236727⟩]
    (all_cons_true s2235 rfl) (by decide +kernel)

theorem s2247 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [131071,39623,8191,6007,4831,1951], 90, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [154591,131071,39623,8191,6007,1951], 95, 154591⟩]
    (all_cons_true s2246 rfl) (by decide +kernel)

end SevenSegments
