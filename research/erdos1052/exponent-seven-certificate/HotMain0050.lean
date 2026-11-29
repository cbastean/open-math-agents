import HotMain0017
import HotMain0018
import HotMain0019
import HotMain0037
import HotMain0038
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s1936 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [6121,6007,991,37,13], 53, 6121⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [12241,6007,991,37,13], 54, 12241⟩]
    (all_cons_true s1935 rfl) (by decide +kernel)

theorem s1943 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [1015423,524287,131071,16381,6121,6007,1663,37], 120, 1015423⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,1015423,131071,16381,6121,6007,1663,37], 121, 1048573⟩]
    (all_cons_true s1942 rfl) (by decide +kernel)

theorem s1953 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [8191,6121,6007,3967,1663,37], 75, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [12241,8191,6007,3967,1663,37], 76, 12241⟩]
    (all_cons_true s1952 rfl) (by decide +kernel)

theorem s1964 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [16381,991,191,47,37,13], 55, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,16381,991,191,47,37,13], 72, 131071⟩]
    (all_cons_true s1963 rfl) (by decide +kernel)

theorem s1971 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [776221,524287,131071,126943,1531,823,37], 107, 776221⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [3135487,776221,524287,131071,126943,823,37], 118, 3135487⟩]
    (all_cons_true s1970 rfl) (by decide +kernel)

theorem s1982 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [388111,195967,131071,3967,823,37], 89, 388111⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,388111,195967,131071,3967,823,37], 108, 524287⟩]
    (all_cons_true s1981 rfl) (by decide +kernel)

theorem s1993 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [8191,7873,1531,823,191,37], 68, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [62983,8191,1531,823,191,37], 71, 62983⟩, ⟨0, [48991,8191,7873,823,191,37], 73, 48991⟩, ⟨0, [131071,8191,7873,1531,823,191,37], 85, 131071⟩]
    (all_cons_true s1988 (all_cons_true s1990 (all_cons_true s1992 rfl))) (by decide +kernel)

theorem s1997 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [8191,1531,823,191,127,37,31], 67, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [9397,8191,1531,823,191,31], 68, 9397⟩]
    (all_cons_true s1996 rfl) (by decide +kernel)

theorem s2002 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [524287,487741,388111,131071,48991,16381,7927], 125, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4194271,524287,487741,388111,48991,16381,7927], 130, 4194271⟩]
    (all_cons_true s2001 rfl) (by decide +kernel)

theorem s2011 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [48991,15241,8191,7927,191,127], 79, 48991⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,48991,15241,8191,7927,191,127], 96, 131071⟩]
    (all_cons_true s2010 rfl) (by decide +kernel)

theorem s2019 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [3061,991,191,127,103,37], 57, 3061⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,3061,991,191,127,103,37], 70, 8191⟩]
    (all_cons_true s2018 rfl) (by decide +kernel)

theorem s2022 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [8191,7927,1531,191,127,103,37], 72, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [9397,8191,7927,1531,191,103], 73, 9397⟩]
    (all_cons_true s2021 rfl) (by decide +kernel)

theorem s2028 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [3061,191,127,103,37,31], 52, 3061⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [3967,3061,191,127,103,37], 59, 3967⟩]
    (all_cons_true s2027 rfl) (by decide +kernel)

theorem s2033 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [8191,7927,823,443,191,127], 68, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,8191,7927,823,443,191,127], 85, 131071⟩]
    (all_cons_true s2032 rfl) (by decide +kernel)

theorem s2047 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [524287,524221,190753,131071,9661,1663,61], 113, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1048573,524221,190753,131071,9661,1663,61], 114, 1048573⟩, ⟨1, [1178641,524287,524221,190753,131071,1663], 114, 1178641⟩]
    (all_cons_true s2045 (all_cons_true s2046 rfl)) (by decide +kernel)

theorem s2054 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [196583,190753,131071,9661,1663,61], 91, 196583⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,196583,190753,131071,9661,1663,61], 110, 524287⟩]
    (all_cons_true s2053 rfl) (by decide +kernel)

theorem s2060 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [524287,524221,195071,131071,9661,1663,751,61], 121, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,524221,195071,131071,9661,1663,751,61], 122, 1048573⟩, ⟨0, [1178641,524287,524221,195071,131071,1663,751], 122, 1178641⟩]
    (all_cons_true s2058 (all_cons_true s2059 rfl)) (by decide +kernel)

theorem s2064 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [499711,262111,195071,131071,9661,1663,751], 114, 499711⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,499711,262111,195071,131071,9661,1663,751], 133, 524287⟩]
    (all_cons_true s2063 rfl) (by decide +kernel)

theorem s2069 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [524221,499711,288383,131071,9661,1663,127], 113, 524221⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,524221,499711,288383,131071,9661,1663,127], 132, 524287⟩]
    (all_cons_true s2068 rfl) (by decide +kernel)

theorem s2079 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [33554167,7419583,6152191,1048447,524287,499711,1663,127], 155, 33554167⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [63963007,33554167,7419583,6152191,1048447,524287,1663,127], 162, 63963007⟩]
    (all_cons_true s2078 rfl) (by decide +kernel)

theorem s2092 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [7419583,6152191,4194271,1048573,499711,8191,1663,127], 146, 7419583⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [33554167,7419583,6152191,1048573,499711,8191,1663,127], 149, 33554167⟩, ⟨0, [49217527,7419583,4194271,1048573,499711,8191,1663,127], 149, 49217527⟩]
    (all_cons_true s2090 (all_cons_true s2091 rfl)) (by decide +kernel)

theorem s2101 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [1689607,1048573,1048447,131071,115931,751,61], 119, 1689607⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [2096893,1689607,1048573,131071,115931,751,61], 120, 2096893⟩]
    (all_cons_true s2100 rfl) (by decide +kernel)

theorem s2112 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [524287,131071,91621,9661,8191,1663,127], 107, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1048447,524287,131071,91621,9661,1663,127], 114, 1048447⟩, ⟨1, [1048573,131071,91621,9661,8191,1663,127], 108, 1048573⟩]
    (all_cons_true s2109 (all_cons_true s2111 rfl)) (by decide +kernel)

theorem s2120 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [79823,9661,8191,751,127,61], 74, 79823⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,79823,9661,8191,751,127,61], 91, 131071⟩]
    (all_cons_true s2119 rfl) (by decide +kernel)

theorem s2128 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [576703,524287,499711,131071,8191,4831,1663,127], 126, 576703⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,576703,499711,131071,8191,4831,1663,127], 127, 1048573⟩, ⟨0, [1048447,576703,524287,499711,131071,4831,1663,127], 133, 1048447⟩]
    (all_cons_true s2125 (all_cons_true s2127 rfl)) (by decide +kernel)

theorem s2131 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [1048573,1048447,499711,131071,9011,4831,1663,127], 128, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [2096893,1048573,499711,131071,9011,4831,1663,127], 129, 2096893⟩]
    (all_cons_true s2130 rfl) (by decide +kernel)

theorem s2138 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [262111,131071,9011,4831,1663,127,61], 93, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,262111,131071,9011,4831,1663,127,61], 112, 524287⟩, ⟨0, [524221,131071,9011,4831,1663,127,61], 94, 524221⟩]
    (all_cons_true s2136 (all_cons_true s2137 rfl)) (by decide +kernel)

theorem s2141 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [1048447,576703,524287,131071,4831,1663,127,61], 120, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,1048447,576703,131071,4831,1663,127,61], 121, 1048573⟩]
    (all_cons_true s2140 rfl) (by decide +kernel)

theorem s2148 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [154591,9011,8191,1663,127,61], 76, 154591⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [262111,154591,9011,1663,127,61], 81, 262111⟩, ⟨0, [499711,154591,9011,8191,1663,127], 89, 499711⟩]
    (all_cons_true s2146 (all_cons_true s2147 rfl)) (by decide +kernel)

theorem s2152 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [16381,4831,1663,751,127,61], 70, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [31231,16381,4831,1663,751,127], 79, 31231⟩]
    (all_cons_true s2151 rfl) (by decide +kernel)

theorem s2156 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [54493183,1048573,786271,131071,31231,4831,751,127], 135, 54493183⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [67108351,54493183,1048573,786271,31231,4831,751,127], 144, 67108351⟩]
    (all_cons_true s2155 rfl) (by decide +kernel)

theorem s2167 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [131071,15493,6007,4831,1663], 77, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [154591,131071,15493,6007,1663], 82, 154591⟩]
    (all_cons_true s2166 rfl) (by decide +kernel)

theorem s2175 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [1048447,524287,6143,6007,1663,151,127,61], 104, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16777183,1048447,6143,6007,1663,151,127,61], 109, 16777183⟩, ⟨0, [25161727,1048447,524287,6007,1663,151,127,61], 116, 25161727⟩, ⟨0, [31981567,1048447,524287,6143,6007,1663,151,127], 123, 31981567⟩]
    (all_cons_true s2172 (all_cons_true s2173 (all_cons_true s2174 rfl))) (by decide +kernel)

theorem s2190 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [499711,131071,6007,3623,1663,127], 87, 499711⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,499711,131071,6007,3623,1663,127], 106, 524287⟩]
    (all_cons_true s2189 rfl) (by decide +kernel)

theorem s2195 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [31231,8191,3623,1663,751,127], 76, 31231⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,31231,8191,3623,1663,751,127], 93, 131071⟩]
    (all_cons_true s2194 rfl) (by decide +kernel)

theorem s2202 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [109051903,6152191,1048573,1048447,154591,24571,1951,127], 148, 109051903⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [2147483647,109051903,6152191,1048573,1048447,154591,24571,1951,127], 179, 2147483647⟩, ⟨0, [4091543551,109051903,6152191,1048573,1048447,154591,24571,127], 169, 4091543551⟩]
    (all_cons_true s2200 (all_cons_true s2201 rfl)) (by decide +kernel)

theorem s2218 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [3995647,524287,131071,24571,8191,4831,751,127,13], 127, 3995647⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4194271,3995647,524287,24571,8191,4831,751,127,13], 132, 4194271⟩]
    (all_cons_true s2217 rfl) (by decide +kernel)

theorem s2224 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [786271,131071,8191,4831,1951,751,127,13], 102, 786271⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,786271,131071,4831,1951,751,127,13], 109, 1048447⟩]
    (all_cons_true s2223 rfl) (by decide +kernel)

theorem s2235 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [1236727,524287,524221,249727,131071,48767,6007,13], 134, 1236727⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [2473453,524287,524221,249727,131071,48767,6007,13], 135, 2473453⟩]
    (all_cons_true s2234 rfl) (by decide +kernel)

theorem s2246 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [154591,131071,39623,8191,6007,1951], 95, 154591⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [262111,154591,131071,39623,6007,1951], 100, 262111⟩, ⟨0, [524287,154591,131071,39623,8191,6007,1951], 114, 524287⟩]
    (all_cons_true s2244 (all_cons_true s2245 rfl)) (by decide +kernel)

end SevenSegments
