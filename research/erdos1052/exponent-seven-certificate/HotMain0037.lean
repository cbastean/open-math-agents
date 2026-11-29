import HotMain0016
import HotMain0017
import HotMain0018
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s1891 : ShapeChecker.valid (HotList128.window) (fun _ => true) 16 ⟨0, [2096893,2029567,1048573,391711,131071,61561,751], 132, 2096893⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [64946143,2096893,1048573,391711,131071,61561,751], 137, 64946143⟩]
    (all_cons_true s1890 rfl) (by decide +kernel)

theorem s1898 : ShapeChecker.valid (HotList128.window) (fun _ => true) 17 ⟨0, [6152191,2029567,1048573,262111,131071,61561,12241], 137, 6152191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [67108351,6152191,2029567,1048573,262111,61561,12241], 146, 67108351⟩]
    (all_cons_true s1897 rfl) (by decide +kernel)

theorem s1906 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [391711,123121,8191,991,751], 77, 391711⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,391711,123121,8191,991,751], 96, 524287⟩]
    (all_cons_true s1905 rfl) (by decide +kernel)

theorem s1914 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [524287,262111,131071,123127,24481,991,751], 114, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,262111,131071,123127,24481,991,751], 115, 1048573⟩]
    (all_cons_true s1913 rfl) (by decide +kernel)

theorem s1924 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [524287,131071,123127,8191,7927,6121,751], 110, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,524287,131071,123127,7927,6121,751], 117, 1048447⟩, ⟨0, [783487,524287,131071,123127,8191,7927,751], 117, 783487⟩]
    (all_cons_true s1922 (all_cons_true s1923 rfl)) (by decide +kernel)

theorem s1930 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [15391,12241,7927,751], 59, 15391⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [30781,12241,7927,751], 60, 30781⟩]
    (all_cons_true s1929 rfl) (by decide +kernel)

theorem s1935 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [12241,6007,991,37,13], 54, 12241⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [15391,12241,6007,991], 59, 15391⟩]
    (all_cons_true s1934 rfl) (by decide +kernel)

theorem s1942 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [1048573,1015423,131071,16381,6121,6007,1663,37], 121, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1778071,1048573,1015423,131071,16381,6121,1663], 124, 1778071⟩]
    (all_cons_true s1941 rfl) (by decide +kernel)

theorem s1945 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [783487,524287,131071,16381,7933,6007,1663,37], 120, 783487⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1015423,783487,524287,131071,16381,6007,1663,37], 127, 1015423⟩]
    (all_cons_true s1944 rfl) (by decide +kernel)

theorem s1952 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [12241,8191,6007,3967,1663,37], 76, 12241⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16381,12241,6007,3967,1663,37], 77, 16381⟩]
    (all_cons_true s1951 rfl) (by decide +kernel)

theorem s1963 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [131071,16381,991,191,47,37,13], 72, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [2029567,131071,16381,191,47,37,13], 83, 2029567⟩]
    (all_cons_true s1962 rfl) (by decide +kernel)

theorem s1970 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [3135487,776221,524287,131071,126943,823,37], 118, 3135487⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16777183,3135487,776221,131071,126943,823,37], 123, 16777183⟩]
    (all_cons_true s1969 rfl) (by decide +kernel)

theorem s1973 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [974431,524287,388111,131071,126943,1531], 111, 974431⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1948861,524287,388111,131071,126943,1531], 112, 1948861⟩]
    (all_cons_true s1972 rfl) (by decide +kernel)

theorem s1981 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [524287,388111,195967,131071,3967,823,37], 108, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [776221,524287,195967,131071,3967,823,37], 109, 776221⟩]
    (all_cons_true s1980 rfl) (by decide +kernel)

theorem s1988 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [62983,8191,1531,823,191,37], 71, 62983⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [262111,62983,1531,823,191,37], 76, 262111⟩, ⟨0, [131071,62983,8191,1531,823,191,37], 88, 131071⟩]
    (all_cons_true s1986 (all_cons_true s1987 rfl)) (by decide +kernel)

theorem s1990 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [48991,8191,7873,823,191,37], 73, 48991⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,48991,8191,7873,823,191,37], 92, 524287⟩]
    (all_cons_true s1989 rfl) (by decide +kernel)

theorem s1992 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [131071,8191,7873,1531,823,191,37], 85, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [195967,131071,8191,7873,823,191,37], 92, 195967⟩]
    (all_cons_true s1991 rfl) (by decide +kernel)

theorem s1996 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [9397,8191,1531,823,191,31], 68, 9397⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [48991,9397,8191,823,191,31], 73, 48991⟩]
    (all_cons_true s1995 rfl) (by decide +kernel)

theorem s2001 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [4194271,524287,487741,388111,48991,16381,7927], 130, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [25083391,4194271,524287,487741,388111,16381,7927], 139, 25083391⟩]
    (all_cons_true s2000 rfl) (by decide +kernel)

theorem s2010 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [131071,48991,15241,8191,7927,191,127], 96, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [388111,131071,48991,15241,8191,7927], 100, 388111⟩]
    (all_cons_true s2009 rfl) (by decide +kernel)

theorem s2018 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [8191,3061,991,191,127,103,37], 70, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [37591,8191,3061,991,191,103], 73, 37591⟩, ⟨0, [131071,8191,3061,991,191,127,103,37], 87, 131071⟩]
    (all_cons_true s2016 (all_cons_true s2017 rfl)) (by decide +kernel)

theorem s2021 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [9397,8191,7927,1531,191,103], 73, 9397⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16381,9397,7927,1531,191,103], 74, 16381⟩]
    (all_cons_true s2020 rfl) (by decide +kernel)

theorem s2027 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [3967,3061,191,127,103,37], 59, 3967⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6121,3967,191,127,103,37], 60, 6121⟩]
    (all_cons_true s2026 rfl) (by decide +kernel)

theorem s2032 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [131071,8191,7927,823,443,191,127], 85, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [262111,131071,7927,823,443,191,127], 90, 262111⟩]
    (all_cons_true s2031 rfl) (by decide +kernel)

theorem s2042 : ShapeChecker.valid (HotList128.window) (fun _ => true) 34 ⟨0, [71,37,31,13], 29, 71⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [103,71,37,31], 32, 103⟩]
    (all_cons_true s2041 rfl) (by decide +kernel)

theorem s2045 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨1, [1048573,524221,190753,131071,9661,1663,61], 114, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [7995391,1048573,524221,190753,131071,9661,1663], 131, 7995391⟩]
    (all_cons_true s2044 rfl) (by decide +kernel)

theorem s2053 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [524287,196583,190753,131071,9661,1663,61], 110, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,196583,190753,131071,9661,1663,61], 111, 1048573⟩]
    (all_cons_true s2052 rfl) (by decide +kernel)

theorem s2058 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [1048573,524221,195071,131071,9661,1663,751,61], 122, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6152191,1048573,524221,195071,131071,9661,1663,61], 135, 6152191⟩]
    (all_cons_true s2057 rfl) (by decide +kernel)

theorem s2063 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [524287,499711,262111,195071,131071,9661,1663,751], 133, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,499711,262111,195071,131071,9661,1663,751], 134, 1048573⟩]
    (all_cons_true s2062 rfl) (by decide +kernel)

theorem s2068 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [524287,524221,499711,288383,131071,9661,1663,127], 132, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,524221,499711,288383,131071,9661,1663,127], 133, 1048573⟩]
    (all_cons_true s2067 rfl) (by decide +kernel)

theorem s2078 : ShapeChecker.valid (HotList128.window) (fun _ => true) 17 ⟨0, [63963007,33554167,7419583,6152191,1048447,524287,1663,127], 162, 63963007⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [127926013,33554167,7419583,6152191,1048447,524287,1663,127], 163, 127926013⟩]
    (all_cons_true s2077 rfl) (by decide +kernel)

theorem s2084 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [3405823,1048447,524287,499711,131071,115931,751,127], 139, 3405823⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4194271,3405823,1048447,524287,499711,115931,751,127], 144, 4194271⟩]
    (all_cons_true s2083 rfl) (by decide +kernel)

theorem s2086 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [6152191,1048447,524287,499711,131071,115931,1663,127], 141, 6152191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [7419583,6152191,1048447,524287,499711,131071,1663,127], 147, 7419583⟩]
    (all_cons_true s2085 rfl) (by decide +kernel)

theorem s2090 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [33554167,7419583,6152191,1048573,499711,8191,1663,127], 149, 33554167⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [63963007,33554167,7419583,6152191,1048573,8191,1663,127], 156, 63963007⟩]
    (all_cons_true s2089 rfl) (by decide +kernel)

theorem s2100 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [2096893,1689607,1048573,131071,115931,751,61], 120, 2096893⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4194271,2096893,1689607,1048573,115931,751,61], 125, 4194271⟩]
    (all_cons_true s2099 rfl) (by decide +kernel)

theorem s2109 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [1048447,524287,131071,91621,9661,1663,127], 114, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [4194271,1048447,524287,91621,9661,1663,127], 119, 4194271⟩]
    (all_cons_true s2108 rfl) (by decide +kernel)

theorem s2111 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [1048573,131071,91621,9661,8191,1663,127], 108, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [4194271,1048573,91621,9661,8191,1663,127], 113, 4194271⟩]
    (all_cons_true s2110 rfl) (by decide +kernel)

theorem s2119 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [131071,79823,9661,8191,751,127,61], 91, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,131071,79823,9661,751,127,61], 98, 1048447⟩]
    (all_cons_true s2118 rfl) (by decide +kernel)

theorem s2125 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [1048573,576703,499711,131071,8191,4831,1663,127], 127, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [63963007,1048573,576703,131071,8191,4831,1663,127], 134, 63963007⟩]
    (all_cons_true s2124 rfl) (by decide +kernel)

theorem s2127 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [1048447,576703,524287,499711,131071,4831,1663,127], 133, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [63963007,1048447,576703,524287,131071,4831,1663,127], 140, 63963007⟩]
    (all_cons_true s2126 rfl) (by decide +kernel)

end SevenSegments
