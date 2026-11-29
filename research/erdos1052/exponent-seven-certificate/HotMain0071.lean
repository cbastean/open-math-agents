import HotMain0015
import HotMain0017
import HotMain0018
import HotMain0036
import HotMain0038
import HotMain0050
import HotMain0051
import HotMain0059
import HotMain0065
import HotMain0066
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s1734 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [2096893,1685503,786271,524287,131071,61,37], 119, 2096893⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [4194271,2096893,1685503,786271,524287,61,37], 124, 4194271⟩, ⟨0, [3145721,2096893,1685503,786271,131071,61,37], 120, 3145721⟩]
    (all_cons_true s1732 (all_cons_true s1733 rfl)) (by decide +kernel)

theorem s1754 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [1948861,1048447,524287,131071,24571,61], 108, 1948861⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [2096893,1948861,524287,131071,24571,61], 109, 2096893⟩, ⟨1, [3897721,1048447,524287,131071,24571,61], 109, 3897721⟩]
    (all_cons_true s1752 (all_cons_true s1753 rfl)) (by decide +kernel)

theorem s1782 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [499711,131071,24571,8191,823,37], 89, 499711⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,499711,131071,24571,8191,823,37], 108, 524287⟩, ⟨1, [786271,499711,131071,8191,823,37], 94, 786271⟩, ⟨1, [974431,499711,131071,24571,8191], 94, 974431⟩]
    (all_cons_true s1778 (all_cons_true s1780 (all_cons_true s1781 rfl))) (by decide +kernel)

theorem s1824 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [524287,315967,131071,8191,61,37], 89, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1048447,524287,315967,131071,61,37], 96, 1048447⟩]
    (all_cons_true s1823 rfl) (by decide +kernel)

theorem s1855 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨1, [3547,103,61], 35, 3547⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [8191,3547,103,61], 48, 8191⟩]
    (all_cons_true s1854 rfl) (by decide +kernel)

theorem s1866 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [16381,4943,887,61], 51, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [56767,16381,4943,61], 57, 56767⟩]
    (all_cons_true s1865 rfl) (by decide +kernel)

theorem s1883 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [1531,487,191,37,13], 45, 1531⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [3061,487,191,37,13], 46, 3061⟩]
    (all_cons_true s1882 rfl) (by decide +kernel)

theorem s1895 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [524287,391711,131071,61561,8191,991,751], 112, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [783421,524287,131071,61561,8191,991,751], 113, 783421⟩, ⟨0, [1048447,524287,391711,131071,61561,991,751], 119, 1048447⟩]
    (all_cons_true s1889 (all_cons_true s1894 rfl)) (by decide +kernel)

theorem s1902 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [262111,131071,61561,12241,991,751], 93, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,262111,131071,61561,12241,991,751], 112, 524287⟩]
    (all_cons_true s1901 rfl) (by decide +kernel)

theorem s1918 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [24481,15391,8191,991,751], 70, 24481⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [123127,24481,8191,991,751], 73, 123127⟩]
    (all_cons_true s1917 rfl) (by decide +kernel)

theorem s1928 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [8191,7927,6121,751,37,13], 66, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [15391,8191,7927,6121,751], 71, 15391⟩]
    (all_cons_true s1927 rfl) (by decide +kernel)

theorem s1948 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [16381,7933,6121,6007,1663,37], 77, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,16381,7933,6121,6007,1663,37], 94, 131071⟩]
    (all_cons_true s1947 rfl) (by decide +kernel)

theorem s1967 : ShapeChecker.valid (HotList128.window) (fun _ => true) 33 ⟨0, [191,47,37,31,13], 36, 191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [991,191,47,37,13], 41, 991⟩]
    (all_cons_true s1966 rfl) (by decide +kernel)

theorem s1978 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [131071,126943,1531,823,191,127,37], 83, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [388111,131071,126943,1531,823,37], 87, 388111⟩]
    (all_cons_true s1977 rfl) (by decide +kernel)

theorem s2005 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [243871,131071,48991,16381,7927,191,127], 101, 243871⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [388111,243871,131071,48991,16381,7927], 105, 388111⟩]
    (all_cons_true s2004 rfl) (by decide +kernel)

theorem s2036 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [823,443,191,127,31], 47, 823⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [991,823,443,191,127], 52, 991⟩]
    (all_cons_true s2035 rfl) (by decide +kernel)

theorem s2056 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [190753,131071,9661,8191,1663,61], 88, 190753⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [262111,190753,131071,9661,1663,61], 93, 262111⟩, ⟨0, [196583,190753,131071,9661,1663,61], 91, 196583⟩, ⟨1, [499711,190753,131071,9661,8191,1663], 101, 499711⟩]
    (all_cons_true s2051 (all_cons_true s2054 (all_cons_true s2055 rfl))) (by decide +kernel)

theorem s2066 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [195071,131071,9661,8191,1663,751,61], 96, 195071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [262111,195071,131071,9661,1663,751,61], 101, 262111⟩]
    (all_cons_true s2065 rfl) (by decide +kernel)

theorem s2074 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [262111,131071,9661,1663,751,127,61], 92, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [288383,262111,131071,9661,1663,127,61], 99, 288383⟩, ⟨1, [499711,262111,131071,9661,1663,751,127], 105, 499711⟩]
    (all_cons_true s2072 (all_cons_true s2073 rfl)) (by decide +kernel)

theorem s2082 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [4194271,1048447,524287,499711,115931,1663,751,127], 133, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6152191,4194271,1048447,524287,499711,115931,1663,127], 146, 6152191⟩]
    (all_cons_true s2081 rfl) (by decide +kernel)

theorem s2096 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [1048573,499711,131071,115931,8191,1663,751,127], 122, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4194271,1048573,499711,115931,8191,1663,751,127], 127, 4194271⟩, ⟨0, [3405823,1048573,499711,131071,115931,8191,751,127], 133, 3405823⟩]
    (all_cons_true s2094 (all_cons_true s2095 rfl)) (by decide +kernel)

theorem s2105 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [524287,131071,115931,8191,1663,751,127,61], 108, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,524287,131071,115931,1663,751,127,61], 115, 1048447⟩]
    (all_cons_true s2104 rfl) (by decide +kernel)

theorem s2134 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [499711,131071,9011,8191,4831,1663,127], 101, 499711⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,499711,131071,9011,8191,4831,1663,127], 120, 524287⟩]
    (all_cons_true s2133 rfl) (by decide +kernel)

theorem s2159 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [524287,131071,31231,24571,4831,1663,751,127], 114, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [786271,524287,131071,31231,4831,1663,751,127], 119, 786271⟩]
    (all_cons_true s2158 rfl) (by decide +kernel)

theorem s2186 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [6143,6007,1663,151,127,61], 65, 6143⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,6143,6007,1663,151,127,61], 78, 8191⟩]
    (all_cons_true s2185 rfl) (by decide +kernel)

theorem s2197 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [3623,1663,751,127,61], 54, 3623⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6007,3623,1663,127,61], 57, 6007⟩, ⟨0, [8191,3623,1663,751,127,61], 67, 8191⟩]
    (all_cons_true s2192 (all_cons_true s2196 rfl)) (by decide +kernel)

theorem s2210 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [1048447,524287,154591,24571,1951,751,127,13], 111, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,1048447,154591,24571,1951,751,127,13], 112, 1048573⟩, ⟨0, [1236727,1048447,524287,24571,1951,751,127,13], 114, 1236727⟩]
    (all_cons_true s2208 (all_cons_true s2209 rfl)) (by decide +kernel)

theorem s2238 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [262111,249727,154591,131071,48767,6007,13], 111, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524221,249727,154591,131071,48767,6007,13], 112, 524221⟩]
    (all_cons_true s2237 rfl) (by decide +kernel)

theorem s2278 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [499423,131071,26407,8191,751,151], 91, 499423⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,499423,131071,26407,8191,751,151], 110, 524287⟩]
    (all_cons_true s2277 rfl) (by decide +kernel)

theorem s2301 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [131071,16381,15607,3623,751,127,13], 86, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [231871,131071,16381,15607,751,127,13], 92, 231871⟩, ⟨0, [190753,131071,16381,15607,3623,13], 87, 190753⟩]
    (all_cons_true s2298 (all_cons_true s2300 rfl)) (by decide +kernel)

theorem s2321 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [131071,26407,24571,8191,6007,4831,61], 99, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [262111,131071,26407,24571,6007,4831,61], 104, 262111⟩, ⟨0, [154591,131071,26407,24571,8191,6007,61], 104, 154591⟩]
    (all_cons_true s2317 (all_cons_true s2320 rfl)) (by decide +kernel)

theorem s2344 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [499711,131071,115903,52813,8191,751], 100, 499711⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,499711,131071,115903,52813,8191,751], 119, 524287⟩]
    (all_cons_true s2343 rfl) (by decide +kernel)

theorem s2358 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [7243,6007,127,61,13], 51, 7243⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,7243,6007,127,61,13], 64, 8191⟩]
    (all_cons_true s2357 rfl) (by decide +kernel)

theorem s2366 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [8191,4831,1523,751,61,13], 64, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16381,4831,1523,751,61,13], 65, 16381⟩]
    (all_cons_true s2365 rfl) (by decide +kernel)

theorem s2377 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [2927,751,151,127,13], 48, 2927⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [3301,2927,751,151], 49, 3301⟩]
    (all_cons_true s2376 rfl) (by decide +kernel)

theorem s2402 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [6143,487,151,127,47,13], 54, 6143⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,6143,487,151,127,47,13], 67, 8191⟩]
    (all_cons_true s2401 rfl) (by decide +kernel)

theorem s2434 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [131071,15583,8191,7247,127,47,13], 82, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,131071,15583,8191,7247,127,47,13], 101, 524287⟩, ⟨0, [463807,131071,15583,8191,127,47,13], 88, 463807⟩]
    (all_cons_true s2428 (all_cons_true s2433 rfl)) (by decide +kernel)

theorem s2463 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [18013,9661,8191,127,61,13], 66, 18013⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,18013,9661,8191,127,61,13], 83, 131071⟩, ⟨0, [144103,9661,8191,127,61,13], 69, 144103⟩]
    (all_cons_true s2459 (all_cons_true s2462 rfl)) (by decide +kernel)

theorem s2479 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [1663,563,151,127,61], 49, 1663⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,1663,563,151,127,61], 66, 131071⟩]
    (all_cons_true s2478 rfl) (by decide +kernel)

theorem s2485 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [8191,3301,563,151,61], 56, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [9007,8191,3301,151,61], 60, 9007⟩]
    (all_cons_true s2484 rfl) (by decide +kernel)

end SevenSegments
