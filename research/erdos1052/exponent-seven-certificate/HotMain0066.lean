import HotMain0017
import HotMain0018
import HotMain0019
import HotMain0020
import HotMain0038
import HotMain0039
import HotMain0050
import HotMain0051
import HotMain0059
import HotMain0060
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s1947 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [131071,16381,7933,6121,6007,1663,37], 94, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,131071,16381,7933,6121,6007,1663,37], 113, 524287⟩]
    (all_cons_true s1946 rfl) (by decide +kernel)

theorem s1966 : ShapeChecker.valid (HotList128.window) (fun _ => true) 32 ⟨0, [991,191,47,37,13], 41, 991⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,991,191,47,37,13], 54, 8191⟩]
    (all_cons_true s1965 rfl) (by decide +kernel)

theorem s1977 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [388111,131071,126943,1531,823,37], 87, 388111⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,388111,131071,126943,1531,823,37], 106, 524287⟩, ⟨0, [776221,131071,126943,1531,823,37], 88, 776221⟩]
    (all_cons_true s1975 (all_cons_true s1976 rfl)) (by decide +kernel)

theorem s1984 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [131071,3967,1531,823,191,127,37], 78, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [195967,131071,3967,823,191,127,37], 85, 195967⟩]
    (all_cons_true s1983 rfl) (by decide +kernel)

theorem s2004 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [388111,243871,131071,48991,16381,7927], 105, 388111⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [487741,388111,131071,48991,16381,7927], 106, 487741⟩]
    (all_cons_true s2003 rfl) (by decide +kernel)

theorem s2035 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [991,823,443,191,127], 52, 991⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [7927,823,443,191,127], 55, 7927⟩]
    (all_cons_true s2034 rfl) (by decide +kernel)

theorem s2051 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [262111,190753,131071,9661,1663,61], 93, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524221,190753,131071,9661,1663,61], 94, 524221⟩, ⟨1, [499711,262111,190753,131071,9661,1663], 106, 499711⟩, ⟨1, [524287,262111,190753,131071,9661,1663,61], 112, 524287⟩]
    (all_cons_true s2048 (all_cons_true s2049 (all_cons_true s2050 rfl))) (by decide +kernel)

theorem s2065 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [262111,195071,131071,9661,1663,751,61], 101, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524221,195071,131071,9661,1663,751,61], 102, 524221⟩, ⟨0, [499711,262111,195071,131071,9661,1663,751], 114, 499711⟩]
    (all_cons_true s2061 (all_cons_true s2064 rfl)) (by decide +kernel)

theorem s2072 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [288383,262111,131071,9661,1663,127,61], 99, 288383⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [499711,288383,262111,131071,9661,1663,127], 112, 499711⟩, ⟨0, [524221,288383,131071,9661,1663,127,61], 100, 524221⟩]
    (all_cons_true s2070 (all_cons_true s2071 rfl)) (by decide +kernel)

theorem s2081 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [6152191,4194271,1048447,524287,499711,115931,1663,127], 146, 6152191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [7419583,6152191,4194271,1048447,524287,499711,1663,127], 152, 7419583⟩]
    (all_cons_true s2080 rfl) (by decide +kernel)

theorem s2094 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [4194271,1048573,499711,115931,8191,1663,751,127], 127, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6152191,4194271,1048573,499711,115931,8191,1663,127], 140, 6152191⟩]
    (all_cons_true s2093 rfl) (by decide +kernel)

theorem s2104 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [1048447,524287,131071,115931,1663,751,127,61], 115, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,1048447,131071,115931,1663,751,127,61], 116, 1048573⟩]
    (all_cons_true s2103 rfl) (by decide +kernel)

theorem s2117 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [91621,9661,8191,1663,127], 71, 91621⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [131071,91621,9661,8191,1663,127], 88, 131071⟩, ⟨1, [262111,91621,9661,1663,127], 76, 262111⟩, ⟨1, [524287,91621,9661,8191,1663,127], 90, 524287⟩]
    (all_cons_true s2114 (all_cons_true s2115 (all_cons_true s2116 rfl))) (by decide +kernel)

theorem s2133 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [524287,499711,131071,9011,8191,4831,1663,127], 120, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [576703,524287,499711,131071,8191,4831,1663,127], 126, 576703⟩, ⟨0, [1048447,524287,499711,131071,9011,4831,1663,127], 127, 1048447⟩]
    (all_cons_true s2128 (all_cons_true s2132 rfl)) (by decide +kernel)

theorem s2143 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [524287,131071,9011,8191,4831,1663,127,61], 107, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [576703,524287,131071,8191,4831,1663,127,61], 113, 576703⟩]
    (all_cons_true s2142 rfl) (by decide +kernel)

theorem s2158 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [786271,524287,131071,31231,4831,1663,751,127], 119, 786271⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,786271,131071,31231,4831,1663,751,127], 120, 1048573⟩]
    (all_cons_true s2157 rfl) (by decide +kernel)

theorem s2169 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [6007,4831,1663,127,61], 59, 6007⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [15493,6007,4831,1663], 60, 15493⟩]
    (all_cons_true s2168 rfl) (by decide +kernel)

theorem s2185 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [8191,6143,6007,1663,151,127,61], 78, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,8191,6143,6007,1663,151,127,61], 97, 524287⟩]
    (all_cons_true s2184 rfl) (by decide +kernel)

theorem s2192 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [6007,3623,1663,127,61], 57, 6007⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,6007,3623,1663,127,61], 74, 131071⟩]
    (all_cons_true s2191 rfl) (by decide +kernel)

theorem s2208 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [1048573,1048447,154591,24571,1951,751,127,13], 112, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6152191,1048573,1048447,154591,24571,1951,127,13], 125, 6152191⟩, ⟨0, [6241033,1048573,1048447,154591,1951,751,13], 113, 6241033⟩]
    (all_cons_true s2205 (all_cons_true s2207 rfl)) (by decide +kernel)

theorem s2225 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [131071,24571,8191,4831,1951,751,127,13], 97, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,131071,24571,8191,4831,1951,751,127,13], 116, 524287⟩, ⟨0, [786271,131071,8191,4831,1951,751,127,13], 102, 786271⟩]
    (all_cons_true s2220 (all_cons_true s2224 rfl)) (by decide +kernel)

theorem s2237 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [524221,249727,154591,131071,48767,6007,13], 112, 524221⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,524221,249727,154591,131071,48767,6007,13], 131, 524287⟩]
    (all_cons_true s2236 rfl) (by decide +kernel)

theorem s2248 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [39623,8191,6007,4831,1951], 73, 39623⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,39623,8191,6007,4831,1951], 90, 131071⟩]
    (all_cons_true s2247 rfl) (by decide +kernel)

theorem s2277 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [524287,499423,131071,26407,8191,751,151], 110, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [633767,524287,499423,131071,8191,751,151], 113, 633767⟩]
    (all_cons_true s2276 rfl) (by decide +kernel)

theorem s2298 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [231871,131071,16381,15607,751,127,13], 92, 231871⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [405781,231871,131071,16381,751,127], 93, 405781⟩]
    (all_cons_true s2297 rfl) (by decide +kernel)

theorem s2317 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [262111,131071,26407,24571,6007,4831,61], 104, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524221,131071,26407,24571,6007,4831,61], 105, 524221⟩, ⟨0, [524287,262111,131071,26407,24571,6007,4831,61], 123, 524287⟩]
    (all_cons_true s2314 (all_cons_true s2316 rfl)) (by decide +kernel)

theorem s2343 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [524287,499711,131071,115903,52813,8191,751], 119, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,524287,499711,131071,115903,52813,751], 126, 1048447⟩, ⟨0, [1048573,499711,131071,115903,52813,8191,751], 120, 1048573⟩]
    (all_cons_true s2341 (all_cons_true s2342 rfl)) (by decide +kernel)

theorem s2357 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [8191,7243,6007,127,61,13], 64, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [15493,8191,7243,6007,13], 65, 15493⟩, ⟨0, [16381,7243,6007,127,61,13], 65, 16381⟩]
    (all_cons_true s2352 (all_cons_true s2356 rfl)) (by decide +kernel)

theorem s2365 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [16381,4831,1523,751,61,13], 65, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [154591,16381,1523,751,61,13], 70, 154591⟩]
    (all_cons_true s2364 rfl) (by decide +kernel)

theorem s2376 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [3301,2927,751,151], 49, 3301⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4831,3301,2927,751], 54, 4831⟩]
    (all_cons_true s2375 rfl) (by decide +kernel)

theorem s2401 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [8191,6143,487,151,127,47,13], 67, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [24571,8191,487,151,127,47,13], 69, 24571⟩, ⟨0, [28387,8191,6143,487,127,13], 69, 28387⟩, ⟨0, [50647,8191,6143,151,127,47], 70, 50647⟩]
    (all_cons_true s2390 (all_cons_true s2396 (all_cons_true s2400 rfl))) (by decide +kernel)

theorem s2422 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨1, [4831,487,127,47,13], 48, 4831⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [8191,4831,487,127,47,13], 61, 8191⟩, ⟨1, [9661,487,127,47,13], 49, 9661⟩, ⟨1, [15583,4831,127,47,13], 53, 15583⟩]
    (all_cons_true s2414 (all_cons_true s2418 (all_cons_true s2421 rfl))) (by decide +kernel)

theorem s2428 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [524287,131071,15583,8191,7247,127,47,13], 101, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,524287,131071,15583,7247,127,47,13], 108, 1048447⟩, ⟨0, [1048573,131071,15583,8191,7247,127,47,13], 102, 1048573⟩]
    (all_cons_true s2426 (all_cons_true s2427 rfl)) (by decide +kernel)

theorem s2433 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [463807,131071,15583,8191,127,47,13], 88, 463807⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1994623,463807,131071,8191,127,47,13], 95, 1994623⟩]
    (all_cons_true s2432 rfl) (by decide +kernel)

theorem s2459 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [131071,18013,9661,8191,127,61,13], 83, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,131071,18013,9661,8191,127,61,13], 102, 524287⟩]
    (all_cons_true s2458 rfl) (by decide +kernel)

theorem s2478 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [131071,1663,563,151,127,61], 66, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,131071,1663,563,151,127,61], 85, 524287⟩]
    (all_cons_true s2477 rfl) (by decide +kernel)

theorem s2484 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [9007,8191,3301,151,61], 60, 9007⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [18013,8191,3301,151,61], 61, 18013⟩]
    (all_cons_true s2483 rfl) (by decide +kernel)

theorem s2504 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [9661,8191,6091,1951,1663,47], 75, 9661⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,9661,8191,6091,1951,1663,47], 92, 131071⟩]
    (all_cons_true s2503 rfl) (by decide +kernel)

theorem s2526 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [1048447,524287,388111,131071,19423,1663,751,61], 124, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6152191,1048447,524287,388111,131071,19423,1663,61], 137, 6152191⟩, ⟨0, [4194271,1048447,524287,388111,19423,1663,751,61], 129, 4194271⟩, ⟨0, [7995391,1048447,524287,388111,131071,19423,1663,751], 141, 7995391⟩]
    (all_cons_true s2518 (all_cons_true s2522 (all_cons_true s2525 rfl))) (by decide +kernel)

theorem s2536 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [1048573,388111,131071,19423,8191,1663,751,61], 118, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4194271,1048573,388111,19423,8191,1663,751,61], 123, 4194271⟩, ⟨0, [6152191,1048573,388111,131071,19423,8191,1663,61], 131, 6152191⟩]
    (all_cons_true s2533 (all_cons_true s2535 rfl)) (by decide +kernel)

end SevenSegments
