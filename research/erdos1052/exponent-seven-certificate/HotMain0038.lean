import HotMain0018
import HotMain0019
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s2130 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [2096893,1048573,499711,131071,9011,4831,1663,127], 129, 2096893⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [3405823,2096893,1048573,499711,131071,9011,4831,127], 140, 3405823⟩]
    (all_cons_true s2129 rfl) (by decide +kernel)

theorem s2136 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [524287,262111,131071,9011,4831,1663,127,61], 112, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [3405823,524287,262111,131071,9011,4831,127,61], 123, 3405823⟩]
    (all_cons_true s2135 rfl) (by decide +kernel)

theorem s2140 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [1048573,1048447,576703,131071,4831,1663,127,61], 121, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [2096893,1048573,576703,131071,4831,1663,127,61], 122, 2096893⟩]
    (all_cons_true s2139 rfl) (by decide +kernel)

theorem s2146 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [262111,154591,9011,1663,127,61], 81, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,262111,154591,9011,1663,127,61], 100, 524287⟩]
    (all_cons_true s2145 rfl) (by decide +kernel)

theorem s2151 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [31231,16381,4831,1663,751,127], 79, 31231⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [48767,31231,16381,4831,1663,751], 86, 48767⟩]
    (all_cons_true s2150 rfl) (by decide +kernel)

theorem s2155 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [67108351,54493183,1048573,786271,31231,4831,751,127], 144, 67108351⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [536866807,54493183,1048573,786271,31231,4831,751,127], 147, 536866807⟩]
    (all_cons_true s2154 rfl) (by decide +kernel)

theorem s2166 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [154591,131071,15493,6007,1663], 82, 154591⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,154591,131071,15493,6007,1663], 101, 524287⟩]
    (all_cons_true s2165 rfl) (by decide +kernel)

theorem s2172 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [16777183,1048447,6143,6007,1663,151,127,61], 109, 16777183⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [31981567,16777183,1048447,6143,6007,1663,151,127], 128, 31981567⟩]
    (all_cons_true s2171 rfl) (by decide +kernel)

theorem s2180 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [1048573,8191,6143,6007,1663,151,127,61], 98, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [25161727,1048573,8191,6007,1663,151,127,61], 110, 25161727⟩, ⟨0, [24412447,1048573,8191,6143,1663,151,61], 103, 24412447⟩, ⟨0, [23982271,1048573,8191,6007,1663,151,127], 104, 23982271⟩, ⟨0, [31981567,1048573,8191,6143,6007,1663,151,127], 117, 31981567⟩]
    (all_cons_true s2176 (all_cons_true s2177 (all_cons_true s2178 (all_cons_true s2179 rfl)))) (by decide +kernel)

theorem s2182 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [1572607,524287,8191,6007,1663,151,127,61], 105, 1572607⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4716031,1572607,524287,8191,6007,1663,127], 114, 4716031⟩]
    (all_cons_true s2181 rfl) (by decide +kernel)

theorem s2189 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [524287,499711,131071,6007,3623,1663,127], 106, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4194271,524287,499711,6007,3623,1663,127], 111, 4194271⟩]
    (all_cons_true s2188 rfl) (by decide +kernel)

theorem s2194 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [131071,31231,8191,3623,1663,751,127], 93, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [190753,131071,31231,8191,3623,1663], 94, 190753⟩]
    (all_cons_true s2193 rfl) (by decide +kernel)

theorem s2200 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [2147483647,109051903,6152191,1048573,1048447,154591,24571,1951,127], 179, 2147483647⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16366174207,2147483647,109051903,6152191,1048573,1048447,154591,24571,127], 202, 16366174207⟩]
    (all_cons_true s2199 rfl) (by decide +kernel)

theorem s2204 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [196870111,1048573,1048447,154591,24571,1951,127,13], 130, 196870111⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [255721471,196870111,1048573,1048447,154591,24571,127,13], 147, 255721471⟩]
    (all_cons_true s2203 rfl) (by decide +kernel)

theorem s2207 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [6241033,1048573,1048447,154591,1951,751,13], 113, 6241033⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [109051903,6241033,1048573,1048447,154591,1951,751], 136, 109051903⟩]
    (all_cons_true s2206 rfl) (by decide +kernel)

theorem s2217 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [4194271,3995647,524287,24571,8191,4831,751,127,13], 132, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6152191,4194271,3995647,524287,24571,8191,4831,127,13], 145, 6152191⟩]
    (all_cons_true s2216 rfl) (by decide +kernel)

theorem s2223 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [1048447,786271,131071,4831,1951,751,127,13], 109, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4194271,1048447,786271,4831,1951,751,127,13], 114, 4194271⟩, ⟨0, [3995647,1048447,786271,131071,4831,751,127,13], 120, 3995647⟩]
    (all_cons_true s2221 (all_cons_true s2222 rfl)) (by decide +kernel)

theorem s2231 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [9661,6143,1951,751,127,13], 66, 9661⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [15607,9661,6143,751,127,13], 69, 15607⟩]
    (all_cons_true s2230 rfl) (by decide +kernel)

theorem s2234 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [2473453,524287,524221,249727,131071,48767,6007,13], 135, 2473453⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [67108351,2473453,524287,524221,249727,48767,6007,13], 144, 67108351⟩]
    (all_cons_true s2233 rfl) (by decide +kernel)

theorem s2244 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [262111,154591,131071,39623,6007,1951], 100, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,262111,154591,131071,39623,6007,1951], 119, 524287⟩]
    (all_cons_true s2243 rfl) (by decide +kernel)

theorem s2253 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [524287,15607,9661,6007,127,13], 80, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [16777183,15607,9661,6007,127,13], 85, 16777183⟩, ⟨1, [16075903,524287,15607,6007,127], 87, 16075903⟩]
    (all_cons_true s2251 (all_cons_true s2252 rfl)) (by decide +kernel)

theorem s2257 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [6143,6007,4831,1951,127,13], 68, 6143⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [249727,6143,6007,4831,127,13], 75, 249727⟩]
    (all_cons_true s2256 rfl) (by decide +kernel)

theorem s2261 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [15607,9661,8191,751,127,13], 71, 15607⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [39623,15607,9661,8191,751], 74, 39623⟩, ⟨0, [48767,15607,9661,8191,751,13], 78, 48767⟩]
    (all_cons_true s2259 (all_cons_true s2260 rfl)) (by decide +kernel)

theorem s2267 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [524287,499423,262111,131071,26407,751,151], 115, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [4194271,524287,499423,262111,26407,751,151], 120, 4194271⟩, ⟨0, [2996537,524287,262111,131071,26407,751,151], 116, 2996537⟩]
    (all_cons_true s2265 (all_cons_true s2266 rfl)) (by decide +kernel)

theorem s2271 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [524287,262111,131071,26407,15607,751,151], 110, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [633767,524287,262111,131071,15607,751,151], 113, 633767⟩]
    (all_cons_true s2270 rfl) (by decide +kernel)

theorem s2274 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [1048573,1048447,633767,499423,131071,751,151], 121, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [2535067,1048573,1048447,499423,131071,751,151], 123, 2535067⟩]
    (all_cons_true s2273 rfl) (by decide +kernel)

theorem s2280 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [288383,131071,26407,15607,8191,151], 93, 288383⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [499423,288383,131071,26407,8191,151], 98, 499423⟩]
    (all_cons_true s2279 rfl) (by decide +kernel)

theorem s2286 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [26407,16381,1951,751,151], 67, 26407⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [52813,16381,1951,751,151], 68, 52813⟩]
    (all_cons_true s2285 rfl) (by decide +kernel)

theorem s2290 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [15607,6007,3301,151], 56, 15607⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [131071,15607,6007,3301,151], 73, 131071⟩]
    (all_cons_true s2289 rfl) (by decide +kernel)

theorem s2295 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [524287,463741,405781,131071,16381,751,127], 113, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,463741,405781,131071,16381,751,127], 114, 1048573⟩]
    (all_cons_true s2294 rfl) (by decide +kernel)

theorem s2300 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [190753,131071,16381,15607,3623,13], 87, 190753⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [231871,190753,131071,16381,15607,13], 93, 231871⟩]
    (all_cons_true s2299 rfl) (by decide +kernel)

theorem s2307 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [8191,6143,6007,1951,151,127,13], 76, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [15607,8191,6143,6007,151,127,13], 79, 15607⟩]
    (all_cons_true s2306 rfl) (by decide +kernel)

theorem s2312 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [4194271,524287,524221,26407,24571,6007,4831,61], 129, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [13520383,4194271,524287,524221,24571,6007,4831,61], 138, 13520383⟩]
    (all_cons_true s2311 rfl) (by decide +kernel)

theorem s2316 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [524287,262111,131071,26407,24571,6007,4831,61], 123, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [786271,524287,262111,131071,26407,6007,4831,61], 128, 786271⟩]
    (all_cons_true s2315 rfl) (by decide +kernel)

theorem s2320 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [154591,131071,26407,24571,8191,6007,61], 104, 154591⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1236727,131071,26407,24571,8191,6007,61], 107, 1236727⟩, ⟨0, [786271,154591,131071,26407,8191,6007,61], 109, 786271⟩]
    (all_cons_true s2318 (all_cons_true s2319 rfl)) (by decide +kernel)

theorem s2323 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [262111,154591,26407,24571,6007,61], 92, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524221,154591,26407,24571,6007,61], 93, 524221⟩]
    (all_cons_true s2322 rfl) (by decide +kernel)

theorem s2327 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [31231,24571,8191,6007,4831,3301], 88, 31231⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,31231,24571,8191,6007,4831,3301], 105, 131071⟩]
    (all_cons_true s2326 rfl) (by decide +kernel)

theorem s2330 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [31231,26407,8191,6143,6007,4831], 89, 31231⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,31231,26407,8191,6143,6007,4831], 106, 131071⟩]
    (all_cons_true s2329 rfl) (by decide +kernel)

theorem s2339 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [6152191,4194271,1048447,524287,499711,115903,52813], 144, 6152191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [33554167,6152191,1048447,524287,499711,115903,52813], 147, 33554167⟩]
    (all_cons_true s2338 rfl) (by decide +kernel)

theorem s2352 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [15493,8191,7243,6007,13], 65, 15493⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,15493,8191,7243,6007,13], 82, 131071⟩]
    (all_cons_true s2351 rfl) (by decide +kernel)

end SevenSegments
