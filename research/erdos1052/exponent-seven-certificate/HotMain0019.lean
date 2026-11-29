import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s2222 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [3995647,1048447,786271,131071,4831,751,127,13], 120, 3995647⟩ = true := by decide +kernel

theorem s2226 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [190753,24571,8191,4831,1951,13], 81, 190753⟩ = true := by decide +kernel

theorem s2227 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [262111,24571,4831,1951,751,127,13], 85, 262111⟩ = true := by decide +kernel

theorem s2230 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [15607,9661,6143,751,127,13], 69, 15607⟩ = true := by decide +kernel

theorem s2233 : ShapeChecker.valid (HotList128.window) (fun _ => true) 17 ⟨0, [67108351,2473453,524287,524221,249727,48767,6007,13], 144, 67108351⟩ = true := by decide +kernel

theorem s2243 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [524287,262111,154591,131071,39623,6007,1951], 119, 524287⟩ = true := by decide +kernel

theorem s2245 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [524287,154591,131071,39623,8191,6007,1951], 114, 524287⟩ = true := by decide +kernel

theorem s2249 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [131071,8191,6007,4831,1951,127,13], 87, 131071⟩ = true := by decide +kernel

theorem s2251 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [16777183,15607,9661,6007,127,13], 85, 16777183⟩ = true := by decide +kernel

theorem s2252 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [16075903,524287,15607,6007,127], 87, 16075903⟩ = true := by decide +kernel

theorem s2256 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [249727,6143,6007,4831,127,13], 75, 249727⟩ = true := by decide +kernel

theorem s2259 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [39623,15607,9661,8191,751], 74, 39623⟩ = true := by decide +kernel

theorem s2260 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [48767,15607,9661,8191,751,13], 78, 48767⟩ = true := by decide +kernel

theorem s2265 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨1, [4194271,524287,499423,262111,26407,751,151], 120, 4194271⟩ = true := by decide +kernel

theorem s2266 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [2996537,524287,262111,131071,26407,751,151], 116, 2996537⟩ = true := by decide +kernel

theorem s2268 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [524221,499423,131071,26407,751,151], 97, 524221⟩ = true := by decide +kernel

theorem s2270 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [633767,524287,262111,131071,15607,751,151], 113, 633767⟩ = true := by decide +kernel

theorem s2273 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [2535067,1048573,1048447,499423,131071,751,151], 123, 2535067⟩ = true := by decide +kernel

theorem s2279 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [499423,288383,131071,26407,8191,151], 98, 499423⟩ = true := by decide +kernel

theorem s2281 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [196583,131071,26407,15607,751,151], 89, 196583⟩ = true := by decide +kernel

theorem s2285 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [52813,16381,1951,751,151], 68, 52813⟩ = true := by decide +kernel

theorem s2289 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [131071,15607,6007,3301,151], 73, 131071⟩ = true := by decide +kernel

theorem s2292 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [6143,3301,1951,751,151], 61, 6143⟩ = true := by decide +kernel

theorem s2294 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [1048573,463741,405781,131071,16381,751,127], 114, 1048573⟩ = true := by decide +kernel

theorem s2299 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [231871,190753,131071,16381,15607,13], 93, 231871⟩ = true := by decide +kernel

theorem s2306 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [15607,8191,6143,6007,151,127,13], 79, 15607⟩ = true := by decide +kernel

theorem s2311 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [13520383,4194271,524287,524221,24571,6007,4831,61], 138, 13520383⟩ = true := by decide +kernel

theorem s2315 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [786271,524287,262111,131071,26407,6007,4831,61], 128, 786271⟩ = true := by decide +kernel

theorem s2318 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [1236727,131071,26407,24571,8191,6007,61], 107, 1236727⟩ = true := by decide +kernel

theorem s2319 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [786271,154591,131071,26407,8191,6007,61], 109, 786271⟩ = true := by decide +kernel

theorem s2322 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [524221,154591,26407,24571,6007,61], 93, 524221⟩ = true := by decide +kernel

theorem s2326 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [131071,31231,24571,8191,6007,4831,3301], 105, 131071⟩ = true := by decide +kernel

theorem s2329 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [131071,31231,26407,8191,6143,6007,4831], 106, 131071⟩ = true := by decide +kernel

theorem s2335 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [6143,4831,3301,751,61], 61, 6143⟩ = true := by decide +kernel

theorem s2338 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [33554167,6152191,1048447,524287,499711,115903,52813], 147, 33554167⟩ = true := by decide +kernel

theorem s2342 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [1048573,499711,131071,115903,52813,8191,751], 120, 1048573⟩ = true := by decide +kernel

theorem s2351 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [131071,15493,8191,7243,6007,13], 82, 131071⟩ = true := by decide +kernel

theorem s2353 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [376633,131071,16381,6007,127,61], 84, 376633⟩ = true := by decide +kernel

theorem s2361 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [7995391,6152191,524287,154591,16381,1523,13], 119, 7995391⟩ = true := by decide +kernel

theorem s2367 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [91621,6091,4831,13], 54, 91621⟩ = true := by decide +kernel

end SevenSegments
