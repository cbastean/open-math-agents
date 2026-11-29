import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s2113 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [732967,131071,9661,8191,1663,127], 91, 732967⟩ = true := by decide +kernel

theorem s2115 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [262111,91621,9661,1663,127], 76, 262111⟩ = true := by decide +kernel

theorem s2116 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [524287,91621,9661,8191,1663,127], 90, 524287⟩ = true := by decide +kernel

theorem s2118 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [1048447,131071,79823,9661,751,127,61], 98, 1048447⟩ = true := by decide +kernel

theorem s2121 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [262111,9661,1663,751,127,61], 75, 262111⟩ = true := by decide +kernel

theorem s2122 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [48767,9661,8191,1663,751,61], 77, 48767⟩ = true := by decide +kernel

theorem s2124 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [63963007,1048573,576703,131071,8191,4831,1663,127], 134, 63963007⟩ = true := by decide +kernel

theorem s2126 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [63963007,1048447,576703,524287,131071,4831,1663,127], 140, 63963007⟩ = true := by decide +kernel

theorem s2129 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [3405823,2096893,1048573,499711,131071,9011,4831,127], 140, 3405823⟩ = true := by decide +kernel

theorem s2135 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [3405823,524287,262111,131071,9011,4831,127,61], 123, 3405823⟩ = true := by decide +kernel

theorem s2137 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [524221,131071,9011,4831,1663,127,61], 94, 524221⟩ = true := by decide +kernel

theorem s2139 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [2096893,1048573,576703,131071,4831,1663,127,61], 122, 2096893⟩ = true := by decide +kernel

theorem s2145 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [524287,262111,154591,9011,1663,127,61], 100, 524287⟩ = true := by decide +kernel

theorem s2147 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [499711,154591,9011,8191,1663,127], 89, 499711⟩ = true := by decide +kernel

theorem s2150 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [48767,31231,16381,4831,1663,751], 86, 48767⟩ = true := by decide +kernel

theorem s2154 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [536866807,54493183,1048573,786271,31231,4831,751,127], 147, 536866807⟩ = true := by decide +kernel

theorem s2163 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [15493,6143,4831,1663,751], 68, 15493⟩ = true := by decide +kernel

theorem s2165 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [524287,154591,131071,15493,6007,1663], 101, 524287⟩ = true := by decide +kernel

theorem s2171 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [31981567,16777183,1048447,6143,6007,1663,151,127], 128, 31981567⟩ = true := by decide +kernel

theorem s2173 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [25161727,1048447,524287,6007,1663,151,127,61], 116, 25161727⟩ = true := by decide +kernel

theorem s2174 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [31981567,1048447,524287,6143,6007,1663,151,127], 123, 31981567⟩ = true := by decide +kernel

theorem s2176 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [25161727,1048573,8191,6007,1663,151,127,61], 110, 25161727⟩ = true := by decide +kernel

theorem s2177 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [24412447,1048573,8191,6143,1663,151,61], 103, 24412447⟩ = true := by decide +kernel

theorem s2178 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [23982271,1048573,8191,6007,1663,151,127], 104, 23982271⟩ = true := by decide +kernel

theorem s2179 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [31981567,1048573,8191,6143,6007,1663,151,127], 117, 31981567⟩ = true := by decide +kernel

theorem s2181 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [4716031,1572607,524287,8191,6007,1663,127], 114, 4716031⟩ = true := by decide +kernel

theorem s2183 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [1689607,524287,8191,6143,6007,151,61], 100, 1689607⟩ = true := by decide +kernel

theorem s2188 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [4194271,524287,499711,6007,3623,1663,127], 111, 4194271⟩ = true := by decide +kernel

theorem s2193 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [190753,131071,31231,8191,3623,1663], 94, 190753⟩ = true := by decide +kernel

theorem s2199 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [16366174207,2147483647,109051903,6152191,1048573,1048447,154591,24571,127], 202, 16366174207⟩ = true := by decide +kernel

theorem s2201 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [4091543551,109051903,6152191,1048573,1048447,154591,24571,127], 169, 4091543551⟩ = true := by decide +kernel

theorem s2203 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [255721471,196870111,1048573,1048447,154591,24571,127,13], 147, 255721471⟩ = true := by decide +kernel

theorem s2206 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [109051903,6241033,1048573,1048447,154591,1951,751], 136, 109051903⟩ = true := by decide +kernel

theorem s2209 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [1236727,1048447,524287,24571,1951,751,127,13], 114, 1236727⟩ = true := by decide +kernel

theorem s2211 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [1048573,154591,24571,8191,1951,751,127,13], 105, 1048573⟩ = true := by decide +kernel

theorem s2213 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [786271,154591,8191,1951,751,127,13], 90, 786271⟩ = true := by decide +kernel

theorem s2214 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [262111,154591,24571,1951,751,127,13], 90, 262111⟩ = true := by decide +kernel

theorem s2216 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [6152191,4194271,3995647,524287,24571,8191,4831,127,13], 145, 6152191⟩ = true := by decide +kernel

theorem s2219 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [4194271,524287,24571,8191,4831,1951,751,127,13], 121, 4194271⟩ = true := by decide +kernel

theorem s2221 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [4194271,1048447,786271,4831,1951,751,127,13], 114, 4194271⟩ = true := by decide +kernel

end SevenSegments
