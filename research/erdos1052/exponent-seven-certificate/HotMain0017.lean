import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s1974 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [1685503,524287,388111,131071,126943,1531,37], 117, 1685503⟩ = true := by decide +kernel

theorem s1976 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [776221,131071,126943,1531,823,37], 88, 776221⟩ = true := by decide +kernel

theorem s1980 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [776221,524287,195967,131071,3967,823,37], 109, 776221⟩ = true := by decide +kernel

theorem s1986 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [262111,62983,1531,823,191,37], 76, 262111⟩ = true := by decide +kernel

theorem s1987 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [131071,62983,8191,1531,823,191,37], 88, 131071⟩ = true := by decide +kernel

theorem s1989 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [524287,48991,8191,7873,823,191,37], 92, 524287⟩ = true := by decide +kernel

theorem s1991 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [195967,131071,8191,7873,823,191,37], 92, 195967⟩ = true := by decide +kernel

theorem s1995 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [48991,9397,8191,823,191,31], 73, 48991⟩ = true := by decide +kernel

theorem s2000 : ShapeChecker.valid (HotList128.window) (fun _ => true) 17 ⟨0, [25083391,4194271,524287,487741,388111,16381,7927], 139, 25083391⟩ = true := by decide +kernel

theorem s2009 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [388111,131071,48991,15241,8191,7927], 100, 388111⟩ = true := by decide +kernel

theorem s2016 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [37591,8191,3061,991,191,103], 73, 37591⟩ = true := by decide +kernel

theorem s2017 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [131071,8191,3061,991,191,127,103,37], 87, 131071⟩ = true := by decide +kernel

theorem s2020 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [16381,9397,7927,1531,191,103], 74, 16381⟩ = true := by decide +kernel

theorem s2026 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [6121,3967,191,127,103,37], 60, 6121⟩ = true := by decide +kernel

theorem s2031 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [262111,131071,7927,823,443,191,127], 90, 262111⟩ = true := by decide +kernel

theorem s2041 : ShapeChecker.valid (HotList128.window) (fun _ => true) 33 ⟨0, [103,71,37,31], 32, 103⟩ = true := by decide +kernel

theorem s2044 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨1, [7995391,1048573,524221,190753,131071,9661,1663], 131, 7995391⟩ = true := by decide +kernel

theorem s2046 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨1, [1178641,524287,524221,190753,131071,1663], 114, 1178641⟩ = true := by decide +kernel

theorem s2049 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [499711,262111,190753,131071,9661,1663], 106, 499711⟩ = true := by decide +kernel

theorem s2050 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [524287,262111,190753,131071,9661,1663,61], 112, 524287⟩ = true := by decide +kernel

theorem s2052 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [1048573,196583,190753,131071,9661,1663,61], 111, 1048573⟩ = true := by decide +kernel

theorem s2055 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [499711,190753,131071,9661,8191,1663], 101, 499711⟩ = true := by decide +kernel

theorem s2057 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [6152191,1048573,524221,195071,131071,9661,1663,61], 135, 6152191⟩ = true := by decide +kernel

theorem s2059 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [1178641,524287,524221,195071,131071,1663,751], 122, 1178641⟩ = true := by decide +kernel

theorem s2062 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [1048573,499711,262111,195071,131071,9661,1663,751], 134, 1048573⟩ = true := by decide +kernel

theorem s2067 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [1048573,524221,499711,288383,131071,9661,1663,127], 133, 1048573⟩ = true := by decide +kernel

theorem s2071 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [524221,288383,131071,9661,1663,127,61], 100, 524221⟩ = true := by decide +kernel

theorem s2073 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [499711,262111,131071,9661,1663,751,127], 105, 499711⟩ = true := by decide +kernel

theorem s2075 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [288383,131071,9661,8191,1663,127,61], 94, 288383⟩ = true := by decide +kernel

theorem s2077 : ShapeChecker.valid (HotList128.window) (fun _ => true) 16 ⟨0, [127926013,33554167,7419583,6152191,1048447,524287,1663,127], 163, 127926013⟩ = true := by decide +kernel

theorem s2083 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [4194271,3405823,1048447,524287,499711,115931,751,127], 144, 4194271⟩ = true := by decide +kernel

theorem s2085 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [7419583,6152191,1048447,524287,499711,131071,1663,127], 147, 7419583⟩ = true := by decide +kernel

theorem s2087 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [2096893,524287,499711,131071,115931,1663,751,127], 129, 2096893⟩ = true := by decide +kernel

theorem s2089 : ShapeChecker.valid (HotList128.window) (fun _ => true) 17 ⟨0, [63963007,33554167,7419583,6152191,1048573,8191,1663,127], 156, 63963007⟩ = true := by decide +kernel

theorem s2091 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [49217527,7419583,4194271,1048573,499711,8191,1663,127], 149, 49217527⟩ = true := by decide +kernel

theorem s2095 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [3405823,1048573,499711,131071,115931,8191,751,127], 133, 3405823⟩ = true := by decide +kernel

theorem s2099 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [4194271,2096893,1689607,1048573,115931,751,61], 125, 4194271⟩ = true := by decide +kernel

theorem s2102 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [2096893,1048573,131071,115931,1663,751,127,61], 117, 2096893⟩ = true := by decide +kernel

theorem s2108 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [4194271,1048447,524287,91621,9661,1663,127], 119, 4194271⟩ = true := by decide +kernel

theorem s2110 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [4194271,1048573,91621,9661,8191,1663,127], 113, 4194271⟩ = true := by decide +kernel

end SevenSegments
