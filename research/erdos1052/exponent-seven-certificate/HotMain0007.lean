import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s879 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [131071,28031,13183,12241,3967], 80, 131071⟩ = true := by decide +kernel

theorem s883 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [13183,7933,6121,73], 56, 13183⟩ = true := by decide +kernel

theorem s885 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [126943,12241,9887,73], 59, 126943⟩ = true := by decide +kernel

theorem s889 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [306151423,1048573,1048447,1015423,786431,131071,3061,103], 152, 306151423⟩ = true := by decide +kernel

theorem s894 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨1, [2096893,1048573,1015423,131071,9343,3061,103], 120, 2096893⟩ = true := by decide +kernel

theorem s898 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [1015423,896927,524287,131071,8191,3061,103], 116, 1015423⟩ = true := by decide +kernel

theorem s900 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [587711,524287,131071,9343,8191,7933,103], 110, 587711⟩ = true := by decide +kernel

theorem s902 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [4194271,524287,262111,9343,7933,3061,103], 114, 4194271⟩ = true := by decide +kernel

theorem s905 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [210943,131071,9343,8191,7933,3061], 96, 210943⟩ = true := by decide +kernel

theorem s907 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [262111,210943,9343,7933,3061], 84, 262111⟩ = true := by decide +kernel

theorem s909 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [262111,9343,7933,3061,103], 73, 262111⟩ = true := by decide +kernel

theorem s911 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [63463,13183,8191,3061,73], 71, 63463⟩ = true := by decide +kernel

theorem s913 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [9887,8191,7933,3061,73], 66, 9887⟩ = true := by decide +kernel

theorem s916 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [1572607,524287,210943,131071,126943,16381,3061,73], 132, 1572607⟩ = true := by decide +kernel

theorem s919 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [240607,131071,126943,16381,6143,3061], 99, 240607⟩ = true := by decide +kernel

theorem s923 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [131071,13183,8191,6143,3967,3061,73], 95, 131071⟩ = true := by decide +kernel

theorem s927 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [9343,8191,3967,3061,103], 67, 9343⟩ = true := by decide +kernel

theorem s929 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [4943,3967,3061,73], 51, 4943⟩ = true := by decide +kernel

theorem s931 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [1048447,524287,131071,24481,4943,73,31], 103, 1048447⟩ = true := by decide +kernel

theorem s935 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [149503,131071,79087,63487,12241,8191], 102, 149503⟩ = true := by decide +kernel

theorem s939 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [97927,79087,8191,73,31], 66, 97927⟩ = true := by decide +kernel

theorem s942 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [253951,131071,79087,9343,8191,6121], 99, 253951⟩ = true := by decide +kernel

theorem s943 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [379501,131071,79087,9343,8191], 87, 379501⟩ = true := by decide +kernel

theorem s951 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [7933,6143,1531,103,73], 58, 7933⟩ = true := by decide +kernel

theorem s955 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [984333751,519962623,1048573,1048447,131071,383], 135, 984333751⟩ = true := by decide +kernel

theorem s956 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [612366631,519962623,1685503,1048447,131071,383], 135, 612366631⟩ = true := by decide +kernel

theorem s958 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [402650111,1685503,1048573,1048447,3967,383,73], 125, 402650111⟩ = true := by decide +kernel

theorem s959 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [402603647,1685503,1048573,131071,3967,383,73], 122, 402603647⟩ = true := by decide +kernel

theorem s961 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨1, [67108351,38273023,16248823,1048573,1048447,823,383], 144, 67108351⟩ = true := by decide +kernel

theorem s963 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [25100287,16248823,1048573,1048447,131071,823,73], 132, 25100287⟩ = true := by decide +kernel

theorem s966 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [25100287,2096893,1048573,131071,3967,823,73], 121, 25100287⟩ = true := by decide +kernel

theorem s967 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [12581357,1048573,131071,3967,823,383,73], 106, 12581357⟩ = true := by decide +kernel

theorem s969 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [6291437,4194271,1048447,3967,823,383,73], 110, 6291437⟩ = true := by decide +kernel

theorem s972 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [16777183,4194271,1685503,1568767,1048447,3967,73], 136, 16777183⟩ = true := by decide +kernel

theorem s973 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [33554167,1685503,1568767,1048447,524287,3967,73], 134, 33554167⟩ = true := by decide +kernel

theorem s976 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [6529681,4194271,2096893,1568767,524287,73], 122, 6529681⟩ = true := by decide +kernel

theorem s977 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [16777183,4194271,2096893,1568767,3967,823,73], 126, 16777183⟩ = true := by decide +kernel

theorem s980 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [4194271,2031103,1568767,1048447,524287,823,73], 129, 4194271⟩ = true := by decide +kernel

theorem s983 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [10113017,4194271,2031103,1048447,524287,383,73], 129, 10113017⟩ = true := by decide +kernel

theorem s984 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [16248823,4194271,1685503,1048447,524287,383,73], 131, 16248823⟩ = true := by decide +kernel

end SevenSegments
