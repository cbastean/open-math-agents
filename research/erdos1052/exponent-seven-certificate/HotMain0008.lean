import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s986 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [3145721,2031103,1685503,1048447,131071,383,73], 124, 3145721⟩ = true := by decide +kernel

theorem s988 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [10113017,4194271,2096893,524287,3967,383,73], 121, 10113017⟩ = true := by decide +kernel

theorem s989 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [7157503,4194271,2096893,1685503,524287,3967], 128, 7157503⟩ = true := by decide +kernel

theorem s990 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [16777183,4194271,2096893,1685503,3967,383,73], 125, 16777183⟩ = true := by decide +kernel

theorem s994 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [7157503,4194271,2096893,2031103,524287,823], 126, 7157503⟩ = true := by decide +kernel

theorem s999 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [200777791,33554167,1048573,786431,3967,823,73], 129, 200777791⟩ = true := by decide +kernel

theorem s1003 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [4194271,1048447,786431,524287,3967,823,383,73], 126, 4194271⟩ = true := by decide +kernel

theorem s1005 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [2031103,1568767,786431,524287,131071,8191,823,73], 135, 2031103⟩ = true := by decide +kernel

theorem s1007 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [2031103,1685503,786431,524287,131071,8191,383,73], 134, 2031103⟩ = true := by decide +kernel

theorem s1010 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [33554167,1685503,1568767,1048573,8191,3967,73], 128, 33554167⟩ = true := by decide +kernel

theorem s1014 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [10113017,4194271,2031103,1048573,8191,383,73], 123, 10113017⟩ = true := by decide +kernel

theorem s1019 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [1048447,720947,524287,131071,3967,383], 105, 1048447⟩ = true := by decide +kernel

theorem s1021 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [1568767,524287,131071,8191,3967,823,73], 108, 1568767⟩ = true := by decide +kernel

theorem s1023 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [16248823,262111,131071,823,383,73], 94, 16248823⟩ = true := by decide +kernel

theorem s1025 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [519962623,1685503,262111,131071,383,73], 110, 519962623⟩ = true := by decide +kernel

theorem s1028 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [786431,131071,8191,3967,823,383,73], 95, 786431⟩ = true := by decide +kernel

theorem s1029 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [316031,131071,8191,3967,383,73], 84, 316031⟩ = true := by decide +kernel

theorem s1031 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [2096893,1685503,524287,126943,383,73], 103, 2096893⟩ = true := by decide +kernel

theorem s1033 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [1568767,1048447,524287,126943,823,73], 103, 1568767⟩ = true := by decide +kernel

theorem s1035 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [786431,524287,126943,8191,823,383,73], 102, 786431⟩ = true := by decide +kernel

theorem s1038 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [1048573,1048447,149503,3967,823,383], 98, 1048573⟩ = true := by decide +kernel

theorem s1042 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [1048447,524287,120157,3967,383], 87, 1048447⟩ = true := by decide +kernel

theorem s1045 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [524221,3967,823,383,73], 66, 524221⟩ = true := by decide +kernel

theorem s1047 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [98047,8191,3967,823,73], 68, 98047⟩ = true := by decide +kernel

theorem s1049 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [131071,7933,823,383,73], 65, 131071⟩ = true := by decide +kernel

theorem s1051 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [9343,3967,823,383], 54, 9343⟩ = true := by decide +kernel

theorem s1053 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [131071,47491,16381,6143,823,73], 84, 131071⟩ = true := by decide +kernel

theorem s1055 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [63487,16381,6143,823,383,73], 76, 63487⟩ = true := by decide +kernel

theorem s1057 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [63487,24571,8191,823,383,73], 77, 63487⟩ = true := by decide +kernel

theorem s1061 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [63487,8191,4937,383,73], 65, 63487⟩ = true := by decide +kernel

theorem s1064 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [9343,8191,823,383,31], 60, 9343⟩ = true := by decide +kernel

theorem s1067 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [190207,131071,98047,9343,8191,103], 93, 190207⟩ = true := by decide +kernel

theorem s1070 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [131071,9343,8191,743,383,103], 77, 131071⟩ = true := by decide +kernel

theorem s1072 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [240607,23773,8191,383], 63, 240607⟩ = true := by decide +kernel

theorem s1073 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [262111,23773,383,103,73], 63, 262111⟩ = true := by decide +kernel

theorem s1078 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [16381,9343,7927,6143,383,103], 77, 16381⟩ = true := by decide +kernel

theorem s1083 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [4943,991,383,73], 46, 4943⟩ = true := by decide +kernel

theorem s1085 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [8191,1531,1487,103,73], 56, 8191⟩ = true := by decide +kernel

theorem s1089 : ShapeChecker.valid (HotList128.window) (fun _ => true) 32 ⟨1, [617,73,31], 31, 617⟩ = true := by decide +kernel

theorem s1092 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [50200573,6291437,2096893,249727,131071,61561,127], 136, 50200573⟩ = true := by decide +kernel

end SevenSegments
