import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s2735 : ShapeChecker.valid (HotList128.window) (fun _ => true) 16 ⟨0, [536866807,6152191,1994623,1566847,524287,19423,127,13], 146, 536866807⟩ = true := by decide +kernel

theorem s2740 : ShapeChecker.valid (HotList128.window) (fun _ => true) 16 ⟨0, [16777183,6152191,4194271,3109213,1994623,19423,13], 138, 16777183⟩ = true := by decide +kernel

theorem s2746 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [196870111,1994623,391711,131071,19423,127,13], 118, 196870111⟩ = true := by decide +kernel

theorem s2751 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [155383,15583,12241,751,127,13], 74, 155383⟩ = true := by decide +kernel

theorem s2756 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [131071,15583,8191,6007,3061,607,127,13], 97, 131071⟩ = true := by decide +kernel

theorem s2758 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [50647,19423,8191,6007,3061,127], 83, 50647⟩ = true := by decide +kernel

theorem s2761 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [783487,524287,131071,101293,6007,607,127], 110, 783487⟩ = true := by decide +kernel

theorem s2769 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [1048447,524287,155383,131071,26407,6007,1531,487], 129, 1048447⟩ = true := by decide +kernel

theorem s2775 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [524287,26407,15583,8191,6007,1531,607], 102, 524287⟩ = true := by decide +kernel

theorem s2778 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [26407,16381,6007,1531,607,487], 79, 26407⟩ = true := by decide +kernel

theorem s2784 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [1048573,26407,16381,1213,751,487,383], 95, 1048573⟩ = true := by decide +kernel

theorem s2792 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [3061,1213,487,127,47,13], 56, 3061⟩ = true := by decide +kernel

theorem s2797 : ShapeChecker.valid (HotList128.window) (fun _ => true) 11 ⟨0, [536866807,63926143,6152191,2096893,524287,24481,1663,1213,127], 169, 536866807⟩ = true := by decide +kernel

theorem s2798 : ShapeChecker.valid (HotList128.window) (fun _ => true) 11 ⟨0, [532610821,67108351,63926143,6152191,524287,24481,1663,1213], 167, 532610821⟩ = true := by decide +kernel

theorem s2801 : ShapeChecker.valid (HotList128.window) (fun _ => true) 12 ⟨0, [63926143,54493183,6152191,2096893,524287,131071,24481,1213,127], 172, 63926143⟩ = true := by decide +kernel

theorem s2803 : ShapeChecker.valid (HotList128.window) (fun _ => true) 13 ⟨0, [49217527,2096893,524287,499423,131071,24481,1663,1213,127], 153, 49217527⟩ = true := by decide +kernel

theorem s2805 : ShapeChecker.valid (HotList128.window) (fun _ => true) 14 ⟨0, [12534271,2096893,524287,499423,131071,1663,1213,751,127], 146, 12534271⟩ = true := by decide +kernel

theorem s2807 : ShapeChecker.valid (HotList128.window) (fun _ => true) 12 ⟨0, [12534271,6758431,6152191,4194271,1048447,524287,499423,1213], 168, 12534271⟩ = true := by decide +kernel

theorem s2811 : ShapeChecker.valid (HotList128.window) (fun _ => true) 14 ⟨0, [4194271,3405823,1048447,524287,499423,24481,1213,751,127], 152, 4194271⟩ = true := by decide +kernel

theorem s2813 : ShapeChecker.valid (HotList128.window) (fun _ => true) 15 ⟨0, [1689607,1048447,524287,499423,131071,24481,1213,751], 139, 1689607⟩ = true := by decide +kernel

theorem s2815 : ShapeChecker.valid (HotList128.window) (fun _ => true) 12 ⟨0, [12534271,6758431,6152191,4194271,1048573,499423,8191,1213], 162, 12534271⟩ = true := by decide +kernel

theorem s2819 : ShapeChecker.valid (HotList128.window) (fun _ => true) 15 ⟨0, [3405823,1048573,499423,131071,24481,8191,1213,751,127], 141, 3405823⟩ = true := by decide +kernel

theorem s2823 : ShapeChecker.valid (HotList128.window) (fun _ => true) 14 ⟨0, [63926143,9859231,6152191,131071,24481,8191,1663], 136, 63926143⟩ = true := by decide +kernel

theorem s2826 : ShapeChecker.valid (HotList128.window) (fun _ => true) 15 ⟨0, [33554167,499423,308101,24481,8191,1663,751], 119, 33554167⟩ = true := by decide +kernel

theorem s2829 : ShapeChecker.valid (HotList128.window) (fun _ => true) 14 ⟨0, [16777183,9859231,6152191,131071,24481,15607,8191,1663], 148, 16777183⟩ = true := by decide +kernel

theorem s2832 : ShapeChecker.valid (HotList128.window) (fun _ => true) 15 ⟨0, [9859231,4194271,524287,24481,15607,8191,1663,751], 135, 9859231⟩ = true := by decide +kernel

theorem s2836 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [524287,131071,24481,15607,8191,1663,1213,751,127], 124, 524287⟩ = true := by decide +kernel

theorem s2838 : ShapeChecker.valid (HotList128.window) (fun _ => true) 14 ⟨0, [6152191,524287,524221,499423,308101,24481,1663], 132, 6152191⟩ = true := by decide +kernel

theorem s2846 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [190753,131071,24481,16381,1951,1663,1213], 104, 190753⟩ = true := by decide +kernel

theorem s2853 : ShapeChecker.valid (HotList128.window) (fun _ => true) 17 ⟨0, [54493183,16777183,131071,15607,12241,6007,1213,127], 133, 54493183⟩ = true := by decide +kernel

theorem s2856 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [499423,131071,12241,6007,1663,1213,127], 99, 499423⟩ = true := by decide +kernel

theorem s2870 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [131071,19423,16381,1663,1123,487,127], 91, 131071⟩ = true := by decide +kernel

theorem s2873 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [262111,19423,15583,1663,1123,127], 83, 262111⟩ = true := by decide +kernel

theorem s2878 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [131071,1213,1123,487,127,13], 66, 131071⟩ = true := by decide +kernel

theorem s2884 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [4194271,3714943,1994623,751,127,13], 94, 4194271⟩ = true := by decide +kernel

theorem s2895 : ShapeChecker.valid (HotList128.window) (fun _ => true) 17 ⟨0, [7995391,4194271,524287,391711,155383,8191,6007,103], 141, 7995391⟩ = true := by decide +kernel

theorem s2898 : ShapeChecker.valid (HotList128.window) (fun _ => true) 17 ⟨0, [6267367,1048447,155383,131071,6007,103,61], 111, 6267367⟩ = true := by decide +kernel

theorem s2902 : ShapeChecker.valid (HotList128.window) (fun _ => true) 15 ⟨0, [63963007,49209343,16777183,1048447,155383,131071,12241,103], 159, 63963007⟩ = true := by decide +kernel

theorem s2906 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [1566847,524287,499711,155383,131071,8191,6007,103], 134, 1566847⟩ = true := by decide +kernel

theorem s2909 : ShapeChecker.valid (HotList128.window) (fun _ => true) 17 ⟨0, [1566847,1048573,1048447,155383,131071,6007,103,61], 129, 1566847⟩ = true := by decide +kernel

end SevenSegments
