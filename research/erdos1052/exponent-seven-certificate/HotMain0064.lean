import HotMain0006
import HotMain0009
import HotMain0010
import HotMain0031
import HotMain0032
import HotMain0033
import HotMain0046
import HotMain0047
import HotMain0048
import HotMain0056
import HotMain0057
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s613 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [24571,12241,9343,8191,7927,1663,127], 94, 24571⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [97927,24571,9343,8191,7927,1663,127], 97, 97927⟩]
    (all_cons_true s612 rfl) (by decide +kernel)

theorem s624 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [12241,8191,7927,6143,1663,127,73], 85, 12241⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16381,12241,7927,6143,1663,127,73], 86, 16381⟩]
    (all_cons_true s623 rfl) (by decide +kernel)

theorem s639 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [126943,97927,1663,761,73], 69, 126943⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,126943,97927,1663,761,73], 86, 131071⟩]
    (all_cons_true s638 rfl) (by decide +kernel)

theorem s645 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [149503,131071,126943,12241,1663,761], 94, 149503⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [391711,149503,131071,126943,1663,761], 99, 391711⟩]
    (all_cons_true s644 rfl) (by decide +kernel)

theorem s660 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [8191,6121,1663,761,73,31], 66, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [9343,8191,6121,1663,761,31], 73, 9343⟩]
    (all_cons_true s659 rfl) (by decide +kernel)

theorem s677 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [63487,16381,383,311,127,73], 69, 63487⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,63487,16381,383,311,127,73], 86, 131071⟩]
    (all_cons_true s676 rfl) (by decide +kernel)

theorem s695 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [2096893,524287,253951,131071,13183,12241,6143,73], 130, 2096893⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8126431,2096893,524287,131071,13183,12241,6143,73], 135, 8126431⟩]
    (all_cons_true s694 rfl) (by decide +kernel)

theorem s717 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [783421,524287,131071,13183,8191,6143,73,31], 115, 783421⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,783421,524287,131071,13183,6143,73,31], 122, 1048447⟩, ⟨0, [1048573,783421,131071,13183,8191,6143,73,31], 116, 1048573⟩]
    (all_cons_true s713 (all_cons_true s716 rfl)) (by decide +kernel)

theorem s739 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [524287,253951,210943,131071,97927,16381,6143,73], 130, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,253951,210943,131071,97927,16381,6143,73], 131, 1048573⟩]
    (all_cons_true s738 rfl) (by decide +kernel)

theorem s751 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [524287,391711,131071,63487,16381,6143,103,73], 119, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [783421,524287,131071,63487,16381,6143,103,73], 120, 783421⟩]
    (all_cons_true s750 rfl) (by decide +kernel)

theorem s760 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [253951,210943,149503,131071,16381,12241,6143], 119, 253951⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [391711,253951,210943,149503,131071,16381,6143], 124, 391711⟩]
    (all_cons_true s759 rfl) (by decide +kernel)

theorem s776 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [24481,8191,6143,103,73,31], 67, 24481⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [24571,24481,8191,103,73,31], 69, 24571⟩]
    (all_cons_true s775 rfl) (by decide +kernel)

theorem s795 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [131071,24571,9343,8191,6121,103,31], 91, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [210943,131071,24571,9343,8191,6121,31], 102, 210943⟩, ⟨0, [253951,131071,24571,9343,8191,6121,103], 104, 253951⟩]
    (all_cons_true s793 (all_cons_true s794 rfl)) (by decide +kernel)

theorem s815 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [524287,131071,16381,13183,12241,9343,31], 106, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [4194271,524287,16381,13183,12241,9343,31], 111, 4194271⟩, ⟨0, [3145721,131071,16381,13183,12241,9343,31], 107, 3145721⟩]
    (all_cons_true s813 (all_cons_true s814 rfl)) (by decide +kernel)

theorem s838 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [210943,131071,126943,16381,6121,73], 95, 210943⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,210943,131071,126943,16381,6121,73], 114, 524287⟩]
    (all_cons_true s837 rfl) (by decide +kernel)

theorem s851 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [131071,79103,16381,6121,3967,73], 87, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,131071,79103,16381,6121,3967,73], 106, 524287⟩]
    (all_cons_true s850 rfl) (by decide +kernel)

theorem s858 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [131071,16381,6121,3967,103,73], 79, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [149503,131071,16381,6121,3967,103], 90, 149503⟩]
    (all_cons_true s857 rfl) (by decide +kernel)

theorem s877 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [12241,9343,3967,103], 56, 12241⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [131071,12241,9343,3967,103], 73, 131071⟩, ⟨1, [126943,12241,9343,103], 61, 126943⟩]
    (all_cons_true s874 (all_cons_true s876 rfl)) (by decide +kernel)

theorem s893 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [786431,524287,131071,9343,8191,7933,3061,103], 122, 786431⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1015423,786431,524287,131071,9343,8191,3061,103], 129, 1015423⟩]
    (all_cons_true s892 rfl) (by decide +kernel)

theorem s921 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [126943,16381,6143,3061,103,73], 77, 126943⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,126943,16381,6143,3061,103,73], 94, 131071⟩]
    (all_cons_true s920 rfl) (by decide +kernel)

theorem s941 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [12241,8191,4943,73,31], 59, 12241⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [24481,8191,4943,73,31], 60, 24481⟩, ⟨0, [63487,12241,8191,4943,73], 70, 63487⟩, ⟨0, [79087,12241,8191,73,31], 63, 79087⟩]
    (all_cons_true s934 (all_cons_true s938 (all_cons_true s940 rfl))) (by decide +kernel)

theorem s971 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [1048573,1048447,131071,3967,823,383,73], 104, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1685503,1048573,1048447,131071,3967,383,73], 115, 1685503⟩, ⟨1, [2031103,1048573,1048447,131071,823,383,73], 113, 2031103⟩, ⟨1, [2096893,1048573,131071,3967,823,383,73], 105, 2096893⟩, ⟨1, [4194271,1048573,1048447,3967,823,383,73], 109, 4194271⟩]
    (all_cons_true s960 (all_cons_true s965 (all_cons_true s968 (all_cons_true s970 rfl)))) (by decide +kernel)

theorem s1009 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [786431,524287,131071,8191,3967,823,383,73], 114, 786431⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,786431,131071,8191,3967,823,383,73], 115, 1048573⟩, ⟨0, [1048447,786431,524287,131071,3967,823,383,73], 121, 1048447⟩, ⟨0, [1568767,786431,524287,131071,8191,3967,823,73], 126, 1568767⟩, ⟨0, [1685503,786431,524287,131071,8191,3967,383,73], 125, 1685503⟩]
    (all_cons_true s1002 (all_cons_true s1004 (all_cons_true s1006 (all_cons_true s1008 rfl)))) (by decide +kernel)

theorem s1018 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [1048573,131071,8191,3967,823,383,73], 97, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1568767,1048573,131071,8191,3967,823,73], 109, 1568767⟩, ⟨1, [1685503,1048573,131071,8191,3967,383,73], 108, 1685503⟩]
    (all_cons_true s1013 (all_cons_true s1017 rfl)) (by decide +kernel)

theorem s1037 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [126943,8191,823,383,73], 65, 126943⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,126943,8191,823,383,73], 84, 524287⟩]
    (all_cons_true s1036 rfl) (by decide +kernel)

theorem s1060 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [6143,823,383,73,31], 51, 6143⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,6143,823,383,73,31], 64, 8191⟩]
    (all_cons_true s1059 rfl) (by decide +kernel)

theorem s1076 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [8191,743,383,103,73], 53, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [9343,8191,743,383,103], 60, 9343⟩, ⟨0, [11887,8191,383,103,73], 57, 11887⟩]
    (all_cons_true s1071 (all_cons_true s1075 rfl)) (by decide +kernel)

theorem s1082 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [6143,991,383,103,73], 53, 6143⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [7927,6143,383,103,73], 56, 7927⟩]
    (all_cons_true s1081 rfl) (by decide +kernel)

theorem s1097 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [1048573,1048447,249727,131071,61561,383,127], 117, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [2096893,1048573,249727,131071,61561,383,127], 118, 2096893⟩, ⟨1, [1568767,1048573,1048447,249727,131071,61561,127], 129, 1568767⟩]
    (all_cons_true s1095 (all_cons_true s1096 rfl)) (by decide +kernel)

theorem s1120 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [492487,131071,8191,1951,383,127], 86, 492487⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,492487,131071,8191,1951,383,127], 105, 524287⟩]
    (all_cons_true s1119 rfl) (by decide +kernel)

theorem s1180 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [262111,131071,98047,75181,15607,13], 96, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [499423,262111,131071,98047,75181,13], 101, 499423⟩, ⟨1, [524221,131071,98047,75181,15607,13], 97, 524221⟩, ⟨1, [524287,262111,131071,98047,75181,15607,13], 115, 524287⟩]
    (all_cons_true s1170 (all_cons_true s1175 (all_cons_true s1179 rfl))) (by decide +kernel)

theorem s1194 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [499423,131071,98047,75181,8191,13], 96, 499423⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,499423,131071,98047,75181,8191,13], 115, 524287⟩]
    (all_cons_true s1193 rfl) (by decide +kernel)

theorem s1200 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [405781,131071,98047,75181,8191], 92, 405781⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,405781,131071,98047,75181,8191], 111, 524287⟩]
    (all_cons_true s1199 rfl) (by decide +kernel)

theorem s1214 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [499423,16381,383,127,37,13], 68, 499423⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,499423,16381,383,127,37,13], 87, 524287⟩]
    (all_cons_true s1213 rfl) (by decide +kernel)

theorem s1241 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [131071,98047,9397,8191,1951,13], 85, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,131071,98047,9397,8191,1951,13], 104, 524287⟩, ⟨1, [249727,131071,98047,9397,8191,13], 92, 249727⟩, ⟨0, [196583,131071,98047,9397,1951,13], 88, 196583⟩, ⟨1, [262111,131071,98047,9397,1951,13], 90, 262111⟩]
    (all_cons_true s1236 (all_cons_true s1238 (all_cons_true s1239 (all_cons_true s1240 rfl)))) (by decide +kernel)

theorem s1257 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [16381,1951,383,127,37,13], 60, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [37591,16381,1951,383,13], 63, 37591⟩, ⟨0, [23087,16381,1951,383,127], 64, 23087⟩, ⟨0, [36767,16381,1951,127,37,13], 65, 36767⟩]
    (all_cons_true s1252 (all_cons_true s1255 (all_cons_true s1256 rfl))) (by decide +kernel)

theorem s1264 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [37591,24571,1951,383,13], 62, 37591⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [75181,24571,1951,383,13], 63, 75181⟩, ⟨0, [98047,37591,24571,1951,13], 70, 98047⟩]
    (all_cons_true s1262 (all_cons_true s1263 rfl)) (by decide +kernel)

theorem s1270 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [123127,6143,1951,383,127], 65, 123127⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,123127,6143,1951,383,127], 82, 131071⟩]
    (all_cons_true s1269 rfl) (by decide +kernel)

theorem s1282 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [98047,18793,15607,13], 59, 98047⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [131071,98047,18793,15607,13], 76, 131071⟩]
    (all_cons_true s1281 rfl) (by decide +kernel)

theorem s1291 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [7103,1951,383,127,13], 52, 7103⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [15607,7103,383,127,13], 55, 15607⟩]
    (all_cons_true s1290 rfl) (by decide +kernel)

end SevenSegments
