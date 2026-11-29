import HotMain0007
import HotMain0008
import HotMain0009
import HotMain0010
import HotMain0032
import HotMain0033
import HotMain0046
import HotMain0047
import HotMain0048
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s892 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [1015423,786431,524287,131071,9343,8191,3061,103], 129, 1015423⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,1015423,786431,524287,131071,9343,3061,103], 136, 1048447⟩]
    (all_cons_true s891 rfl) (by decide +kernel)

theorem s897 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [1015423,524287,131071,9343,8191,3061,103], 111, 1015423⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1048447,1015423,524287,131071,9343,3061,103], 118, 1048447⟩]
    (all_cons_true s896 rfl) (by decide +kernel)

theorem s920 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [131071,126943,16381,6143,3061,103,73], 94, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [210943,131071,126943,16381,6143,3061,73], 105, 210943⟩, ⟨0, [240607,131071,126943,16381,6143,3061], 99, 240607⟩]
    (all_cons_true s918 (all_cons_true s919 rfl)) (by decide +kernel)

theorem s934 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [24481,8191,4943,73,31], 60, 24481⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,24481,8191,4943,73,31], 77, 131071⟩]
    (all_cons_true s933 rfl) (by decide +kernel)

theorem s938 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [63487,12241,8191,4943,73], 70, 63487⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [79087,63487,12241,8191,73], 74, 79087⟩]
    (all_cons_true s937 rfl) (by decide +kernel)

theorem s946 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [9343,8191,6121,4943,31], 65, 9343⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [79087,9343,8191,6121,31], 69, 79087⟩]
    (all_cons_true s945 rfl) (by decide +kernel)

theorem s965 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [2031103,1048573,1048447,131071,823,383,73], 113, 2031103⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [16248823,1048573,1048447,131071,823,383,73], 116, 16248823⟩]
    (all_cons_true s964 rfl) (by decide +kernel)

theorem s982 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [1568767,1048447,524287,131071,3967,823,73], 115, 1568767⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1685503,1568767,1048447,524287,131071,3967,73], 126, 1685503⟩, ⟨1, [2096893,1568767,524287,131071,3967,823,73], 116, 2096893⟩, ⟨1, [2031103,1568767,1048447,524287,131071,823,73], 124, 2031103⟩]
    (all_cons_true s975 (all_cons_true s979 (all_cons_true s981 rfl))) (by decide +kernel)

theorem s993 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [1685503,1048447,524287,131071,3967,383,73], 114, 1685503⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [2031103,1685503,1048447,524287,131071,383,73], 123, 2031103⟩, ⟨1, [2096893,1685503,524287,131071,3967,383,73], 115, 2096893⟩]
    (all_cons_true s987 (all_cons_true s992 rfl)) (by decide +kernel)

theorem s997 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [2031103,1048447,524287,131071,823,383,73], 112, 2031103⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [2096893,2031103,524287,131071,823,383,73], 113, 2096893⟩]
    (all_cons_true s996 rfl) (by decide +kernel)

theorem s1002 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [1048573,786431,131071,8191,3967,823,383,73], 115, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4194271,1048573,786431,8191,3967,823,383,73], 120, 4194271⟩]
    (all_cons_true s1001 rfl) (by decide +kernel)

theorem s1013 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [1568767,1048573,131071,8191,3967,823,73], 109, 1568767⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1685503,1568767,1048573,131071,8191,3967,73], 120, 1685503⟩]
    (all_cons_true s1012 rfl) (by decide +kernel)

theorem s1017 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [1685503,1048573,131071,8191,3967,383,73], 108, 1685503⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [2031103,1685503,1048573,131071,8191,383,73], 117, 2031103⟩]
    (all_cons_true s1016 rfl) (by decide +kernel)

theorem s1036 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [524287,126943,8191,823,383,73], 84, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1048447,524287,126943,823,383,73], 91, 1048447⟩, ⟨0, [786431,524287,126943,8191,823,383,73], 102, 786431⟩]
    (all_cons_true s1034 (all_cons_true s1035 rfl)) (by decide +kernel)

theorem s1041 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [149503,8191,3967,823,383], 71, 149503⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,149503,8191,3967,823,383], 90, 524287⟩]
    (all_cons_true s1040 rfl) (by decide +kernel)

theorem s1059 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [8191,6143,823,383,73,31], 64, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16381,6143,823,383,73,31], 65, 16381⟩, ⟨0, [24571,8191,823,383,73,31], 66, 24571⟩]
    (all_cons_true s1056 (all_cons_true s1058 rfl)) (by decide +kernel)

theorem s1071 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [9343,8191,743,383,103], 60, 9343⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [98047,9343,8191,743,103], 68, 98047⟩, ⟨0, [131071,9343,8191,743,383,103], 77, 131071⟩]
    (all_cons_true s1069 (all_cons_true s1070 rfl)) (by decide +kernel)

theorem s1081 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [7927,6143,383,103,73], 56, 7927⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,7927,6143,383,103,73], 69, 8191⟩]
    (all_cons_true s1080 rfl) (by decide +kernel)

theorem s1095 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨1, [2096893,1048573,249727,131071,61561,383,127], 118, 2096893⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6291437,2096893,249727,131071,61561,383,127], 119, 6291437⟩]
    (all_cons_true s1094 rfl) (by decide +kernel)

theorem s1114 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [262111,131071,61561,1951,383,127], 88, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524221,131071,61561,1951,383,127], 89, 524221⟩, ⟨1, [492487,262111,131071,1951,383,127], 91, 492487⟩, ⟨1, [524287,262111,131071,61561,1951,383,127], 107, 524287⟩]
    (all_cons_true s1108 (all_cons_true s1111 (all_cons_true s1113 rfl))) (by decide +kernel)

theorem s1119 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [524287,492487,131071,8191,1951,383,127], 105, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [786431,524287,492487,131071,8191,1951,383,127], 123, 786431⟩, ⟨1, [1048447,524287,492487,131071,1951,383,127], 112, 1048447⟩]
    (all_cons_true s1117 (all_cons_true s1118 rfl)) (by decide +kernel)

theorem s1139 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [123121,8191,1951,383,127], 67, 123121⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [131071,123121,8191,1951,383,127], 84, 131071⟩, ⟨1, [246241,8191,1951,383,127], 68, 246241⟩, ⟨1, [262111,123121,1951,383,127], 72, 262111⟩, ⟨1, [249727,123121,8191,383,127], 74, 249727⟩, ⟨0, [196583,123121,1951,383,127], 70, 196583⟩]
    (all_cons_true s1129 (all_cons_true s1132 (all_cons_true s1134 (all_cons_true s1137 (all_cons_true s1138 rfl))))) (by decide +kernel)

theorem s1151 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [98047,30781,8191,1951,127], 73, 98047⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [131071,98047,30781,8191,1951,127], 90, 131071⟩]
    (all_cons_true s1150 rfl) (by decide +kernel)

theorem s1156 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [48767,30781,8191,1951,383], 72, 48767⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,48767,30781,8191,1951,383], 89, 131071⟩, ⟨0, [246247,48767,8191,1951,383], 75, 246247⟩]
    (all_cons_true s1154 (all_cons_true s1155 rfl)) (by decide +kernel)

theorem s1170 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [499423,262111,131071,98047,75181,13], 101, 499423⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,499423,262111,131071,98047,75181,13], 120, 524287⟩, ⟨1, [524221,499423,131071,98047,75181,13], 102, 524221⟩]
    (all_cons_true s1168 (all_cons_true s1169 rfl)) (by decide +kernel)

theorem s1175 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [524221,131071,98047,75181,15607,13], 97, 524221⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,524221,131071,98047,75181,15607,13], 116, 524287⟩]
    (all_cons_true s1174 rfl) (by decide +kernel)

theorem s1186 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [196583,131071,98047,75181,15607,13], 94, 196583⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,196583,131071,98047,75181,15607,13], 113, 524287⟩, ⟨0, [499423,196583,131071,98047,75181,13], 99, 499423⟩]
    (all_cons_true s1184 (all_cons_true s1185 rfl)) (by decide +kernel)

theorem s1193 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [524287,499423,131071,98047,75181,8191,13], 115, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [786431,524287,499423,131071,98047,75181,8191,13], 133, 786431⟩, ⟨1, [1048447,524287,499423,131071,98047,75181,13], 122, 1048447⟩]
    (all_cons_true s1189 (all_cons_true s1192 rfl)) (by decide +kernel)

theorem s1199 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [524287,405781,131071,98047,75181,8191], 111, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [811561,524287,131071,98047,75181,8191], 112, 811561⟩, ⟨1, [1048447,524287,405781,131071,98047,75181], 118, 1048447⟩]
    (all_cons_true s1197 (all_cons_true s1198 rfl)) (by decide +kernel)

theorem s1213 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [524287,499423,16381,383,127,37,13], 87, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1568767,524287,499423,16381,127,37,13], 99, 1568767⟩, ⟨0, [2996537,524287,16381,383,127,37,13], 88, 2996537⟩]
    (all_cons_true s1211 (all_cons_true s1212 rfl)) (by decide +kernel)

theorem s1223 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [23087,15607,8191,383,127], 66, 23087⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [92347,15607,8191,383,127], 68, 92347⟩]
    (all_cons_true s1222 rfl) (by decide +kernel)

theorem s1227 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [36767,15607,8191,127,37,13], 67, 36767⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [37591,36767,15607,8191,13], 70, 37591⟩]
    (all_cons_true s1226 rfl) (by decide +kernel)

theorem s1236 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [524287,131071,98047,9397,8191,1951,13], 104, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [786431,524287,131071,98047,9397,8191,1951,13], 122, 786431⟩, ⟨1, [1048447,524287,131071,98047,9397,1951,13], 111, 1048447⟩, ⟨0, [749183,524287,131071,98047,9397,8191,13], 111, 749183⟩]
    (all_cons_true s1232 (all_cons_true s1234 (all_cons_true s1235 rfl))) (by decide +kernel)

theorem s1252 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [37591,16381,1951,383,13], 63, 37591⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [59747,37591,16381,1951], 65, 59747⟩]
    (all_cons_true s1251 rfl) (by decide +kernel)

theorem s1262 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [75181,24571,1951,383,13], 63, 75181⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,75181,24571,1951,383,13], 80, 131071⟩]
    (all_cons_true s1261 rfl) (by decide +kernel)

theorem s1269 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [131071,123127,6143,1951,383,127], 82, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [249727,131071,123127,6143,383,127], 89, 249727⟩]
    (all_cons_true s1268 rfl) (by decide +kernel)

theorem s1276 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [15607,6143,383,127,37,13], 60, 15607⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [98047,15607,6143,127,37,13], 68, 98047⟩]
    (all_cons_true s1275 rfl) (by decide +kernel)

theorem s1281 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [131071,98047,18793,15607,13], 76, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [150343,131071,98047,15607,13], 79, 150343⟩]
    (all_cons_true s1280 rfl) (by decide +kernel)

theorem s1290 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [15607,7103,383,127,13], 55, 15607⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [28411,15607,383,127,13], 57, 28411⟩]
    (all_cons_true s1289 rfl) (by decide +kernel)

theorem s1296 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨1, [54493183,50200573,7995391,1048573,262111,131071,37591], 155, 54493183⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [67108351,54493183,50200573,7995391,1048573,262111,37591], 164, 67108351⟩]
    (all_cons_true s1295 rfl) (by decide +kernel)

end SevenSegments
