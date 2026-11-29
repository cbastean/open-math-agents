import HotMain0008
import HotMain0009
import HotMain0010
import HotMain0032
import HotMain0033
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s975 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [1685503,1568767,1048447,524287,131071,3967,73], 126, 1685503⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [4194271,1685503,1568767,1048447,524287,3967,73], 131, 4194271⟩]
    (all_cons_true s974 rfl) (by decide +kernel)

theorem s979 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [2096893,1568767,524287,131071,3967,823,73], 116, 2096893⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [4194271,2096893,1568767,524287,3967,823,73], 121, 4194271⟩]
    (all_cons_true s978 rfl) (by decide +kernel)

theorem s987 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [2031103,1685503,1048447,524287,131071,383,73], 123, 2031103⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [4194271,2031103,1685503,1048447,524287,383,73], 128, 4194271⟩, ⟨0, [3145721,2031103,1685503,1048447,131071,383,73], 124, 3145721⟩]
    (all_cons_true s985 (all_cons_true s986 rfl)) (by decide +kernel)

theorem s992 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [2096893,1685503,524287,131071,3967,383,73], 115, 2096893⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [4194271,2096893,1685503,524287,3967,383,73], 120, 4194271⟩]
    (all_cons_true s991 rfl) (by decide +kernel)

theorem s996 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [2096893,2031103,524287,131071,823,383,73], 113, 2096893⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [4194271,2096893,2031103,524287,823,383,73], 118, 4194271⟩]
    (all_cons_true s995 rfl) (by decide +kernel)

theorem s1001 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [4194271,1048573,786431,8191,3967,823,383,73], 120, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [33554167,1048573,786431,8191,3967,823,383,73], 123, 33554167⟩]
    (all_cons_true s1000 rfl) (by decide +kernel)

theorem s1012 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [1685503,1568767,1048573,131071,8191,3967,73], 120, 1685503⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [4194271,1685503,1568767,1048573,8191,3967,73], 125, 4194271⟩]
    (all_cons_true s1011 rfl) (by decide +kernel)

theorem s1016 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [2031103,1685503,1048573,131071,8191,383,73], 117, 2031103⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [4194271,2031103,1685503,1048573,8191,383,73], 122, 4194271⟩]
    (all_cons_true s1015 rfl) (by decide +kernel)

theorem s1027 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [262111,131071,3967,823,383,73], 82, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [2031103,262111,131071,823,383,73], 91, 2031103⟩, ⟨1, [1685503,262111,131071,3967,383,73], 93, 1685503⟩]
    (all_cons_true s1024 (all_cons_true s1026 rfl)) (by decide +kernel)

theorem s1034 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [1048447,524287,126943,823,383,73], 91, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1685503,1048447,524287,126943,383,73], 102, 1685503⟩, ⟨1, [1568767,1048447,524287,126943,823,73], 103, 1568767⟩]
    (all_cons_true s1032 (all_cons_true s1033 rfl)) (by decide +kernel)

theorem s1040 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [524287,149503,8191,3967,823,383], 90, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1048447,524287,149503,3967,823,383], 97, 1048447⟩]
    (all_cons_true s1039 rfl) (by decide +kernel)

theorem s1044 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [120157,8191,3967,383], 61, 120157⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,120157,8191,3967,383], 80, 524287⟩]
    (all_cons_true s1043 rfl) (by decide +kernel)

theorem s1056 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [16381,6143,823,383,73,31], 65, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [47491,16381,6143,823,73], 67, 47491⟩, ⟨0, [63487,16381,6143,823,383,73], 76, 63487⟩]
    (all_cons_true s1054 (all_cons_true s1055 rfl)) (by decide +kernel)

theorem s1063 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [4937,383,73,31], 41, 4937⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,4937,383,73,31], 54, 8191⟩]
    (all_cons_true s1062 rfl) (by decide +kernel)

theorem s1069 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [98047,9343,8191,743,103], 68, 98047⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,98047,9343,8191,743,103], 85, 131071⟩]
    (all_cons_true s1068 rfl) (by decide +kernel)

theorem s1075 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [11887,8191,383,103,73], 57, 11887⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [23773,8191,383,103,73], 58, 23773⟩]
    (all_cons_true s1074 rfl) (by decide +kernel)

theorem s1080 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [8191,7927,6143,383,103,73], 69, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [9343,8191,7927,6143,383,103], 76, 9343⟩]
    (all_cons_true s1079 rfl) (by decide +kernel)

theorem s1087 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [1487,383,103,73], 41, 1487⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1531,1487,103,73], 43, 1531⟩]
    (all_cons_true s1086 rfl) (by decide +kernel)

theorem s1094 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [6291437,2096893,249727,131071,61561,383,127], 119, 6291437⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [25100287,6291437,2096893,249727,131071,61561,127], 135, 25100287⟩]
    (all_cons_true s1093 rfl) (by decide +kernel)

theorem s1108 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [524221,131071,61561,1951,383,127], 89, 524221⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,524221,131071,61561,1951,383,127], 108, 524287⟩]
    (all_cons_true s1107 rfl) (by decide +kernel)

theorem s1111 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [492487,262111,131071,1951,383,127], 91, 492487⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,492487,262111,131071,1951,383,127], 110, 524287⟩]
    (all_cons_true s1110 rfl) (by decide +kernel)

theorem s1117 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [786431,524287,492487,131071,8191,1951,383,127], 123, 786431⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,786431,524287,492487,131071,1951,383,127], 130, 1048447⟩]
    (all_cons_true s1116 rfl) (by decide +kernel)

theorem s1125 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [196583,131071,61561,1951,383,127], 86, 196583⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,196583,131071,61561,1951,383,127], 105, 524287⟩]
    (all_cons_true s1124 rfl) (by decide +kernel)

theorem s1129 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [131071,123121,8191,1951,383,127], 84, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [4194271,123121,8191,1951,383,127], 89, 4194271⟩]
    (all_cons_true s1128 rfl) (by decide +kernel)

theorem s1132 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [246241,8191,1951,383,127], 68, 246241⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,246241,8191,1951,383,127], 87, 524287⟩]
    (all_cons_true s1131 rfl) (by decide +kernel)

theorem s1137 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [249727,123121,8191,383,127], 74, 249727⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,249727,123121,8191,383,127], 93, 524287⟩]
    (all_cons_true s1136 rfl) (by decide +kernel)

theorem s1150 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [131071,98047,30781,8191,1951,127], 90, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [246247,131071,98047,8191,1951,127], 93, 246247⟩, ⟨0, [195071,131071,98047,30781,8191,1951], 99, 195071⟩]
    (all_cons_true s1148 (all_cons_true s1149 rfl)) (by decide +kernel)

theorem s1154 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [131071,48767,30781,8191,1951,383], 89, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,131071,48767,30781,8191,1951,383], 108, 524287⟩]
    (all_cons_true s1153 rfl) (by decide +kernel)

theorem s1162 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [16381,15391,1951,383,127], 65, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,16381,15391,1951,383,127], 84, 524287⟩]
    (all_cons_true s1161 rfl) (by decide +kernel)

theorem s1168 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [524287,499423,262111,131071,98047,75181,13], 120, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [4194271,524287,499423,262111,98047,75181,13], 125, 4194271⟩, ⟨1, [9623167,524287,499423,262111,131071,98047,13], 127, 9623167⟩]
    (all_cons_true s1166 (all_cons_true s1167 rfl)) (by decide +kernel)

theorem s1174 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [524287,524221,131071,98047,75181,15607,13], 116, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [4194271,524287,524221,98047,75181,15607,13], 121, 4194271⟩, ⟨1, [2405791,524287,524221,131071,98047,15607,13], 121, 2405791⟩]
    (all_cons_true s1172 (all_cons_true s1173 rfl)) (by decide +kernel)

theorem s1179 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [524287,262111,131071,98047,75181,15607,13], 115, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [786431,524287,262111,131071,98047,75181,15607,13], 133, 786431⟩, ⟨1, [1048573,262111,131071,98047,75181,15607,13], 116, 1048573⟩]
    (all_cons_true s1177 (all_cons_true s1178 rfl)) (by decide +kernel)

theorem s1184 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [524287,196583,131071,98047,75181,15607,13], 113, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [2405791,524287,196583,131071,98047,15607,13], 118, 2405791⟩]
    (all_cons_true s1183 rfl) (by decide +kernel)

theorem s1189 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [786431,524287,499423,131071,98047,75181,8191,13], 133, 786431⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,786431,524287,499423,131071,98047,75181,13], 140, 1048447⟩]
    (all_cons_true s1188 rfl) (by decide +kernel)

theorem s1192 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [1048447,524287,499423,131071,98047,75181,13], 122, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1048573,1048447,499423,131071,98047,75181,13], 123, 1048573⟩]
    (all_cons_true s1191 rfl) (by decide +kernel)

theorem s1197 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [811561,524287,131071,98047,75181,8191], 112, 811561⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1048447,811561,524287,131071,98047,75181], 119, 1048447⟩]
    (all_cons_true s1196 rfl) (by decide +kernel)

theorem s1211 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [1568767,524287,499423,16381,127,37,13], 99, 1568767⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [16777183,1568767,499423,16381,127,37,13], 104, 16777183⟩, ⟨1, [15761407,1568767,524287,499423,16381,127], 114, 15761407⟩]
    (all_cons_true s1209 (all_cons_true s1210 rfl)) (by decide +kernel)

theorem s1222 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [92347,15607,8191,383,127], 68, 92347⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,92347,15607,8191,383,127], 85, 131071⟩]
    (all_cons_true s1221 rfl) (by decide +kernel)

theorem s1226 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [37591,36767,15607,8191,13], 70, 37591⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,37591,36767,15607,8191,13], 87, 131071⟩]
    (all_cons_true s1225 rfl) (by decide +kernel)

theorem s1232 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [786431,524287,131071,98047,9397,8191,1951,13], 122, 786431⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,786431,524287,131071,98047,9397,1951,13], 129, 1048447⟩]
    (all_cons_true s1231 rfl) (by decide +kernel)

end SevenSegments
