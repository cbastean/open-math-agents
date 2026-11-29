import HotMain0008
import HotMain0009
import HotMain0010
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s1062 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [8191,4937,383,73,31], 54, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [63487,8191,4937,383,73], 65, 63487⟩]
    (all_cons_true s1061 rfl) (by decide +kernel)

theorem s1065 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨1, [8191,823,383,73,31], 53, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [9343,8191,823,383,31], 60, 9343⟩]
    (all_cons_true s1064 rfl) (by decide +kernel)

theorem s1068 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [131071,98047,9343,8191,743,103], 85, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [190207,131071,98047,9343,8191,103], 93, 190207⟩]
    (all_cons_true s1067 rfl) (by decide +kernel)

theorem s1074 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [23773,8191,383,103,73], 58, 23773⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [240607,23773,8191,383], 63, 240607⟩, ⟨0, [262111,23773,383,103,73], 63, 262111⟩]
    (all_cons_true s1072 (all_cons_true s1073 rfl)) (by decide +kernel)

theorem s1079 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [9343,8191,7927,6143,383,103], 76, 9343⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16381,9343,7927,6143,383,103], 77, 16381⟩]
    (all_cons_true s1078 rfl) (by decide +kernel)

theorem s1086 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [1531,1487,103,73], 43, 1531⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,1531,1487,103,73], 56, 8191⟩]
    (all_cons_true s1085 rfl) (by decide +kernel)

theorem s1093 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [25100287,6291437,2096893,249727,131071,61561,127], 135, 25100287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [50200573,6291437,2096893,249727,131071,61561,127], 136, 50200573⟩]
    (all_cons_true s1092 rfl) (by decide +kernel)

theorem s1102 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [492487,249727,131071,8191,383,127], 93, 492487⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,492487,249727,131071,8191,383,127], 112, 524287⟩]
    (all_cons_true s1101 rfl) (by decide +kernel)

theorem s1107 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [524287,524221,131071,61561,1951,383,127], 108, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1568767,524287,524221,131071,61561,1951,127], 120, 1568767⟩, ⟨0, [2954927,524287,524221,131071,1951,383,127], 112, 2954927⟩]
    (all_cons_true s1105 (all_cons_true s1106 rfl)) (by decide +kernel)

theorem s1110 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [524287,492487,262111,131071,1951,383,127], 110, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1568767,524287,492487,262111,131071,1951,127], 122, 1568767⟩]
    (all_cons_true s1109 rfl) (by decide +kernel)

theorem s1113 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [524287,262111,131071,61561,1951,383,127], 107, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [780287,524287,262111,131071,61561,1951,383], 118, 780287⟩]
    (all_cons_true s1112 rfl) (by decide +kernel)

theorem s1116 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [1048447,786431,524287,492487,131071,1951,383,127], 130, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,1048447,786431,492487,131071,1951,383,127], 131, 1048573⟩]
    (all_cons_true s1115 rfl) (by decide +kernel)

theorem s1122 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [195071,131071,61561,8191,1951,383], 92, 195071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,195071,131071,61561,8191,1951,383], 111, 524287⟩]
    (all_cons_true s1121 rfl) (by decide +kernel)

theorem s1124 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [524287,196583,131071,61561,1951,383,127], 105, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,196583,131071,61561,1951,383,127], 106, 1048573⟩]
    (all_cons_true s1123 rfl) (by decide +kernel)

theorem s1128 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [4194271,123121,8191,1951,383,127], 89, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [15759487,4194271,8191,1951,383,127], 96, 15759487⟩]
    (all_cons_true s1127 rfl) (by decide +kernel)

theorem s1131 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [524287,246241,8191,1951,383,127], 87, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1048447,524287,246241,1951,383,127], 94, 1048447⟩]
    (all_cons_true s1130 rfl) (by decide +kernel)

theorem s1134 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [262111,123121,1951,383,127], 72, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,262111,123121,1951,383,127], 91, 524287⟩]
    (all_cons_true s1133 rfl) (by decide +kernel)

theorem s1136 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [524287,249727,123121,8191,383,127], 93, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1048447,524287,249727,123121,383,127], 100, 1048447⟩]
    (all_cons_true s1135 rfl) (by decide +kernel)

theorem s1142 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [98047,61561,8191,1951,127], 74, 98047⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [492487,98047,8191,1951,127], 77, 492487⟩, ⟨1, [262111,98047,61561,1951,127], 79, 262111⟩]
    (all_cons_true s1140 (all_cons_true s1141 rfl)) (by decide +kernel)

theorem s1144 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [249727,61561,8191,383,127], 73, 249727⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [262111,249727,61561,383,127], 78, 262111⟩]
    (all_cons_true s1143 rfl) (by decide +kernel)

theorem s1148 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [246247,131071,98047,8191,1951,127], 93, 246247⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [249727,246247,131071,98047,8191,127], 100, 249727⟩]
    (all_cons_true s1147 rfl) (by decide +kernel)

theorem s1153 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [524287,131071,48767,30781,8191,1951,383], 108, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,524287,131071,48767,30781,1951,383], 115, 1048447⟩]
    (all_cons_true s1152 rfl) (by decide +kernel)

theorem s1158 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [131071,30781,8191,1951,383,127], 82, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [246247,131071,8191,1951,383,127], 85, 246247⟩]
    (all_cons_true s1157 rfl) (by decide +kernel)

theorem s1161 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [524287,16381,15391,1951,383,127], 84, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1048573,16381,15391,1951,383,127], 85, 1048573⟩]
    (all_cons_true s1160 rfl) (by decide +kernel)

theorem s1166 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨1, [4194271,524287,499423,262111,98047,75181,13], 125, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [16777183,4194271,499423,262111,98047,75181,13], 130, 16777183⟩]
    (all_cons_true s1165 rfl) (by decide +kernel)

theorem s1172 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨1, [4194271,524287,524221,98047,75181,15607,13], 121, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [9623167,4194271,524287,524221,98047,15607,13], 128, 9623167⟩]
    (all_cons_true s1171 rfl) (by decide +kernel)

theorem s1177 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [786431,524287,262111,131071,98047,75181,15607,13], 133, 786431⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [2405791,786431,524287,262111,131071,98047,15607,13], 138, 2405791⟩]
    (all_cons_true s1176 rfl) (by decide +kernel)

theorem s1183 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [2405791,524287,196583,131071,98047,15607,13], 118, 2405791⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4194271,2405791,524287,196583,98047,15607,13], 123, 4194271⟩, ⟨0, [3145327,2405791,524287,131071,98047,15607,13], 122, 3145327⟩]
    (all_cons_true s1181 (all_cons_true s1182 rfl)) (by decide +kernel)

theorem s1188 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [1048447,786431,524287,499423,131071,98047,75181,13], 140, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,1048447,786431,499423,131071,98047,75181,13], 141, 1048573⟩]
    (all_cons_true s1187 rfl) (by decide +kernel)

theorem s1191 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨1, [1048573,1048447,499423,131071,98047,75181,13], 123, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [2096893,1048573,499423,131071,98047,75181,13], 124, 2096893⟩]
    (all_cons_true s1190 rfl) (by decide +kernel)

theorem s1196 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨1, [1048447,811561,524287,131071,98047,75181], 119, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [2096893,811561,524287,131071,98047,75181], 120, 2096893⟩]
    (all_cons_true s1195 rfl) (by decide +kernel)

theorem s1204 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [131071,75181,15607,8191,383,13], 83, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [262111,131071,75181,15607,383,13], 88, 262111⟩]
    (all_cons_true s1203 rfl) (by decide +kernel)

theorem s1209 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [16777183,1568767,499423,16381,127,37,13], 104, 16777183⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [33548287,16777183,1568767,499423,127,37,13], 115, 33548287⟩]
    (all_cons_true s1208 rfl) (by decide +kernel)

theorem s1216 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [405781,16381,383,127,37], 64, 405781⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,405781,16381,383,127,37], 83, 524287⟩]
    (all_cons_true s1215 rfl) (by decide +kernel)

theorem s1221 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [131071,92347,15607,8191,383,127], 85, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [499423,131071,92347,8191,383,127], 90, 499423⟩]
    (all_cons_true s1220 rfl) (by decide +kernel)

theorem s1225 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [131071,37591,36767,15607,8191,13], 87, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,131071,37591,36767,15607,8191,13], 106, 524287⟩]
    (all_cons_true s1224 rfl) (by decide +kernel)

theorem s1231 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [1048447,786431,524287,131071,98047,9397,1951,13], 129, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,1048447,786431,131071,98047,9397,1951,13], 130, 1048573⟩]
    (all_cons_true s1230 rfl) (by decide +kernel)

theorem s1234 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [1048447,524287,131071,98047,9397,1951,13], 111, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1048573,1048447,131071,98047,9397,1951,13], 112, 1048573⟩]
    (all_cons_true s1233 rfl) (by decide +kernel)

theorem s1238 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [249727,131071,98047,9397,8191,13], 92, 249727⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1048447,249727,131071,98047,9397,13], 99, 1048447⟩]
    (all_cons_true s1237 rfl) (by decide +kernel)

theorem s1247 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [131071,9397,8191,1951,383,13], 77, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [249727,131071,9397,8191,383,13], 84, 249727⟩, ⟨0, [225527,131071,8191,1951,383,13], 80, 225527⟩, ⟨0, [238991,131071,9397,8191,1951], 81, 238991⟩]
    (all_cons_true s1244 (all_cons_true s1245 (all_cons_true s1246 rfl))) (by decide +kernel)

end SevenSegments
