import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s1096 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨1, [1568767,1048573,1048447,249727,131071,61561,127], 129, 1568767⟩ = true := by decide +kernel

theorem s1099 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [780287,524287,249727,131071,61561,8191,383], 120, 780287⟩ = true := by decide +kernel

theorem s1101 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [524287,492487,249727,131071,8191,383,127], 112, 524287⟩ = true := by decide +kernel

theorem s1103 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [262111,249727,131071,61561,383,127], 95, 262111⟩ = true := by decide +kernel

theorem s1105 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [1568767,524287,524221,131071,61561,1951,127], 120, 1568767⟩ = true := by decide +kernel

theorem s1106 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [2954927,524287,524221,131071,1951,383,127], 112, 2954927⟩ = true := by decide +kernel

theorem s1109 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [1568767,524287,492487,262111,131071,1951,127], 122, 1568767⟩ = true := by decide +kernel

theorem s1112 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [780287,524287,262111,131071,61561,1951,383], 118, 780287⟩ = true := by decide +kernel

theorem s1115 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [1048573,1048447,786431,492487,131071,1951,383,127], 131, 1048573⟩ = true := by decide +kernel

theorem s1118 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [1048447,524287,492487,131071,1951,383,127], 112, 1048447⟩ = true := by decide +kernel

theorem s1121 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [524287,195071,131071,61561,8191,1951,383], 111, 524287⟩ = true := by decide +kernel

theorem s1123 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [1048573,196583,131071,61561,1951,383,127], 106, 1048573⟩ = true := by decide +kernel

theorem s1127 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [15759487,4194271,8191,1951,383,127], 96, 15759487⟩ = true := by decide +kernel

theorem s1130 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [1048447,524287,246241,1951,383,127], 94, 1048447⟩ = true := by decide +kernel

theorem s1133 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [524287,262111,123121,1951,383,127], 91, 524287⟩ = true := by decide +kernel

theorem s1135 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [1048447,524287,249727,123121,383,127], 100, 1048447⟩ = true := by decide +kernel

theorem s1138 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [196583,123121,1951,383,127], 70, 196583⟩ = true := by decide +kernel

theorem s1140 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [492487,98047,8191,1951,127], 77, 492487⟩ = true := by decide +kernel

theorem s1141 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [262111,98047,61561,1951,127], 79, 262111⟩ = true := by decide +kernel

theorem s1143 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [262111,249727,61561,383,127], 78, 262111⟩ = true := by decide +kernel

theorem s1145 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [195071,61561,8191,1951,383], 75, 195071⟩ = true := by decide +kernel

theorem s1147 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [249727,246247,131071,98047,8191,127], 100, 249727⟩ = true := by decide +kernel

theorem s1149 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [195071,131071,98047,30781,8191,1951], 99, 195071⟩ = true := by decide +kernel

theorem s1152 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [1048447,524287,131071,48767,30781,1951,383], 115, 1048447⟩ = true := by decide +kernel

theorem s1155 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [246247,48767,8191,1951,383], 75, 246247⟩ = true := by decide +kernel

theorem s1157 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [246247,131071,8191,1951,383,127], 85, 246247⟩ = true := by decide +kernel

theorem s1160 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [1048573,16381,15391,1951,383,127], 85, 1048573⟩ = true := by decide +kernel

theorem s1163 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [48767,15391,8191,1951,383], 71, 48767⟩ = true := by decide +kernel

theorem s1165 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨1, [16777183,4194271,499423,262111,98047,75181,13], 130, 16777183⟩ = true := by decide +kernel

theorem s1167 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨1, [9623167,524287,499423,262111,131071,98047,13], 127, 9623167⟩ = true := by decide +kernel

theorem s1169 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [524221,499423,131071,98047,75181,13], 102, 524221⟩ = true := by decide +kernel

theorem s1171 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨1, [9623167,4194271,524287,524221,98047,15607,13], 128, 9623167⟩ = true := by decide +kernel

theorem s1173 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨1, [2405791,524287,524221,131071,98047,15607,13], 121, 2405791⟩ = true := by decide +kernel

theorem s1176 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [2405791,786431,524287,262111,131071,98047,15607,13], 138, 2405791⟩ = true := by decide +kernel

theorem s1178 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [1048573,262111,131071,98047,75181,15607,13], 116, 1048573⟩ = true := by decide +kernel

theorem s1181 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [4194271,2405791,524287,196583,98047,15607,13], 123, 4194271⟩ = true := by decide +kernel

theorem s1182 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [3145327,2405791,524287,131071,98047,15607,13], 122, 3145327⟩ = true := by decide +kernel

theorem s1185 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [499423,196583,131071,98047,75181,13], 99, 499423⟩ = true := by decide +kernel

theorem s1187 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [1048573,1048447,786431,499423,131071,98047,75181,13], 141, 1048573⟩ = true := by decide +kernel

theorem s1190 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨1, [2096893,1048573,499423,131071,98047,75181,13], 124, 2096893⟩ = true := by decide +kernel

end SevenSegments
