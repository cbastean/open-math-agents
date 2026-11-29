import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s1195 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨1, [2096893,811561,524287,131071,98047,75181], 120, 2096893⟩ = true := by decide +kernel

theorem s1198 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [1048447,524287,405781,131071,98047,75181], 118, 1048447⟩ = true := by decide +kernel

theorem s1203 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [262111,131071,75181,15607,383,13], 88, 262111⟩ = true := by decide +kernel

theorem s1206 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [59747,37591,15607,8191], 67, 59747⟩ = true := by decide +kernel

theorem s1208 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [33548287,16777183,1568767,499423,127,37,13], 115, 33548287⟩ = true := by decide +kernel

theorem s1210 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [15761407,1568767,524287,499423,16381,127], 114, 15761407⟩ = true := by decide +kernel

theorem s1212 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [2996537,524287,16381,383,127,37,13], 88, 2996537⟩ = true := by decide +kernel

theorem s1215 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [524287,405781,16381,383,127,37], 83, 524287⟩ = true := by decide +kernel

theorem s1217 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [524287,16381,15607,383,127,37,13], 82, 524287⟩ = true := by decide +kernel

theorem s1218 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [393143,15607,383,127,37,13], 66, 393143⟩ = true := by decide +kernel

theorem s1220 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [499423,131071,92347,8191,383,127], 90, 499423⟩ = true := by decide +kernel

theorem s1224 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [524287,131071,37591,36767,15607,8191,13], 106, 524287⟩ = true := by decide +kernel

theorem s1228 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [29873,15607,8191,127,37], 63, 29873⟩ = true := by decide +kernel

theorem s1230 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [1048573,1048447,786431,131071,98047,9397,1951,13], 130, 1048573⟩ = true := by decide +kernel

theorem s1233 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [1048573,1048447,131071,98047,9397,1951,13], 112, 1048573⟩ = true := by decide +kernel

theorem s1235 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [749183,524287,131071,98047,9397,8191,13], 111, 749183⟩ = true := by decide +kernel

theorem s1237 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [1048447,249727,131071,98047,9397,13], 99, 1048447⟩ = true := by decide +kernel

theorem s1239 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [196583,131071,98047,9397,1951,13], 88, 196583⟩ = true := by decide +kernel

theorem s1240 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [262111,131071,98047,9397,1951,13], 90, 262111⟩ = true := by decide +kernel

theorem s1242 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [249727,98047,9397,8191,13], 75, 249727⟩ = true := by decide +kernel

theorem s1244 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [249727,131071,9397,8191,383,13], 84, 249727⟩ = true := by decide +kernel

theorem s1245 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [225527,131071,8191,1951,383,13], 80, 225527⟩ = true := by decide +kernel

theorem s1246 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [238991,131071,9397,8191,1951], 81, 238991⟩ = true := by decide +kernel

theorem s1249 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [131071,75181,59747,16381,1951], 83, 131071⟩ = true := by decide +kernel

theorem s1253 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [131071,92347,16381,1951,383,127], 83, 131071⟩ = true := by decide +kernel

theorem s1256 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [36767,16381,1951,127,37,13], 65, 36767⟩ = true := by decide +kernel

theorem s1259 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [4194271,2405791,24571,1951,383,13], 90, 4194271⟩ = true := by decide +kernel

theorem s1263 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [98047,37591,24571,1951,13], 70, 98047⟩ = true := by decide +kernel

theorem s1266 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [1048573,249727,131071,123127,6143,383,127], 109, 1048573⟩ = true := by decide +kernel

theorem s1271 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [98047,15391,6143,1951,127], 70, 98047⟩ = true := by decide +kernel

theorem s1273 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [246271,131071,98047,15607,6143,127], 94, 246271⟩ = true := by decide +kernel

theorem s1278 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [1202743,524287,131071,98047,15607,13], 101, 1202743⟩ = true := by decide +kernel

theorem s1283 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [131071,18793,15607,383,13], 68, 131071⟩ = true := by decide +kernel

theorem s1287 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [499423,131071,28411,383,127,13], 79, 499423⟩ = true := by decide +kernel

theorem s1293 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨1, [307945471,255852511,67108351,54493183,50200573,1048573,262111], 182, 307945471⟩ = true := by decide +kernel

theorem s1299 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [54493183,15990781,1048573,262111,131071,37591,383], 139, 54493183⟩ = true := by decide +kernel

theorem s1300 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [25100287,15990781,1048573,262111,131071,37591,1663], 140, 25100287⟩ = true := by decide +kernel

theorem s1302 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [67108351,14434943,7995391,1048573,262111,1663,383], 139, 67108351⟩ = true := by decide +kernel

theorem s1305 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [163053823,67108351,4811647,1048573,262111,61], 130, 163053823⟩ = true := by decide +kernel

theorem s1306 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [100650623,67108351,4811647,1048573,1663,383,61], 129, 100650623⟩ = true := by decide +kernel

end SevenSegments
