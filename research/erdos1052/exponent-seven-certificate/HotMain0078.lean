import HotMain0001
import HotMain0002
import HotMain0004
import HotMain0006
import HotMain0007
import HotMain0008
import HotMain0009
import HotMain0028
import HotMain0029
import HotMain0031
import HotMain0032
import HotMain0033
import HotMain0034
import HotMain0044
import HotMain0045
import HotMain0046
import HotMain0047
import HotMain0048
import HotMain0055
import HotMain0056
import HotMain0063
import HotMain0064
import HotMain0069
import HotMain0070
import HotMain0074
import HotMain0075
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s76 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [524287,253951,149503,131071,16381,1663,191,127], 121, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [4194271,524287,253951,149503,16381,1663,191,127], 126, 4194271⟩, ⟨1, [3405823,524287,253951,149503,131071,16381,191,127], 132, 3405823⟩, ⟨1, [8126431,524287,149503,131071,16381,1663,191,127], 126, 8126431⟩, ⟨0, [4657343,524287,253951,149503,131071,16381,1663], 127, 4657343⟩, ⟨0, [3145721,253951,149503,131071,16381,1663,191,127], 122, 3145721⟩, ⟨1, [6758431,524287,253951,149503,131071,16381,191], 126, 6758431⟩, ⟨0, [3047411,524287,149503,131071,16381,1663,191,127], 123, 3047411⟩]
    (all_cons_true s51 (all_cons_true s64 (all_cons_true s68 (all_cons_true s71 (all_cons_true s73 (all_cons_true s74 (all_cons_true s75 rfl))))))) (by decide +kernel)

theorem s116 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [776221,524287,507901,131071,16381,1663,73], 116, 776221⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1048573,776221,507901,131071,16381,1663,73], 117, 1048573⟩]
    (all_cons_true s115 rfl) (by decide +kernel)

theorem s152 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [253951,242797,131071,16381,191,127], 92, 253951⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [388111,253951,242797,131071,16381], 96, 388111⟩, ⟨1, [507901,242797,131071,16381,191,127], 93, 507901⟩, ⟨1, [485593,253951,131071,16381,191,127], 93, 485593⟩, ⟨0, [393143,253951,242797,131071,191,127], 95, 393143⟩]
    (all_cons_true s143 (all_cons_true s148 (all_cons_true s150 (all_cons_true s151 rfl)))) (by decide +kernel)

theorem s160 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [388111,242797,131071,16381,31], 83, 388111⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [485593,388111,131071,16381,31], 84, 485593⟩]
    (all_cons_true s159 rfl) (by decide +kernel)

theorem s179 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [223087,131071,16381,1663,127,31], 82, 223087⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [253951,223087,131071,16381,1663,127], 95, 253951⟩]
    (all_cons_true s178 rfl) (by decide +kernel)

theorem s188 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [524287,253951,195071,131071,16381,1663,191,73], 119, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,253951,195071,131071,16381,1663,191,73], 120, 1048573⟩, ⟨0, [892351,524287,253951,195071,131071,16381,1663], 125, 892351⟩]
    (all_cons_true s186 (all_cons_true s187 rfl)) (by decide +kernel)

theorem s244 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [63487,18541,8191,1663,191], 72, 63487⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [131071,63487,18541,8191,1663,191], 89, 131071⟩]
    (all_cons_true s243 rfl) (by decide +kernel)

theorem s280 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [126943,24571,9931,9343,8191,127], 87, 126943⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,126943,24571,9931,9343,8191,127], 104, 131071⟩]
    (all_cons_true s279 rfl) (by decide +kernel)

theorem s298 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [18541,16381,9931,6143,3967], 75, 18541⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [24571,18541,16381,9931,3967], 77, 24571⟩]
    (all_cons_true s297 rfl) (by decide +kernel)

theorem s317 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [18541,16381,7933,6143,191,13], 74, 18541⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [63463,18541,16381,6143,191,13], 77, 63463⟩]
    (all_cons_true s316 rfl) (by decide +kernel)

theorem s334 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [9343,8191,7933,6143,191,127,13], 79, 9343⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [63463,9343,8191,6143,191,127,13], 82, 63463⟩, ⟨0, [39727,9343,8191,7933,6143,127], 83, 39727⟩]
    (all_cons_true s331 (all_cons_true s333 rfl)) (by decide +kernel)

theorem s354 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [7591,6143,3967,191,127], 61, 7591⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [7933,7591,6143,191,127], 62, 7933⟩, ⟨0, [8191,7591,6143,3967,191,127], 74, 8191⟩]
    (all_cons_true s346 (all_cons_true s353 rfl)) (by decide +kernel)

theorem s368 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [8191,7933,4583,127,73,13], 64, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16381,7933,4583,127,73,13], 65, 16381⟩, ⟨0, [18541,8191,7933,4583,13], 65, 18541⟩]
    (all_cons_true s363 (all_cons_true s367 rfl)) (by decide +kernel)

theorem s395 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [16381,3967,3301,191,73], 62, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [26407,16381,3967,191,73], 65, 26407⟩]
    (all_cons_true s394 rfl) (by decide +kernel)

theorem s408 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [23801,8191,3301,191,73], 62, 23801⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [26407,23801,8191,191,73], 65, 26407⟩]
    (all_cons_true s407 rfl) (by decide +kernel)

theorem s421 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [524287,131071,52813,24571,9343,8191,191,31], 114, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [786271,524287,131071,52813,9343,8191,191,31], 119, 786271⟩]
    (all_cons_true s420 rfl) (by decide +kernel)

theorem s469 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [8191,1523,191,73,31,13], 55, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,8191,1523,191,73,31,13], 72, 131071⟩, ⟨0, [63487,8191,1523,191,73,13], 66, 63487⟩, ⟨0, [149503,8191,1523,191,31,13], 66, 149503⟩]
    (all_cons_true s463 (all_cons_true s467 (all_cons_true s468 rfl))) (by decide +kernel)

theorem s495 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [9343,8191,6121,1663,743,127], 75, 9343⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [12241,9343,8191,1663,743,127], 76, 12241⟩, ⟨0, [11887,9343,8191,6121,1663,127], 79, 11887⟩]
    (all_cons_true s486 (all_cons_true s494 rfl)) (by decide +kernel)

theorem s530 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [2971,1663,1531,127,73], 55, 2971⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [3061,2971,1663,127,73], 56, 3061⟩]
    (all_cons_true s529 rfl) (by decide +kernel)

theorem s553 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [12241,8191,3301,2971,73], 65, 12241⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [26407,12241,8191,2971,73], 68, 26407⟩, ⟨0, [16381,12241,3301,2971,73], 66, 16381⟩, ⟨0, [23767,12241,8191,3301,73], 68, 23767⟩, ⟨0, [24481,8191,3301,2971,73], 66, 24481⟩]
    (all_cons_true s544 (all_cons_true s548 (all_cons_true s551 (all_cons_true s552 rfl)))) (by decide +kernel)

theorem s566 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [16381,6121,3301,2971,73], 65, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [23767,16381,6121,3301,73], 68, 23767⟩]
    (all_cons_true s565 rfl) (by decide +kernel)

theorem s593 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [6121,6091,991,73,13], 54, 6121⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [7927,6121,6091,73,13], 57, 7927⟩, ⟨0, [7591,6121,6091,991], 57, 7591⟩]
    (all_cons_true s587 (all_cons_true s592 rfl)) (by decide +kernel)

theorem s625 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [8191,7927,6143,6121,1663,127,73], 84, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [9343,8191,7927,6143,6121,1663,127], 91, 9343⟩, ⟨0, [12241,8191,7927,6143,1663,127,73], 85, 12241⟩]
    (all_cons_true s619 (all_cons_true s624 rfl)) (by decide +kernel)

theorem s648 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [12241,3967,1663,761,73], 61, 12241⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [97927,3967,1663,761,73], 64, 97927⟩, ⟨0, [126943,12241,1663,761,73], 66, 126943⟩]
    (all_cons_true s640 (all_cons_true s647 rfl)) (by decide +kernel)

theorem s687 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [383,311,127,73,31], 44, 383⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,383,311,127,73,31], 57, 8191⟩]
    (all_cons_true s686 rfl) (by decide +kernel)

theorem s706 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [253951,131071,13183,12241,8191,6143,73], 103, 253951⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,253951,131071,13183,12241,8191,6143,73], 122, 524287⟩, ⟨0, [391711,253951,131071,13183,8191,6143,73], 108, 391711⟩, ⟨0, [507901,131071,13183,12241,8191,6143,73], 104, 507901⟩]
    (all_cons_true s701 (all_cons_true s703 (all_cons_true s705 rfl))) (by decide +kernel)

theorem s745 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [131071,97927,16381,6143,103,73,31], 87, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [210943,131071,97927,16381,6143,73,31], 98, 210943⟩, ⟨0, [240607,131071,97927,16381,6143,31], 92, 240607⟩]
    (all_cons_true s741 (all_cons_true s744 rfl)) (by decide +kernel)

theorem s755 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [63487,16381,12241,6143,103,73], 78, 63487⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,63487,16381,12241,6143,103,73], 95, 131071⟩]
    (all_cons_true s754 rfl) (by decide +kernel)

theorem s763 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [131071,16381,12241,6143,103,73,31], 84, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [149503,131071,16381,12241,6143,103,31], 95, 149503⟩]
    (all_cons_true s762 rfl) (by decide +kernel)

theorem s825 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [13183,12241,9343,8191,31], 69, 13183⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [16381,13183,12241,9343,31], 70, 16381⟩, ⟨1, [24481,13183,9343,8191,31], 70, 24481⟩]
    (all_cons_true s821 (all_cons_true s824 rfl)) (by decide +kernel)

theorem s860 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [16381,6121,3967,103,73], 62, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [126943,16381,6121,103,73], 67, 126943⟩, ⟨0, [79103,16381,6121,3967,73], 70, 79103⟩, ⟨1, [131071,16381,6121,3967,103,73], 79, 131071⟩, ⟨0, [90227,16381,6121,3967], 64, 90227⟩]
    (all_cons_true s846 (all_cons_true s852 (all_cons_true s858 (all_cons_true s859 rfl)))) (by decide +kernel)

theorem s910 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [9343,8191,7933,3061,103], 68, 9343⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [131071,9343,8191,7933,3061,103], 85, 131071⟩, ⟨1, [210943,9343,8191,7933,3061], 79, 210943⟩, ⟨1, [262111,9343,7933,3061,103], 73, 262111⟩]
    (all_cons_true s906 (all_cons_true s908 (all_cons_true s909 rfl))) (by decide +kernel)

theorem s926 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [6143,3967,3061,103,73], 58, 6143⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,6143,3967,3061,103,73], 71, 8191⟩]
    (all_cons_true s925 rfl) (by decide +kernel)

theorem s949 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [4943,3061,73,31], 44, 4943⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6121,4943,73,31], 45, 6121⟩]
    (all_cons_true s948 rfl) (by decide +kernel)

theorem s1030 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [131071,8191,3967,823,383,73], 77, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,131071,8191,3967,823,383,73], 96, 524287⟩, ⟨1, [262111,131071,3967,823,383,73], 82, 262111⟩, ⟨0, [786431,131071,8191,3967,823,383,73], 95, 786431⟩, ⟨0, [316031,131071,8191,3967,383,73], 84, 316031⟩]
    (all_cons_true s1022 (all_cons_true s1027 (all_cons_true s1028 (all_cons_true s1029 rfl)))) (by decide +kernel)

theorem s1104 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [249727,131071,61561,8191,383,127], 90, 249727⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,249727,131071,61561,8191,383,127], 109, 524287⟩, ⟨1, [492487,249727,131071,8191,383,127], 93, 492487⟩, ⟨1, [262111,249727,131071,61561,383,127], 95, 262111⟩]
    (all_cons_true s1100 (all_cons_true s1102 (all_cons_true s1103 rfl))) (by decide +kernel)

theorem s1205 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [75181,15607,8191,383,13], 66, 75181⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [98047,75181,15607,8191,13], 74, 98047⟩, ⟨1, [131071,75181,15607,8191,383,13], 83, 131071⟩]
    (all_cons_true s1202 (all_cons_true s1204 rfl)) (by decide +kernel)

theorem s1286 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨1, [9397,1951,383,13], 47, 9397⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [15607,9397,383,13], 50, 15607⟩]
    (all_cons_true s1285 rfl) (by decide +kernel)

theorem s1315 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [1048573,262111,131071,37591,1663,383,61], 106, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [7995391,1048573,262111,131071,37591,1663,383], 123, 7995391⟩, ⟨1, [4811647,1048573,262111,131071,1663,383,61], 113, 4811647⟩, ⟨0, [6291437,262111,131071,37591,1663,383,61], 107, 6291437⟩]
    (all_cons_true s1304 (all_cons_true s1312 (all_cons_true s1314 rfl))) (by decide +kernel)

theorem s1364 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [499711,131071,37591,8191,1663,383], 94, 499711⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,499711,131071,37591,8191,1663,383], 113, 524287⟩]
    (all_cons_true s1363 rfl) (by decide +kernel)

end SevenSegments
