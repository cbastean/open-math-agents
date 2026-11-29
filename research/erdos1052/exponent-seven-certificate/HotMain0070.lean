import HotMain0006
import HotMain0007
import HotMain0008
import HotMain0010
import HotMain0012
import HotMain0013
import HotMain0014
import HotMain0031
import HotMain0032
import HotMain0033
import HotMain0034
import HotMain0046
import HotMain0048
import HotMain0049
import HotMain0057
import HotMain0058
import HotMain0064
import HotMain0065
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s752 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [391711,131071,63487,16381,6143,103,73], 100, 391711⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,391711,131071,63487,16381,6143,103,73], 119, 524287⟩]
    (all_cons_true s751 rfl) (by decide +kernel)

theorem s761 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [210943,149503,131071,16381,12241,6143,31], 106, 210943⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [253951,210943,149503,131071,16381,12241,6143], 119, 253951⟩]
    (all_cons_true s760 rfl) (by decide +kernel)

theorem s799 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [24571,9343,8191,6121,103,31], 74, 24571⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,24571,9343,8191,6121,103,31], 91, 131071⟩, ⟨0, [63487,24571,9343,8191,6121,103], 85, 63487⟩, ⟨0, [210943,24571,9343,8191,6121,31], 85, 210943⟩]
    (all_cons_true s795 (all_cons_true s797 (all_cons_true s798 rfl))) (by decide +kernel)

theorem s816 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [131071,16381,13183,12241,9343,31], 87, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,131071,16381,13183,12241,9343,31], 106, 524287⟩]
    (all_cons_true s815 rfl) (by decide +kernel)

theorem s845 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [131071,126943,16381,6121,103,73], 84, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [210943,131071,126943,16381,6121,73], 95, 210943⟩, ⟨1, [240607,131071,126943,16381,6121], 89, 240607⟩, ⟨1, [149503,131071,126943,16381,6121,103], 95, 149503⟩]
    (all_cons_true s838 (all_cons_true s841 (all_cons_true s844 rfl))) (by decide +kernel)

theorem s852 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [79103,16381,6121,3967,73], 70, 79103⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,79103,16381,6121,3967,73], 87, 131071⟩]
    (all_cons_true s851 rfl) (by decide +kernel)

theorem s878 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [9343,6121,3967,103], 55, 9343⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [12241,9343,3967,103], 56, 12241⟩]
    (all_cons_true s877 rfl) (by decide +kernel)

theorem s901 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [524287,131071,9343,8191,7933,3061,103], 104, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [786431,524287,131071,9343,8191,7933,3061,103], 122, 786431⟩, ⟨1, [1015423,524287,131071,9343,8191,3061,103], 111, 1015423⟩, ⟨0, [896927,524287,131071,8191,7933,3061,103], 109, 896927⟩, ⟨0, [587711,524287,131071,9343,8191,7933,103], 110, 587711⟩]
    (all_cons_true s893 (all_cons_true s897 (all_cons_true s899 (all_cons_true s900 rfl)))) (by decide +kernel)

theorem s922 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [16381,6143,3967,3061,103,73], 72, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [126943,16381,6143,3061,103,73], 77, 126943⟩]
    (all_cons_true s921 rfl) (by decide +kernel)

theorem s947 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [8191,6121,4943,73,31], 58, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [12241,8191,4943,73,31], 59, 12241⟩, ⟨0, [9343,8191,6121,4943,31], 65, 9343⟩]
    (all_cons_true s941 (all_cons_true s946 rfl)) (by decide +kernel)

theorem s998 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [1048447,524287,131071,3967,823,383,73], 103, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1048573,1048447,131071,3967,823,383,73], 104, 1048573⟩, ⟨1, [1568767,1048447,524287,131071,3967,823,73], 115, 1568767⟩, ⟨1, [1685503,1048447,524287,131071,3967,383,73], 114, 1685503⟩, ⟨1, [2031103,1048447,524287,131071,823,383,73], 112, 2031103⟩]
    (all_cons_true s971 (all_cons_true s982 (all_cons_true s993 (all_cons_true s997 rfl)))) (by decide +kernel)

theorem s1077 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [743,383,103,73], 40, 743⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,743,383,103,73], 53, 8191⟩]
    (all_cons_true s1076 rfl) (by decide +kernel)

theorem s1084 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨1, [991,383,103,73], 42, 991⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6143,991,383,103,73], 53, 6143⟩, ⟨0, [4943,991,383,73], 46, 4943⟩]
    (all_cons_true s1082 (all_cons_true s1083 rfl)) (by decide +kernel)

theorem s1098 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [1048447,524287,249727,131071,61561,383,127], 116, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1048573,1048447,249727,131071,61561,383,127], 117, 1048573⟩]
    (all_cons_true s1097 rfl) (by decide +kernel)

theorem s1201 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [131071,98047,75181,15607,8191,13], 91, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [262111,131071,98047,75181,15607,13], 96, 262111⟩, ⟨0, [196583,131071,98047,75181,15607,13], 94, 196583⟩, ⟨1, [499423,131071,98047,75181,8191,13], 96, 499423⟩, ⟨1, [405781,131071,98047,75181,8191], 92, 405781⟩]
    (all_cons_true s1180 (all_cons_true s1186 (all_cons_true s1194 (all_cons_true s1200 rfl)))) (by decide +kernel)

theorem s1219 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [16381,15607,383,127,37,13], 63, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [499423,16381,383,127,37,13], 68, 499423⟩, ⟨1, [405781,16381,383,127,37], 64, 405781⟩, ⟨1, [524287,16381,15607,383,127,37,13], 82, 524287⟩, ⟨0, [393143,15607,383,127,37,13], 66, 393143⟩]
    (all_cons_true s1214 (all_cons_true s1216 (all_cons_true s1217 (all_cons_true s1218 rfl)))) (by decide +kernel)

theorem s1243 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [98047,9397,8191,1951,13], 68, 98047⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [131071,98047,9397,8191,1951,13], 85, 131071⟩, ⟨1, [249727,98047,9397,8191,13], 75, 249727⟩]
    (all_cons_true s1241 (all_cons_true s1242 rfl)) (by decide +kernel)

theorem s1265 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [24571,1951,383,127,37,13], 59, 24571⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [37591,24571,1951,383,13], 62, 37591⟩]
    (all_cons_true s1264 rfl) (by decide +kernel)

theorem s1272 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [15391,6143,1951,383,127], 62, 15391⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [123127,6143,1951,383,127], 65, 123127⟩, ⟨0, [98047,15391,6143,1951,127], 70, 98047⟩]
    (all_cons_true s1270 (all_cons_true s1271 rfl)) (by decide +kernel)

theorem s1284 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [18793,15607,383,13], 51, 18793⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [98047,18793,15607,13], 59, 98047⟩, ⟨1, [131071,18793,15607,383,13], 68, 131071⟩]
    (all_cons_true s1282 (all_cons_true s1283 rfl)) (by decide +kernel)

theorem s1298 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [25100287,7995391,1048573,262111,131071,37591,1663], 139, 25100287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [50200573,7995391,1048573,262111,131071,37591,1663], 140, 50200573⟩]
    (all_cons_true s1297 rfl) (by decide +kernel)

theorem s1358 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [1048447,524287,499711,131071,37591,1663,383], 120, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1048573,1048447,499711,131071,37591,1663,383], 121, 1048573⟩, ⟨1, [1568767,1048447,524287,499711,131071,37591,1663], 132, 1568767⟩]
    (all_cons_true s1354 (all_cons_true s1357 rfl)) (by decide +kernel)

theorem s1411 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [131071,31231,8191,1663,383,127,37], 87, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1048447,131071,31231,1663,383,127,37], 94, 1048447⟩, ⟨1, [1568767,131071,31231,8191,1663,127,37], 99, 1568767⟩, ⟨0, [749543,131071,8191,1663,383,127,37], 90, 749543⟩, ⟨0, [786431,131071,31231,8191,1663,383,127,37], 105, 786431⟩]
    (all_cons_true s1407 (all_cons_true s1408 (all_cons_true s1409 (all_cons_true s1410 rfl)))) (by decide +kernel)

theorem s1431 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [499711,131071,36767,8191,1663,127,37], 96, 499711⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,499711,131071,36767,8191,1663,127,37], 115, 524287⟩]
    (all_cons_true s1430 rfl) (by decide +kernel)

theorem s1441 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [48767,8191,1663,383,61,37], 68, 48767⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [98047,48767,8191,1663,61,37], 76, 98047⟩, ⟨0, [131071,48767,8191,1663,383,61,37], 85, 131071⟩]
    (all_cons_true s1438 (all_cons_true s1440 rfl)) (by decide +kernel)

theorem s1472 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [131071,30781,1531,127,61], 66, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [246247,131071,1531,127,61], 69, 246247⟩, ⟨1, [499711,131071,30781,1531,127], 79, 499711⟩]
    (all_cons_true s1470 (all_cons_true s1471 rfl)) (by decide +kernel)

theorem s1498 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [16381,9187,127,61,37,13], 58, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [37591,16381,9187,61,13], 61, 37591⟩]
    (all_cons_true s1497 rfl) (by decide +kernel)

theorem s1513 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [8191,6143,3301,383,61,37], 66, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16381,6143,3301,383,61,37], 67, 16381⟩]
    (all_cons_true s1512 rfl) (by decide +kernel)

theorem s1525 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [1523,383,61,37,13], 43, 1523⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [15391,1523,383,61], 48, 15391⟩]
    (all_cons_true s1524 rfl) (by decide +kernel)

theorem s1543 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [131071,16381,887,487,127,13], 71, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,131071,16381,887,487,127,13], 90, 524287⟩, ⟨1, [810367,131071,16381,887,127], 78, 810367⟩]
    (all_cons_true s1541 (all_cons_true s1542 rfl)) (by decide +kernel)

theorem s1577 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [8191,6143,6091,487,37,13], 65, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [15391,8191,6143,6091,487], 70, 15391⟩]
    (all_cons_true s1576 rfl) (by decide +kernel)

theorem s1598 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [8191,4603,487,127,37,13], 59, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [15583,8191,4603,127,37,13], 64, 15583⟩, ⟨0, [16381,4603,487,127,37,13], 60, 16381⟩, ⟨0, [9397,8191,4603,487,13], 60, 9397⟩]
    (all_cons_true s1591 (all_cons_true s1596 (all_cons_true s1597 rfl))) (by decide +kernel)

theorem s1607 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [23371,18793,8191,6143,1663], 74, 23371⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [24571,23371,18793,8191,1663], 76, 24571⟩]
    (all_cons_true s1606 rfl) (by decide +kernel)

theorem s1626 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [15607,8191,3301,443], 58, 15607⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [26407,15607,8191,443], 61, 26407⟩, ⟨1, [16381,15607,3301,443], 59, 16381⟩]
    (all_cons_true s1622 (all_cons_true s1625 rfl)) (by decide +kernel)

theorem s1639 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [8191,2657,1951,127,13], 55, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [10627,8191,1951,127,13], 57, 10627⟩]
    (all_cons_true s1638 rfl) (by decide +kernel)

theorem s1647 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [8191,2657,1663,127,61], 57, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,8191,2657,1663,127,61], 74, 131071⟩]
    (all_cons_true s1646 rfl) (by decide +kernel)

theorem s1674 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [131071,37591,8191,311,61], 70, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [499711,131071,37591,8191,311], 83, 499711⟩, ⟨1, [524287,131071,37591,8191,311,61], 89, 524287⟩]
    (all_cons_true s1668 (all_cons_true s1673 rfl)) (by decide +kernel)

theorem s1696 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [1951,887,761,13], 43, 1951⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [3547,1951,761,13], 45, 3547⟩]
    (all_cons_true s1695 rfl) (by decide +kernel)

theorem s1704 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [3547,1951,1663,1523], 53, 3547⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,3547,1951,1663,1523], 66, 8191⟩]
    (all_cons_true s1703 rfl) (by decide +kernel)

theorem s1714 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [1867,127,61,37], 38, 1867⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1951,1867,127,37], 43, 1951⟩]
    (all_cons_true s1713 rfl) (by decide +kernel)

end SevenSegments
