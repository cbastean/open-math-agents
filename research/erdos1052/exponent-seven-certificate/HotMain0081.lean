import HotMain0005
import HotMain0006
import HotMain0007
import HotMain0008
import HotMain0010
import HotMain0011
import HotMain0012
import HotMain0013
import HotMain0016
import HotMain0028
import HotMain0029
import HotMain0030
import HotMain0032
import HotMain0033
import HotMain0034
import HotMain0035
import HotMain0036
import HotMain0044
import HotMain0046
import HotMain0047
import HotMain0049
import HotMain0056
import HotMain0057
import HotMain0058
import HotMain0063
import HotMain0064
import HotMain0065
import HotMain0069
import HotMain0071
import HotMain0074
import HotMain0075
import HotMain0078
import HotMain0079
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s85 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [253951,149503,131071,16381,1663,191,127], 102, 253951⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,253951,149503,131071,16381,1663,191,127], 121, 524287⟩, ⟨1, [507901,149503,131071,16381,1663,191,127], 103, 507901⟩, ⟨0, [786431,253951,149503,131071,16381,1663,191,127], 120, 786431⟩]
    (all_cons_true s76 (all_cons_true s82 (all_cons_true s84 rfl))) (by decide +kernel)

theorem s120 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [524287,507901,388111,131071,16381,1663,73], 115, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [776221,524287,507901,131071,16381,1663,73], 116, 776221⟩, ⟨0, [786431,524287,507901,388111,131071,16381,1663,73], 133, 786431⟩]
    (all_cons_true s116 (all_cons_true s119 rfl)) (by decide +kernel)

theorem s161 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [242797,131071,16381,191,127,31], 79, 242797⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [253951,242797,131071,16381,191,127], 92, 253951⟩, ⟨1, [388111,242797,131071,16381,31], 83, 388111⟩]
    (all_cons_true s152 (all_cons_true s160 rfl)) (by decide +kernel)

theorem s189 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [253951,195071,131071,16381,1663,191,73], 100, 253951⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,253951,195071,131071,16381,1663,191,73], 119, 524287⟩]
    (all_cons_true s188 rfl) (by decide +kernel)

theorem s256 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [18541,8191,1663,191,31], 61, 18541⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [63487,18541,8191,1663,191], 72, 63487⟩, ⟨0, [79823,18541,8191,191,31], 65, 79823⟩, ⟨0, [95231,18541,8191,1663,191], 71, 95231⟩, ⟨1, [131071,18541,8191,1663,191,31], 78, 131071⟩]
    (all_cons_true s244 (all_cons_true s250 (all_cons_true s253 (all_cons_true s255 rfl)))) (by decide +kernel)

theorem s281 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [24571,9931,9343,8191,3967,127], 82, 24571⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [126943,24571,9931,9343,8191,127], 87, 126943⟩]
    (all_cons_true s280 rfl) (by decide +kernel)

theorem s299 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [16381,9931,6143,3967,127,73], 74, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [18541,16381,9931,6143,3967], 75, 18541⟩]
    (all_cons_true s298 rfl) (by decide +kernel)

theorem s324 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [16381,7933,6143,191,127,73,13], 73, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [18541,16381,7933,6143,191,13], 74, 18541⟩, ⟨0, [24571,16381,7933,191,127,73,13], 75, 24571⟩]
    (all_cons_true s317 (all_cons_true s323 rfl)) (by decide +kernel)

theorem s369 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [7933,4583,127,73,13], 51, 7933⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,7933,4583,127,73,13], 64, 8191⟩]
    (all_cons_true s368 rfl) (by decide +kernel)

theorem s409 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [8191,3967,3301,191,73], 61, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [16381,3967,3301,191,73], 62, 16381⟩, ⟨1, [9343,8191,3967,3301,191], 68, 9343⟩, ⟨0, [23801,8191,3301,191,73], 62, 23801⟩]
    (all_cons_true s395 (all_cons_true s400 (all_cons_true s408 rfl))) (by decide +kernel)

theorem s422 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [131071,52813,24571,9343,8191,191,31], 95, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,131071,52813,24571,9343,8191,191,31], 114, 524287⟩]
    (all_cons_true s421 rfl) (by decide +kernel)

theorem s470 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [1523,191,73,31,13], 42, 1523⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,1523,191,73,31,13], 55, 8191⟩]
    (all_cons_true s469 rfl) (by decide +kernel)

theorem s512 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [8191,6121,1663,743,127,73], 68, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [9343,8191,6121,1663,743,127], 75, 9343⟩, ⟨0, [11887,8191,6121,1663,127,73], 72, 11887⟩, ⟨0, [12241,8191,1663,743,127,73], 69, 12241⟩]
    (all_cons_true s495 (all_cons_true s502 (all_cons_true s511 rfl))) (by decide +kernel)

theorem s567 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [8191,6121,3301,2971,73], 64, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [12241,8191,3301,2971,73], 65, 12241⟩, ⟨0, [9343,8191,6121,3301,2971], 71, 9343⟩, ⟨0, [16381,6121,3301,2971,73], 65, 16381⟩]
    (all_cons_true s553 (all_cons_true s558 (all_cons_true s566 rfl))) (by decide +kernel)

theorem s594 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [6091,3061,991,73,13], 53, 6091⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6121,6091,991,73,13], 54, 6121⟩]
    (all_cons_true s593 rfl) (by decide +kernel)

theorem s626 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [7927,6143,6121,1663,127,73], 71, 7927⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,7927,6143,6121,1663,127,73], 84, 8191⟩]
    (all_cons_true s625 rfl) (by decide +kernel)

theorem s651 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [6121,3967,1663,761,73], 60, 6121⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [12241,3967,1663,761,73], 61, 12241⟩, ⟨0, [9343,6121,3967,1663,761], 67, 9343⟩]
    (all_cons_true s648 (all_cons_true s650 rfl)) (by decide +kernel)

theorem s688 : ShapeChecker.valid (HotList128.window) (fun _ => true) 32 ⟨1, [311,127,73,31], 37, 311⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [383,311,127,73,31], 44, 383⟩]
    (all_cons_true s687 rfl) (by decide +kernel)

theorem s725 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [131071,13183,12241,8191,6143,73,31], 90, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [253951,131071,13183,12241,8191,6143,73], 103, 253951⟩, ⟨0, [391711,131071,13183,8191,6143,73,31], 95, 391711⟩, ⟨0, [262111,131071,13183,12241,6143,73,31], 95, 262111⟩, ⟨0, [524287,131071,13183,12241,8191,6143,73,31], 109, 524287⟩]
    (all_cons_true s706 (all_cons_true s720 (all_cons_true s723 (all_cons_true s724 rfl)))) (by decide +kernel)

theorem s746 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [97927,16381,6143,103,73,31], 70, 97927⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,97927,16381,6143,103,73,31], 87, 131071⟩]
    (all_cons_true s745 rfl) (by decide +kernel)

theorem s826 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [12241,9343,8191,103,31], 62, 12241⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [13183,12241,9343,8191,31], 69, 13183⟩]
    (all_cons_true s825 rfl) (by decide +kernel)

theorem s869 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [8191,6121,3967,103,73], 61, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [16381,6121,3967,103,73], 62, 16381⟩, ⟨1, [13183,8191,6121,3967,73], 68, 13183⟩, ⟨0, [23801,8191,6121,103,73], 62, 23801⟩, ⟨1, [12241,8191,3967,103,73], 62, 12241⟩]
    (all_cons_true s860 (all_cons_true s864 (all_cons_true s867 (all_cons_true s868 rfl)))) (by decide +kernel)

theorem s914 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [8191,7933,3061,103,73], 61, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [9343,8191,7933,3061,103], 68, 9343⟩, ⟨1, [13183,8191,7933,3061,73], 68, 13183⟩, ⟨0, [9887,8191,7933,3061,73], 66, 9887⟩]
    (all_cons_true s910 (all_cons_true s912 (all_cons_true s913 rfl))) (by decide +kernel)

theorem s1048 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [8191,3967,823,383,73], 60, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [131071,8191,3967,823,383,73], 77, 131071⟩, ⟨1, [126943,8191,823,383,73], 65, 126943⟩, ⟨1, [149503,8191,3967,823,383], 71, 149503⟩, ⟨1, [120157,8191,3967,383], 61, 120157⟩, ⟨1, [262111,3967,823,383,73], 65, 262111⟩, ⟨1, [98047,8191,3967,823,73], 68, 98047⟩]
    (all_cons_true s1030 (all_cons_true s1037 (all_cons_true s1041 (all_cons_true s1044 (all_cons_true s1046 (all_cons_true s1047 rfl)))))) (by decide +kernel)

theorem s1126 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [131071,61561,8191,1951,383,127], 83, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [249727,131071,61561,8191,383,127], 90, 249727⟩, ⟨1, [262111,131071,61561,1951,383,127], 88, 262111⟩, ⟨1, [492487,131071,8191,1951,383,127], 86, 492487⟩, ⟨0, [195071,131071,61561,8191,1951,383], 92, 195071⟩, ⟨0, [196583,131071,61561,1951,383,127], 86, 196583⟩]
    (all_cons_true s1104 (all_cons_true s1114 (all_cons_true s1120 (all_cons_true s1122 (all_cons_true s1125 rfl))))) (by decide +kernel)

theorem s1207 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [37591,15607,8191,383,13], 65, 37591⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [75181,15607,8191,383,13], 66, 75181⟩, ⟨0, [59747,37591,15607,8191], 67, 59747⟩]
    (all_cons_true s1205 (all_cons_true s1206 rfl)) (by decide +kernel)

theorem s1334 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [524287,262111,131071,37591,1663,383,61], 105, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1048573,262111,131071,37591,1663,383,61], 106, 1048573⟩, ⟨1, [1568767,524287,262111,131071,37591,1663,61], 117, 1568767⟩, ⟨1, [1495231,524287,262111,131071,37591,1663], 111, 1495231⟩, ⟨1, [3405823,524287,262111,131071,37591,383,61], 116, 3405823⟩, ⟨0, [3145721,262111,131071,37591,1663,383,61], 106, 3145721⟩]
    (all_cons_true s1315 (all_cons_true s1328 (all_cons_true s1331 (all_cons_true s1332 (all_cons_true s1333 rfl))))) (by decide +kernel)

theorem s1490 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨1, [1531,127,61,37,13], 43, 1531⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [15391,1531,127,61], 48, 15391⟩, ⟨0, [14207,1531,127,61,13], 50, 14207⟩, ⟨0, [18371,127,61,37,13], 45, 18371⟩, ⟨1, [9397,1531,61,13], 44, 9397⟩, ⟨1, [15493,1531,37,13], 44, 15493⟩, ⟨1, [31231,1531,127,37,13], 52, 31231⟩]
    (all_cons_true s1478 (all_cons_true s1483 (all_cons_true s1485 (all_cons_true s1487 (all_cons_true s1488 (all_cons_true s1489 rfl)))))) (by decide +kernel)

theorem s1507 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [2297,127,61,37,13], 42, 2297⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,2297,127,61,37,13], 55, 8191⟩, ⟨0, [6343,2297,127,37], 45, 6343⟩]
    (all_cons_true s1505 (all_cons_true s1506 rfl)) (by decide +kernel)

theorem s1569 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨1, [887,487,127,13], 40, 887⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [8191,887,487,127,13], 53, 8191⟩, ⟨0, [6143,887,487,127,13], 51, 6143⟩]
    (all_cons_true s1566 (all_cons_true s1568 rfl)) (by decide +kernel)

theorem s1586 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨1, [1523,487,37,13], 39, 1523⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [6091,487,37,13], 41, 6091⟩, ⟨1, [3847,1523,487], 42, 3847⟩, ⟨0, [5843,1523,37,13], 41, 5843⟩]
    (all_cons_true s1579 (all_cons_true s1581 (all_cons_true s1585 rfl))) (by decide +kernel)

theorem s1611 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [8191,6143,5843,1663,127,37], 70, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [9397,8191,6143,5843,1663], 71, 9397⟩]
    (all_cons_true s1610 rfl) (by decide +kernel)

theorem s1641 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨1, [1951,443,127,13], 41, 1951⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [3301,1951,443], 42, 3301⟩, ⟨0, [2657,1951,127,13], 42, 2657⟩]
    (all_cons_true s1633 (all_cons_true s1640 rfl)) (by decide +kernel)

theorem s1688 : ShapeChecker.valid (HotList128.window) (fun _ => true) 32 ⟨1, [311,127,61,37], 37, 311⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [8191,311,127,61,37], 50, 8191⟩]
    (all_cons_true s1687 rfl) (by decide +kernel)

theorem s1707 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [1523,887,61,13], 39, 1523⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1663,1523,887,61], 46, 1663⟩]
    (all_cons_true s1706 rfl) (by decide +kernel)

theorem s1747 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [786271,524287,131071,8191,823,61,37], 100, 786271⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1048447,786271,524287,131071,823,61,37], 107, 1048447⟩, ⟨1, [974431,786271,524287,131071,8191,61], 105, 974431⟩, ⟨0, [786431,786271,524287,131071,8191,823,61,37], 118, 786431⟩]
    (all_cons_true s1736 (all_cons_true s1743 (all_cons_true s1746 rfl))) (by decide +kernel)

theorem s1834 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨1, [8191,4937,61,37], 47, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [131071,8191,4937,61,37], 64, 131071⟩, ⟨1, [262111,4937,61,37], 52, 262111⟩]
    (all_cons_true s1832 (all_cons_true s1833 rfl)) (by decide +kernel)

theorem s1869 : ShapeChecker.valid (HotList128.window) (fun _ => true) 32 ⟨1, [887,103,61], 33, 887⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [3547,103,61], 35, 3547⟩, ⟨0, [6143,887,103,61], 44, 6143⟩, ⟨0, [4943,887,61], 37, 4943⟩]
    (all_cons_true s1855 (all_cons_true s1860 (all_cons_true s1868 rfl))) (by decide +kernel)

theorem s1886 : ShapeChecker.valid (HotList128.window) (fun _ => true) 33 ⟨1, [191,61,37,13], 33, 191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [383,191,61,37,13], 40, 383⟩]
    (all_cons_true s1885 rfl) (by decide +kernel)

theorem s1910 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [61561,12241,8191,991,751], 71, 61561⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,61561,12241,8191,991,751], 88, 131071⟩, ⟨0, [123121,12241,8191,991,751], 72, 123121⟩, ⟨0, [262111,61561,12241,991,751], 76, 262111⟩]
    (all_cons_true s1904 (all_cons_true s1908 (all_cons_true s1909 rfl))) (by decide +kernel)

end SevenSegments
