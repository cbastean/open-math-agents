import HotMain0001
import HotMain0003
import HotMain0005
import HotMain0006
import HotMain0008
import HotMain0009
import HotMain0010
import HotMain0011
import HotMain0014
import HotMain0015
import HotMain0016
import HotMain0018
import HotMain0029
import HotMain0031
import HotMain0032
import HotMain0033
import HotMain0045
import HotMain0046
import HotMain0049
import HotMain0051
import HotMain0055
import HotMain0056
import HotMain0057
import HotMain0058
import HotMain0059
import HotMain0063
import HotMain0069
import HotMain0070
import HotMain0071
import HotMain0078
import HotMain0079
import HotMain0081
import HotMain0082
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s99 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [149503,131071,16381,1663,191,127,31], 89, 149503⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [253951,149503,131071,16381,1663,191,127], 102, 253951⟩, ⟨1, [388111,149503,131071,16381,1663,31], 93, 388111⟩, ⟨1, [524287,149503,131071,16381,1663,191,127,31], 108, 524287⟩, ⟨0, [393143,149503,131071,1663,191,127,31], 92, 393143⟩]
    (all_cons_true s85 (all_cons_true s96 (all_cons_true s97 (all_cons_true s98 rfl)))) (by decide +kernel)

theorem s121 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [507901,388111,131071,16381,1663,73], 96, 507901⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,507901,388111,131071,16381,1663,73], 115, 524287⟩]
    (all_cons_true s120 rfl) (by decide +kernel)

theorem s190 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [195071,131071,16381,1663,191,73,31], 87, 195071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [253951,195071,131071,16381,1663,191,73], 100, 253951⟩]
    (all_cons_true s189 rfl) (by decide +kernel)

theorem s287 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [9931,9343,8191,6143,3967,127], 80, 9931⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [24571,9931,9343,8191,3967,127], 82, 24571⟩, ⟨0, [19861,9343,8191,6143,3967,127], 81, 19861⟩]
    (all_cons_true s281 (all_cons_true s286 rfl)) (by decide +kernel)

theorem s306 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [9931,8191,6143,3967,127,73], 73, 9931⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16381,9931,6143,3967,127,73], 74, 16381⟩, ⟨0, [18541,9931,8191,6143,3967], 74, 18541⟩]
    (all_cons_true s299 (all_cons_true s305 rfl)) (by decide +kernel)

theorem s340 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [8191,7933,6143,191,127,73,13], 72, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16381,7933,6143,191,127,73,13], 73, 16381⟩, ⟨0, [9343,8191,7933,6143,191,127,13], 79, 9343⟩, ⟨0, [9931,8191,7933,6143,127,73], 74, 9931⟩, ⟨0, [18541,8191,7933,6143,191,13], 73, 18541⟩]
    (all_cons_true s324 (all_cons_true s334 (all_cons_true s338 (all_cons_true s339 rfl)))) (by decide +kernel)

theorem s372 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [4583,3967,127,73,13], 50, 4583⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [7933,4583,127,73,13], 51, 7933⟩, ⟨0, [7591,4583,3967,127], 53, 7591⟩]
    (all_cons_true s369 (all_cons_true s371 rfl)) (by decide +kernel)

theorem s413 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨1, [3967,3301,191,73], 48, 3967⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [8191,3967,3301,191,73], 61, 8191⟩, ⟨1, [7933,3301,191,73], 49, 7933⟩, ⟨0, [6143,3967,3301,191,73], 59, 6143⟩]
    (all_cons_true s409 (all_cons_true s411 (all_cons_true s412 rfl))) (by decide +kernel)

theorem s423 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [52813,24571,9343,8191,191,31], 78, 52813⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,52813,24571,9343,8191,191,31], 95, 131071⟩]
    (all_cons_true s422 rfl) (by decide +kernel)

theorem s517 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [6121,1663,743,127,73], 55, 6121⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,6121,1663,743,127,73], 68, 8191⟩, ⟨0, [9343,6121,1663,743,127], 62, 9343⟩]
    (all_cons_true s512 (all_cons_true s516 rfl)) (by decide +kernel)

theorem s568 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [6121,3301,2971,73], 51, 6121⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,6121,3301,2971,73], 64, 8191⟩]
    (all_cons_true s567 rfl) (by decide +kernel)

theorem s595 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [3061,1523,991,73,13], 51, 3061⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6091,3061,991,73,13], 53, 6091⟩]
    (all_cons_true s594 rfl) (by decide +kernel)

theorem s627 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [6143,6121,1663,991,127,73], 68, 6143⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [7927,6143,6121,1663,127,73], 71, 7927⟩]
    (all_cons_true s626 rfl) (by decide +kernel)

theorem s655 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [3967,3061,1663,761,73], 59, 3967⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6121,3967,1663,761,73], 60, 6121⟩, ⟨0, [7933,3061,1663,761,73], 60, 7933⟩]
    (all_cons_true s651 (all_cons_true s654 rfl)) (by decide +kernel)

theorem s734 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [13183,12241,8191,6143,73,31], 73, 13183⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,13183,12241,8191,6143,73,31], 90, 131071⟩, ⟨0, [149503,13183,12241,8191,6143,31], 84, 149503⟩, ⟨0, [253951,13183,12241,8191,6143,73], 86, 253951⟩, ⟨0, [97927,13183,8191,6143,73,31], 76, 97927⟩]
    (all_cons_true s725 (all_cons_true s729 (all_cons_true s732 (all_cons_true s733 rfl)))) (by decide +kernel)

theorem s764 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [16381,12241,6143,103,73,31], 67, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [97927,16381,6143,103,73,31], 70, 97927⟩, ⟨0, [63487,16381,12241,6143,103,73], 78, 63487⟩, ⟨0, [131071,16381,12241,6143,103,73,31], 84, 131071⟩]
    (all_cons_true s746 (all_cons_true s755 (all_cons_true s763 rfl))) (by decide +kernel)

theorem s828 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [9343,8191,6121,103,31], 61, 9343⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [12241,9343,8191,103,31], 62, 12241⟩, ⟨0, [9887,9343,8191,6121,31], 66, 9887⟩]
    (all_cons_true s826 (all_cons_true s827 rfl)) (by decide +kernel)

theorem s888 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [6121,3967,103,73], 48, 6121⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [8191,6121,3967,103,73], 61, 8191⟩, ⟨1, [9343,6121,3967,103], 55, 9343⟩, ⟨1, [12241,3967,103,73], 49, 12241⟩, ⟨1, [7933,6121,103,73], 49, 7933⟩, ⟨0, [9887,6121,3967,73], 53, 9887⟩]
    (all_cons_true s869 (all_cons_true s878 (all_cons_true s882 (all_cons_true s884 (all_cons_true s887 rfl))))) (by decide +kernel)

theorem s915 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [7933,3061,103,73], 48, 7933⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [8191,7933,3061,103,73], 61, 8191⟩]
    (all_cons_true s914 rfl) (by decide +kernel)

theorem s1052 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨1, [3967,823,383,73], 47, 3967⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [8191,3967,823,383,73], 60, 8191⟩, ⟨1, [7933,823,383,73], 48, 7933⟩, ⟨1, [9343,3967,823,383], 54, 9343⟩]
    (all_cons_true s1048 (all_cons_true s1050 (all_cons_true s1051 rfl))) (by decide +kernel)

theorem s1146 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [61561,8191,1951,383,127], 66, 61561⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [131071,61561,8191,1951,383,127], 83, 131071⟩, ⟨1, [123121,8191,1951,383,127], 67, 123121⟩, ⟨1, [98047,61561,8191,1951,127], 74, 98047⟩, ⟨1, [249727,61561,8191,383,127], 73, 249727⟩, ⟨0, [195071,61561,8191,1951,383], 75, 195071⟩]
    (all_cons_true s1126 (all_cons_true s1139 (all_cons_true s1142 (all_cons_true s1144 (all_cons_true s1145 rfl))))) (by decide +kernel)

theorem s1229 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [15607,8191,383,127,37,13], 62, 15607⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [37591,15607,8191,383,13], 65, 37591⟩, ⟨1, [16381,15607,383,127,37,13], 63, 16381⟩, ⟨0, [23087,15607,8191,383,127], 66, 23087⟩, ⟨0, [36767,15607,8191,127,37,13], 67, 36767⟩, ⟨0, [29873,15607,8191,127,37], 63, 29873⟩]
    (all_cons_true s1207 (all_cons_true s1219 (all_cons_true s1223 (all_cons_true s1227 (all_cons_true s1228 rfl))))) (by decide +kernel)

theorem s1343 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [262111,131071,37591,1663,383,61], 86, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,262111,131071,37591,1663,383,61], 105, 524287⟩, ⟨1, [524221,131071,37591,1663,383,61], 87, 524221⟩, ⟨1, [499711,262111,131071,37591,1663,383], 99, 499711⟩, ⟨0, [374783,262111,131071,37591,1663,383], 97, 374783⟩]
    (all_cons_true s1334 (all_cons_true s1340 (all_cons_true s1341 (all_cons_true s1342 rfl)))) (by decide +kernel)

theorem s1612 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [6143,5843,1663,127,37], 57, 6143⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,6143,5843,1663,127,37], 70, 8191⟩]
    (all_cons_true s1611 rfl) (by decide +kernel)

theorem s1660 : ShapeChecker.valid (HotList128.window) (fun _ => true) 32 ⟨1, [443,127,61,13], 36, 443⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1951,443,127,13], 41, 1951⟩, ⟨1, [1663,443,127,61], 43, 1663⟩, ⟨0, [1523,443,61,13], 38, 1523⟩]
    (all_cons_true s1641 (all_cons_true s1658 (all_cons_true s1659 rfl))) (by decide +kernel)

theorem s1708 : ShapeChecker.valid (HotList128.window) (fun _ => true) 32 ⟨1, [887,127,61,13], 37, 887⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1523,887,61,13], 39, 1523⟩]
    (all_cons_true s1707 rfl) (by decide +kernel)

theorem s1769 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [524287,131071,24571,8191,823,61,37], 95, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [786271,524287,131071,8191,823,61,37], 100, 786271⟩, ⟨1, [974431,524287,131071,24571,8191,61], 100, 974431⟩, ⟨0, [786431,524287,131071,24571,8191,823,61,37], 113, 786431⟩, ⟨1, [1048447,524287,131071,24571,823,61,37], 102, 1048447⟩, ⟨0, [730823,524287,131071,24571,8191,61], 98, 730823⟩]
    (all_cons_true s1747 (all_cons_true s1760 (all_cons_true s1764 (all_cons_true s1767 (all_cons_true s1768 rfl))))) (by decide +kernel)

theorem s1835 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨1, [4937,61,37], 34, 4937⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [8191,4937,61,37], 47, 8191⟩]
    (all_cons_true s1834 rfl) (by decide +kernel)

theorem s1912 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [30781,12241,8191,991,751], 70, 30781⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [61561,12241,8191,991,751], 71, 61561⟩, ⟨0, [97927,30781,8191,991,751], 73, 97927⟩]
    (all_cons_true s1910 (all_cons_true s1911 rfl)) (by decide +kernel)

theorem s1955 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [6007,3967,3061,1663,37], 61, 6007⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6121,6007,3967,1663,37], 62, 6121⟩]
    (all_cons_true s1954 rfl) (by decide +kernel)

theorem s1999 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [823,383,191,127,37,31], 52, 823⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1531,823,191,127,37,31], 54, 1531⟩]
    (all_cons_true s1998 rfl) (by decide +kernel)

theorem s2013 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [8191,7927,7621,1531,191,127], 73, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16381,7927,7621,1531,191,127], 74, 16381⟩, ⟨0, [15241,8191,7927,1531,191,127], 74, 15241⟩]
    (all_cons_true s2008 (all_cons_true s2012 rfl)) (by decide +kernel)

theorem s2106 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [131071,115931,8191,1663,751,127,61], 89, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [499711,131071,115931,8191,1663,751,127], 102, 499711⟩, ⟨0, [524287,131071,115931,8191,1663,751,127,61], 108, 524287⟩]
    (all_cons_true s2098 (all_cons_true s2105 rfl)) (by decide +kernel)

theorem s2164 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [6143,4831,1663,751,127,61], 67, 6143⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [24571,4831,1663,751,127,61], 69, 24571⟩, ⟨0, [15493,6143,4831,1663,751], 68, 15493⟩]
    (all_cons_true s2162 (all_cons_true s2163 rfl)) (by decide +kernel)

theorem s2229 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [8191,6143,4831,1951,751,127,13], 78, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [24571,8191,4831,1951,751,127,13], 80, 24571⟩]
    (all_cons_true s2228 rfl) (by decide +kernel)

theorem s2242 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [48767,8191,6007,4831,1951,13], 77, 48767⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,48767,8191,6007,4831,1951,13], 94, 131071⟩]
    (all_cons_true s2241 rfl) (by decide +kernel)

theorem s2288 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [8191,3301,1951,751,151], 63, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [15607,8191,3301,751,151], 66, 15607⟩, ⟨1, [16381,3301,1951,751,151], 64, 16381⟩]
    (all_cons_true s2284 (all_cons_true s2287 rfl)) (by decide +kernel)

theorem s2305 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [3623,1951,751,127,13], 52, 3623⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,3623,1951,751,127,13], 65, 8191⟩]
    (all_cons_true s2304 rfl) (by decide +kernel)

theorem s2333 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [6143,6007,4831,3301,61], 64, 6143⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,6143,6007,4831,3301,61], 77, 8191⟩]
    (all_cons_true s2332 rfl) (by decide +kernel)

theorem s2348 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [26407,8191,1811,751,61], 63, 26407⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [52813,8191,1811,751,61], 64, 52813⟩]
    (all_cons_true s2347 rfl) (by decide +kernel)

end SevenSegments
