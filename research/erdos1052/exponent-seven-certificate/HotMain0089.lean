import HotMain0012
import HotMain0014
import HotMain0029
import HotMain0034
import HotMain0036
import HotMain0040
import HotMain0046
import HotMain0049
import HotMain0050
import HotMain0054
import HotMain0059
import HotMain0060
import HotMain0064
import HotMain0065
import HotMain0067
import HotMain0070
import HotMain0075
import HotMain0076
import HotMain0078
import HotMain0079
import HotMain0081
import HotMain0082
import HotMain0084
import HotMain0086
import HotMain0088
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s191 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [131071,16381,1663,191,127,73,31], 78, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [149503,131071,16381,1663,191,127,31], 89, 149503⟩, ⟨1, [253951,131071,16381,1663,191,127,73], 91, 253951⟩, ⟨1, [242797,131071,16381,191,127,31], 79, 242797⟩, ⟨1, [223087,131071,16381,1663,127,31], 82, 223087⟩, ⟨0, [195071,131071,16381,1663,191,73,31], 87, 195071⟩]
    (all_cons_true s99 (all_cons_true s131 (all_cons_true s161 (all_cons_true s179 (all_cons_true s190 rfl))))) (by decide +kernel)

theorem s355 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [6143,3967,191,127,73,13], 58, 6143⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,6143,3967,191,127,73,13], 71, 8191⟩, ⟨0, [7933,6143,191,127,73,13], 59, 7933⟩, ⟨0, [7591,6143,3967,191,127], 61, 7591⟩]
    (all_cons_true s307 (all_cons_true s341 (all_cons_true s354 rfl))) (by decide +kernel)

theorem s428 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [9343,8191,6143,3301,191,31], 72, 9343⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [24571,9343,8191,3301,191,31], 74, 24571⟩, ⟨0, [16381,9343,6143,3301,191,31], 73, 16381⟩]
    (all_cons_true s425 (all_cons_true s427 rfl)) (by decide +kernel)

theorem s571 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [2971,1531,127,73,13], 48, 2971⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [3061,2971,127,73,13], 49, 3061⟩]
    (all_cons_true s570 rfl) (by decide +kernel)

theorem s630 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [1663,1531,991,127,73], 55, 1663⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [3061,1663,991,127,73], 56, 3061⟩]
    (all_cons_true s629 rfl) (by decide +kernel)

theorem s664 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [1531,761,73,31,13], 44, 1531⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1663,1531,761,73,31], 51, 1663⟩]
    (all_cons_true s663 rfl) (by decide +kernel)

theorem s807 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [6143,6121,103,73,31], 52, 6143⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,6143,6121,103,73,31], 65, 8191⟩, ⟨0, [9343,6143,6121,103,31], 59, 9343⟩]
    (all_cons_true s803 (all_cons_true s806 rfl)) (by decide +kernel)

theorem s1258 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨1, [8191,1951,383,127,37,13], 59, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [15391,8191,1951,383,127], 64, 15391⟩, ⟨1, [15607,8191,383,127,37,13], 62, 15607⟩, ⟨1, [9397,8191,1951,383,13], 60, 9397⟩, ⟨1, [16381,1951,383,127,37,13], 60, 16381⟩]
    (all_cons_true s1164 (all_cons_true s1229 (all_cons_true s1248 (all_cons_true s1257 rfl)))) (by decide +kernel)

theorem s1450 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨1, [8191,1663,383,127,61,37], 61, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [37591,8191,1663,383,61], 64, 37591⟩, ⟨1, [31231,8191,1663,383,127,37], 70, 31231⟩, ⟨0, [36767,8191,1663,127,61,37], 66, 36767⟩, ⟨0, [48767,8191,1663,383,61,37], 68, 48767⟩, ⟨1, [72223,8191,1663,383,127], 66, 72223⟩, ⟨0, [79823,8191,383,127,61,37], 65, 79823⟩, ⟨1, [98047,8191,1663,127,61,37], 69, 98047⟩]
    (all_cons_true s1390 (all_cons_true s1422 (all_cons_true s1433 (all_cons_true s1441 (all_cons_true s1446 (all_cons_true s1448 (all_cons_true s1449 rfl))))))) (by decide +kernel)

theorem s1617 : ShapeChecker.valid (HotList128.window) (fun _ => true) 32 ⟨2, [487,127,37,13], 37, 487⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [887,487,127,13], 40, 887⟩, ⟨1, [1523,487,37,13], 39, 1523⟩, ⟨0, [1151,487,127,37,13], 44, 1151⟩, ⟨2, [1663,487,127,37], 44, 1663⟩, ⟨1, [761,487,37,13], 38, 761⟩]
    (all_cons_true s1569 (all_cons_true s1586 (all_cons_true s1601 (all_cons_true s1615 (all_cons_true s1616 rfl))))) (by decide +kernel)

theorem s1816 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨1, [8191,6143,823,61,37], 57, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [24571,8191,823,61,37], 59, 24571⟩, ⟨1, [31231,8191,6143,823,37], 66, 31231⟩, ⟨0, [36857,8191,823,61,37], 58, 36857⟩, ⟨0, [19751,8191,6143,61,37], 60, 19751⟩]
    (all_cons_true s1804 (all_cons_true s1809 (all_cons_true s1813 (all_cons_true s1815 rfl)))) (by decide +kernel)

theorem s1921 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [8191,6121,991,751,37,13], 63, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [12241,8191,991,751,37,13], 64, 12241⟩]
    (all_cons_true s1920 rfl) (by decide +kernel)

theorem s1958 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [1663,1531,751,37,31], 50, 1663⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [3061,1663,751,37,31], 51, 3061⟩]
    (all_cons_true s1957 rfl) (by decide +kernel)

theorem s2024 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [1531,991,191,127,103,37], 56, 1531⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [7621,1531,991,191,127], 57, 7621⟩, ⟨0, [3061,991,191,127,103,37], 57, 3061⟩, ⟨0, [7927,1531,191,127,103,37], 59, 7927⟩]
    (all_cons_true s2015 (all_cons_true s2019 (all_cons_true s2023 rfl))) (by decide +kernel)

theorem s2153 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [8191,4831,1663,751,127,61], 69, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [9661,8191,1663,751,127,61], 70, 9661⟩, ⟨0, [9011,8191,4831,1663,127,61], 71, 9011⟩, ⟨1, [16381,4831,1663,751,127,61], 70, 16381⟩]
    (all_cons_true s2123 (all_cons_true s2149 (all_cons_true s2152 rfl))) (by decide +kernel)

theorem s2264 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [4831,1951,751,127,13], 54, 4831⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6143,4831,1951,751,127,13], 65, 6143⟩, ⟨1, [6007,4831,1951,127,13], 57, 6007⟩, ⟨1, [8191,4831,1951,751,127,13], 67, 8191⟩]
    (all_cons_true s2232 (all_cons_true s2258 (all_cons_true s2263 rfl))) (by decide +kernel)

theorem s2337 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨1, [3301,751,151,61], 45, 3301⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [4831,3301,751,61], 50, 4831⟩]
    (all_cons_true s2336 rfl) (by decide +kernel)

theorem s2360 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [1811,751,127,61,13], 46, 1811⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [3301,1811,751,61], 47, 3301⟩, ⟨0, [6007,1811,127,61,13], 49, 6007⟩]
    (all_cons_true s2350 (all_cons_true s2359 rfl)) (by decide +kernel)

theorem s2613 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [131071,19423,8191,1663,751,191,127,61], 94, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [388111,131071,19423,8191,1663,751,61], 98, 388111⟩, ⟨0, [524287,131071,19423,8191,1663,751,191,127,61], 113, 524287⟩, ⟨0, [499711,131071,19423,8191,1663,751,191,127], 107, 499711⟩, ⟨0, [262111,131071,19423,1663,751,191,127,61], 99, 262111⟩]
    (all_cons_true s2557 (all_cons_true s2589 (all_cons_true s2607 (all_cons_true s2612 rfl)))) (by decide +kernel)

theorem s2684 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [1951,751,607,191,127,13], 57, 1951⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,1951,751,607,191,127,13], 70, 8191⟩, ⟨0, [6007,1951,607,191,127,13], 60, 6007⟩]
    (all_cons_true s2681 (all_cons_true s2683 rfl)) (by decide +kernel)

theorem s2783 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [1531,751,607,487,127,13], 58, 1531⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [3061,751,607,487,127,13], 59, 3061⟩, ⟨0, [3301,1531,751,607,487], 59, 3301⟩]
    (all_cons_true s2768 (all_cons_true s2782 rfl)) (by decide +kernel)

theorem s2851 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [8191,6121,1951,1663,1213,751,127], 83, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [12241,8191,1951,1663,1213,751,127], 84, 12241⟩]
    (all_cons_true s2850 rfl) (by decide +kernel)

theorem s2960 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [6121,6007,607,103,61], 56, 6121⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,6121,6007,607,103,61], 69, 8191⟩]
    (all_cons_true s2959 rfl) (by decide +kernel)

theorem s3000 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [1951,1531,751,607,103], 56, 1951⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6007,1951,1531,607,103], 59, 6007⟩]
    (all_cons_true s2999 rfl) (by decide +kernel)

theorem s3108 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [487,383,103,47,19], 43, 487⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [607,487,383,103,47], 48, 607⟩, ⟨0, [751,487,383,103,19], 47, 751⟩, ⟨0, [823,487,383,47,19], 46, 823⟩]
    (all_cons_true s3075 (all_cons_true s3102 (all_cons_true s3107 rfl))) (by decide +kernel)

theorem s3137 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [1531,823,751,61,19], 49, 1531⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1951,1531,823,751,19], 54, 1951⟩]
    (all_cons_true s3136 rfl) (by decide +kernel)

theorem s3343 : ShapeChecker.valid (HotList128.window) (fun _ => true) 34 ⟨0, [79,61,17,13], 29, 79⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [103,79,61,17], 32, 103⟩, ⟨0, [127,79,61,17,13], 36, 127⟩]
    (all_cons_true s3328 (all_cons_true s3342 rfl)) (by decide +kernel)

theorem s3380 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [631,127,103,67,31], 43, 631⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [823,631,127,67,31], 46, 823⟩, ⟨0, [991,631,127,103,67], 48, 991⟩]
    (all_cons_true s3376 (all_cons_true s3379 rfl)) (by decide +kernel)

theorem s3433 : ShapeChecker.valid (HotList128.window) (fun _ => true) 35 ⟨0, [37,31,17,7], 26, 37⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [61,37,17,7], 27, 61⟩]
    (all_cons_true s3432 rfl) (by decide +kernel)

end SevenSegments
