import HotMain0001
import HotMain0009
import HotMain0011
import HotMain0014
import HotMain0015
import HotMain0018
import HotMain0019
import HotMain0034
import HotMain0038
import HotMain0041
import HotMain0047
import HotMain0049
import HotMain0050
import HotMain0060
import HotMain0061
import HotMain0065
import HotMain0066
import HotMain0068
import HotMain0074
import HotMain0075
import HotMain0076
import HotMain0078
import HotMain0082
import HotMain0084
import HotMain0086
import HotMain0087
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s131 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [253951,131071,16381,1663,191,127,73], 91, 253951⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [388111,253951,131071,16381,1663,73], 95, 388111⟩, ⟨1, [507901,131071,16381,1663,191,127,73], 92, 507901⟩]
    (all_cons_true s129 (all_cons_true s130 rfl)) (by decide +kernel)

theorem s307 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [8191,6143,3967,191,127,73,13], 71, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [9343,8191,6143,3967,191,127,13], 78, 9343⟩, ⟨0, [9931,8191,6143,3967,127,73], 73, 9931⟩]
    (all_cons_true s288 (all_cons_true s306 rfl)) (by decide +kernel)

theorem s425 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [24571,9343,8191,3301,191,31], 74, 24571⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [26407,24571,9343,8191,191,31], 77, 26407⟩]
    (all_cons_true s424 rfl) (by decide +kernel)

theorem s531 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [1663,1531,743,127,73], 53, 1663⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [3061,1663,743,127,73], 54, 3061⟩, ⟨0, [2971,1663,1531,127,73], 55, 2971⟩]
    (all_cons_true s518 (all_cons_true s530 rfl)) (by decide +kernel)

theorem s570 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [3061,2971,127,73,13], 49, 3061⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [3301,3061,2971,73], 50, 3301⟩]
    (all_cons_true s569 rfl) (by decide +kernel)

theorem s608 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [1523,991,383,73,13], 48, 1523⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1531,1523,991,73,13], 50, 1531⟩]
    (all_cons_true s607 rfl) (by decide +kernel)

theorem s629 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [3061,1663,991,127,73], 56, 3061⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [6121,1663,991,127,73], 57, 6121⟩]
    (all_cons_true s628 rfl) (by decide +kernel)

theorem s663 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [1663,1531,761,73,31], 51, 1663⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [3061,1663,761,73,31], 52, 3061⟩]
    (all_cons_true s662 rfl) (by decide +kernel)

theorem s803 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [8191,6143,6121,103,73,31], 65, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [12241,8191,6143,103,73,31], 66, 12241⟩, ⟨0, [9343,8191,6143,6121,103,31], 72, 9343⟩]
    (all_cons_true s788 (all_cons_true s802 rfl)) (by decide +kernel)

theorem s1164 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [15391,8191,1951,383,127], 64, 15391⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [30781,8191,1951,383,127], 65, 30781⟩, ⟨1, [16381,15391,1951,383,127], 65, 16381⟩, ⟨0, [48767,15391,8191,1951,383], 71, 48767⟩]
    (all_cons_true s1159 (all_cons_true s1162 (all_cons_true s1163 rfl))) (by decide +kernel)

theorem s1390 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [37591,8191,1663,383,61], 64, 37591⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [131071,37591,8191,1663,383,61], 81, 131071⟩, ⟨1, [98047,37591,8191,1663,61], 72, 98047⟩, ⟨1, [75181,8191,1663,383,61], 65, 75181⟩, ⟨0, [79823,37591,8191,383,61], 68, 79823⟩]
    (all_cons_true s1379 (all_cons_true s1385 (all_cons_true s1388 (all_cons_true s1389 rfl)))) (by decide +kernel)

theorem s1615 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨2, [1663,487,127,37], 44, 1663⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [5843,1663,127,37], 46, 5843⟩, ⟨1, [6143,1663,487,127,37], 55, 6143⟩]
    (all_cons_true s1613 (all_cons_true s1614 rfl)) (by decide +kernel)

theorem s1804 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [24571,8191,823,61,37], 59, 24571⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [131071,24571,8191,823,61,37], 76, 131071⟩, ⟨1, [262111,24571,823,61,37], 64, 262111⟩, ⟨1, [499711,24571,8191,823,37], 72, 499711⟩, ⟨0, [196583,24571,823,61,37], 62, 196583⟩]
    (all_cons_true s1796 (all_cons_true s1801 (all_cons_true s1802 (all_cons_true s1803 rfl)))) (by decide +kernel)

theorem s1920 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [12241,8191,991,751,37,13], 64, 12241⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [15391,12241,8191,991,751], 69, 15391⟩]
    (all_cons_true s1919 rfl) (by decide +kernel)

theorem s1957 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [3061,1663,751,37,31], 51, 3061⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [3967,3061,1663,751,37], 58, 3967⟩]
    (all_cons_true s1956 rfl) (by decide +kernel)

theorem s2015 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [7621,1531,991,191,127], 57, 7621⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [7927,7621,1531,191,127], 60, 7927⟩]
    (all_cons_true s2014 rfl) (by decide +kernel)

theorem s2123 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [9661,8191,1663,751,127,61], 70, 9661⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [131071,9661,8191,1663,751,127,61], 87, 131071⟩, ⟨0, [115931,8191,1663,751,127,61], 72, 115931⟩, ⟨1, [91621,9661,8191,1663,127], 71, 91621⟩, ⟨0, [79823,9661,8191,751,127,61], 74, 79823⟩, ⟨1, [262111,9661,1663,751,127,61], 75, 262111⟩, ⟨0, [48767,9661,8191,1663,751,61], 77, 48767⟩]
    (all_cons_true s2076 (all_cons_true s2107 (all_cons_true s2117 (all_cons_true s2120 (all_cons_true s2121 (all_cons_true s2122 rfl)))))) (by decide +kernel)

theorem s2258 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [6007,4831,1951,127,13], 57, 6007⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [8191,6007,4831,1951,127,13], 70, 8191⟩, ⟨1, [9661,6007,1951,127,13], 58, 9661⟩, ⟨0, [6143,6007,4831,1951,127,13], 68, 6143⟩]
    (all_cons_true s2250 (all_cons_true s2255 (all_cons_true s2257 rfl))) (by decide +kernel)

theorem s2336 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [4831,3301,751,61], 50, 4831⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [6007,4831,3301,61], 53, 6007⟩, ⟨0, [6143,4831,3301,751,61], 61, 6143⟩]
    (all_cons_true s2334 (all_cons_true s2335 rfl)) (by decide +kernel)

theorem s2350 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [3301,1811,751,61], 47, 3301⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,3301,1811,751,61], 60, 8191⟩]
    (all_cons_true s2349 rfl) (by decide +kernel)

theorem s2589 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [524287,131071,19423,8191,1663,751,191,127,61], 113, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [573763,524287,131071,19423,8191,1663,127,61], 115, 573763⟩, ⟨0, [1048447,524287,131071,19423,1663,751,191,127,61], 120, 1048447⟩]
    (all_cons_true s2576 (all_cons_true s2588 rfl)) (by decide +kernel)

theorem s2681 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [8191,1951,751,607,191,127,13], 70, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [15607,8191,751,607,191,127,13], 73, 15607⟩, ⟨0, [9931,8191,1951,751,607,127], 72, 9931⟩]
    (all_cons_true s2676 (all_cons_true s2680 rfl)) (by decide +kernel)

theorem s2768 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [3061,751,607,487,127,13], 59, 3061⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6121,751,607,487,127,13], 60, 6121⟩, ⟨0, [6007,3061,607,487,127,13], 62, 6007⟩]
    (all_cons_true s2755 (all_cons_true s2767 rfl)) (by decide +kernel)

theorem s2850 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [12241,8191,1951,1663,1213,751,127], 84, 12241⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [15607,12241,8191,1663,1213,751,127], 87, 15607⟩, ⟨0, [16381,12241,1951,1663,1213,751,127], 85, 16381⟩]
    (all_cons_true s2845 (all_cons_true s2849 rfl)) (by decide +kernel)

theorem s2959 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [8191,6121,6007,607,103,61], 69, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [12241,8191,6007,607,103,61], 70, 12241⟩, ⟨0, [13183,8191,6121,6007,607,61], 76, 13183⟩]
    (all_cons_true s2956 (all_cons_true s2958 rfl)) (by decide +kernel)

theorem s2999 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [6007,1951,1531,607,103], 59, 6007⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,6007,1951,1531,607,103], 72, 8191⟩]
    (all_cons_true s2998 rfl) (by decide +kernel)

theorem s3102 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [751,487,383,103,19], 47, 751⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1531,751,487,103,19], 49, 1531⟩]
    (all_cons_true s3101 rfl) (by decide +kernel)

theorem s3136 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [1951,1531,823,751,19], 54, 1951⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [3061,1951,823,751,19], 55, 3061⟩]
    (all_cons_true s3135 rfl) (by decide +kernel)

theorem s3342 : ShapeChecker.valid (HotList128.window) (fun _ => true) 33 ⟨0, [127,79,61,17,13], 36, 127⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [157,127,61,17,13], 37, 157⟩]
    (all_cons_true s3341 rfl) (by decide +kernel)

theorem s3376 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [823,631,127,67,31], 46, 823⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [3967,823,631,127,67], 53, 3967⟩]
    (all_cons_true s3375 rfl) (by decide +kernel)

theorem s3432 : ShapeChecker.valid (HotList128.window) (fun _ => true) 34 ⟨0, [61,37,17,7], 27, 61⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [73,61,17,7], 28, 73⟩, ⟨0, [67,61,37,7], 29, 67⟩]
    (all_cons_true s3426 (all_cons_true s3431 rfl)) (by decide +kernel)

end SevenSegments
