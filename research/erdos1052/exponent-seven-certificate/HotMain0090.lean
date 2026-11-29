import HotMain0002
import HotMain0022
import HotMain0028
import HotMain0030
import HotMain0035
import HotMain0044
import HotMain0045
import HotMain0048
import HotMain0055
import HotMain0060
import HotMain0063
import HotMain0064
import HotMain0066
import HotMain0075
import HotMain0076
import HotMain0078
import HotMain0079
import HotMain0084
import HotMain0086
import HotMain0088
import HotMain0089
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s216 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [16381,1663,191,127,73,31], 61, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [131071,16381,1663,191,127,73,31], 78, 131071⟩, ⟨1, [74167,16381,1663,191,31], 64, 74167⟩, ⟨1, [63487,16381,1663,191,127,73], 72, 63487⟩, ⟨0, [95231,16381,1663,191,127,73], 71, 95231⟩, ⟨1, [149503,16381,1663,191,127,31], 72, 149503⟩, ⟨0, [79823,16381,191,127,73,31], 65, 79823⟩, ⟨1, [242797,16381,191,127,31], 62, 242797⟩, ⟨1, [253951,16381,1663,191,127,73], 74, 253951⟩, ⟨0, [48767,16381,1663,191,73,31], 68, 48767⟩]
    (all_cons_true s191 (all_cons_true s197 (all_cons_true s203 (all_cons_true s207 (all_cons_true s210 (all_cons_true s212 (all_cons_true s213 (all_cons_true s214 (all_cons_true s215 rfl))))))))) (by decide +kernel)

theorem s378 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨1, [3967,191,127,73,13], 47, 3967⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6143,3967,191,127,73,13], 58, 6143⟩, ⟨0, [4583,3967,127,73,13], 50, 4583⟩, ⟨1, [7933,191,127,73,13], 48, 7933⟩]
    (all_cons_true s355 (all_cons_true s372 (all_cons_true s377 rfl))) (by decide +kernel)

theorem s429 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [8191,6143,3301,191,73,31], 65, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [9343,8191,6143,3301,191,31], 72, 9343⟩]
    (all_cons_true s428 rfl) (by decide +kernel)

theorem s574 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [1531,743,127,73,13], 46, 1531⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1663,1531,743,127,73], 53, 1663⟩, ⟨0, [2971,1531,127,73,13], 48, 2971⟩, ⟨0, [3061,743,127,73,13], 47, 3061⟩]
    (all_cons_true s531 (all_cons_true s571 (all_cons_true s573 rfl))) (by decide +kernel)

theorem s633 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨1, [1531,991,127,73,13], 48, 1531⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1663,1531,991,127,73], 55, 1663⟩, ⟨1, [3061,991,127,73,13], 49, 3061⟩]
    (all_cons_true s630 (all_cons_true s632 rfl)) (by decide +kernel)

theorem s668 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [761,383,73,31,13], 42, 761⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1531,761,73,31,13], 44, 1531⟩, ⟨0, [991,761,383,73,13], 47, 991⟩]
    (all_cons_true s664 (all_cons_true s667 rfl)) (by decide +kernel)

theorem s831 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [6121,103,73,31], 41, 6121⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6143,6121,103,73,31], 52, 6143⟩, ⟨1, [8191,6121,103,73,31], 54, 8191⟩]
    (all_cons_true s807 (all_cons_true s830 rfl)) (by decide +kernel)

theorem s1292 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨1, [1951,383,127,37,13], 46, 1951⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [8191,1951,383,127,37,13], 59, 8191⟩, ⟨0, [6143,1951,383,127,37,13], 57, 6143⟩, ⟨1, [9397,1951,383,13], 47, 9397⟩, ⟨0, [7103,1951,383,127,13], 52, 7103⟩]
    (all_cons_true s1258 (all_cons_true s1277 (all_cons_true s1286 (all_cons_true s1291 rfl)))) (by decide +kernel)

theorem s1458 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨1, [1663,383,127,61,37], 48, 1663⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [8191,1663,383,127,61,37], 61, 8191⟩, ⟨1, [9397,1663,383,61], 49, 9397⟩, ⟨0, [7103,1663,383,127,61], 54, 7103⟩, ⟨0, [6143,1663,383,127,61,37], 59, 6143⟩]
    (all_cons_true s1450 (all_cons_true s1453 (all_cons_true s1455 (all_cons_true s1457 rfl)))) (by decide +kernel)

theorem s1817 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨1, [6143,823,61,37], 44, 6143⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [8191,6143,823,61,37], 57, 8191⟩]
    (all_cons_true s1816 rfl) (by decide +kernel)

theorem s1933 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [6121,991,751,37,13], 50, 6121⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,6121,991,751,37,13], 63, 8191⟩, ⟨0, [7927,6121,751,37,13], 53, 7927⟩]
    (all_cons_true s1921 (all_cons_true s1932 rfl)) (by decide +kernel)

theorem s1959 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [1531,751,37,31,13], 43, 1531⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1663,1531,751,37,31], 50, 1663⟩]
    (all_cons_true s1958 rfl) (by decide +kernel)

theorem s2025 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [991,383,191,127,103,37], 54, 991⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1531,991,191,127,103,37], 56, 1531⟩]
    (all_cons_true s2024 rfl) (by decide +kernel)

theorem s2170 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [4831,1663,751,127,61], 56, 4831⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [8191,4831,1663,751,127,61], 69, 8191⟩, ⟨0, [6143,4831,1663,751,127,61], 67, 6143⟩, ⟨1, [6007,4831,1663,127,61], 59, 6007⟩]
    (all_cons_true s2153 (all_cons_true s2164 (all_cons_true s2169 rfl))) (by decide +kernel)

theorem s2310 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨1, [1951,751,151,127,13], 49, 1951⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [4831,1951,751,127,13], 54, 4831⟩, ⟨1, [3301,1951,751,151], 50, 3301⟩, ⟨0, [3623,1951,751,127,13], 52, 3623⟩, ⟨1, [6007,1951,151,127,13], 52, 6007⟩]
    (all_cons_true s2264 (all_cons_true s2293 (all_cons_true s2305 (all_cons_true s2309 rfl)))) (by decide +kernel)

theorem s2642 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [19423,8191,1663,751,191,127,61], 77, 19423⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,19423,8191,1663,751,191,127,61], 94, 131071⟩, ⟨0, [155383,8191,1663,751,191,127,61], 80, 155383⟩, ⟨0, [262111,19423,1663,751,191,127,61], 82, 262111⟩, ⟨0, [190753,19423,8191,1663,191,61], 78, 190753⟩]
    (all_cons_true s2613 (all_cons_true s2632 (all_cons_true s2640 (all_cons_true s2641 rfl)))) (by decide +kernel)

theorem s2791 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [751,607,487,383,127,13], 56, 751⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1531,751,607,487,127,13], 58, 1531⟩, ⟨0, [1213,751,487,383,127,13], 57, 1213⟩]
    (all_cons_true s2783 (all_cons_true s2790 rfl)) (by decide +kernel)

theorem s2852 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [6121,1951,1663,1213,751,127], 70, 6121⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,6121,1951,1663,1213,751,127], 83, 8191⟩]
    (all_cons_true s2851 rfl) (by decide +kernel)

theorem s2961 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [6007,3061,607,103,61], 55, 6007⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6121,6007,607,103,61], 56, 6121⟩]
    (all_cons_true s2960 rfl) (by decide +kernel)

theorem s3138 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [823,751,383,61,19], 47, 823⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1531,823,751,61,19], 49, 1531⟩]
    (all_cons_true s3137 rfl) (by decide +kernel)

theorem s3344 : ShapeChecker.valid (HotList128.window) (fun _ => true) 35 ⟨0, [61,17,13,5], 25, 61⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [79,61,17,13], 29, 79⟩]
    (all_cons_true s3343 rfl) (by decide +kernel)

theorem s3381 : ShapeChecker.valid (HotList128.window) (fun _ => true) 32 ⟨0, [127,103,79,67,31], 40, 127⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [631,127,103,67,31], 43, 631⟩]
    (all_cons_true s3380 rfl) (by decide +kernel)

theorem s3434 : ShapeChecker.valid (HotList128.window) (fun _ => true) 36 ⟨0, [31,19,17,7], 25, 31⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [37,31,17,7], 26, 37⟩]
    (all_cons_true s3433 rfl) (by decide +kernel)

end SevenSegments
