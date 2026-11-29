import HotMain0002
import HotMain0013
import HotMain0029
import HotMain0052
import HotMain0059
import HotMain0065
import HotMain0070
import HotMain0071
import HotMain0072
import HotMain0075
import HotMain0078
import HotMain0079
import HotMain0080
import HotMain0081
import HotMain0082
import HotMain0084
import HotMain0085
import HotMain0086
import HotMain0088
import HotMain0090
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s262 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨1, [8191,1663,191,127,73,31], 60, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [16381,1663,191,127,73,31], 61, 16381⟩, ⟨1, [18541,8191,1663,191,31], 61, 18541⟩, ⟨0, [36671,8191,1663,127,73,31], 66, 36671⟩, ⟨0, [13577,8191,1663,191,127], 61, 13577⟩, ⟨0, [28031,8191,1663,191,127,31], 67, 28031⟩]
    (all_cons_true s216 (all_cons_true s256 (all_cons_true s258 (all_cons_true s260 (all_cons_true s261 rfl))))) (by decide +kernel)

theorem s430 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [6143,3301,191,73,31], 52, 6143⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,6143,3301,191,73,31], 65, 8191⟩]
    (all_cons_true s429 rfl) (by decide +kernel)

theorem s575 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [743,383,127,73,13], 44, 743⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1531,743,127,73,13], 46, 1531⟩]
    (all_cons_true s574 rfl) (by decide +kernel)

theorem s634 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨1, [991,383,127,73,13], 46, 991⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1523,991,383,73,13], 48, 1523⟩, ⟨1, [1531,991,127,73,13], 48, 1531⟩]
    (all_cons_true s608 (all_cons_true s633 rfl)) (by decide +kernel)

theorem s950 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨1, [3061,103,73,31], 40, 3061⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [6121,103,73,31], 41, 6121⟩, ⟨1, [3967,3061,103,73], 47, 3967⟩, ⟨0, [4943,3061,73,31], 44, 4943⟩]
    (all_cons_true s831 (all_cons_true s930 (all_cons_true s949 rfl))) (by decide +kernel)

theorem s1528 : ShapeChecker.valid (HotList128.window) (fun _ => true) 32 ⟨1, [383,127,61,37,13], 41, 383⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1951,383,127,37,13], 46, 1951⟩, ⟨1, [1663,383,127,61,37], 48, 1663⟩, ⟨1, [1531,127,61,37,13], 43, 1531⟩, ⟨0, [2297,127,61,37,13], 42, 2297⟩, ⟨1, [3301,383,61,37], 42, 3301⟩, ⟨0, [1523,383,61,37,13], 43, 1523⟩, ⟨0, [2927,383,127,37,13], 45, 2927⟩, ⟨0, [6143,383,127,61,37,13], 52, 6143⟩]
    (all_cons_true s1292 (all_cons_true s1458 (all_cons_true s1490 (all_cons_true s1507 (all_cons_true s1518 (all_cons_true s1525 (all_cons_true s1526 (all_cons_true s1527 rfl)))))))) (by decide +kernel)

theorem s1846 : ShapeChecker.valid (HotList128.window) (fun _ => true) 32 ⟨2, [823,61,37], 33, 823⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [6143,823,61,37], 44, 6143⟩, ⟨1, [4937,61,37], 34, 4937⟩, ⟨1, [7103,823,61], 39, 7103⟩]
    (all_cons_true s1817 (all_cons_true s1835 (all_cons_true s1845 rfl))) (by decide +kernel)

theorem s1938 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [3061,991,751,37,13], 49, 3061⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6121,991,751,37,13], 50, 6121⟩, ⟨0, [6007,3061,991,37,13], 52, 6007⟩]
    (all_cons_true s1933 (all_cons_true s1937 rfl)) (by decide +kernel)

theorem s2030 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [383,191,127,103,37,31], 49, 383⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [823,383,191,127,37,31], 52, 823⟩, ⟨0, [991,383,191,127,103,37], 54, 991⟩, ⟨0, [1531,191,127,103,37,31], 51, 1531⟩]
    (all_cons_true s1999 (all_cons_true s2025 (all_cons_true s2029 rfl))) (by decide +kernel)

theorem s2198 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨1, [1663,751,151,127,61], 51, 1663⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [4831,1663,751,127,61], 56, 4831⟩, ⟨1, [6007,1663,151,127,61], 54, 6007⟩, ⟨0, [3623,1663,751,127,61], 54, 3623⟩]
    (all_cons_true s2170 (all_cons_true s2187 (all_cons_true s2197 rfl))) (by decide +kernel)

theorem s2658 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [8191,1663,751,607,191,127,61], 72, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [19423,8191,1663,751,191,127,61], 77, 19423⟩, ⟨0, [16381,1663,751,607,191,127,61], 73, 16381⟩]
    (all_cons_true s2642 (all_cons_true s2657 rfl)) (by decide +kernel)

theorem s2795 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [607,487,383,127,47,13], 52, 607⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [751,607,487,383,127,13], 56, 751⟩, ⟨0, [1213,487,383,127,47,13], 53, 1213⟩]
    (all_cons_true s2791 (all_cons_true s2794 rfl)) (by decide +kernel)

theorem s2862 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [3061,1951,1663,1213,751,127], 69, 3061⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6121,1951,1663,1213,751,127], 70, 6121⟩, ⟨0, [6007,3061,1951,1663,1213,127], 72, 6007⟩]
    (all_cons_true s2852 (all_cons_true s2861 rfl)) (by decide +kernel)

theorem s2971 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [3061,751,607,103,61], 52, 3061⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6007,3061,607,103,61], 55, 6007⟩, ⟨0, [6121,751,607,103,61], 53, 6121⟩]
    (all_cons_true s2961 (all_cons_true s2970 rfl)) (by decide +kernel)

theorem s3139 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [751,383,103,61,19], 44, 751⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [823,751,383,61,19], 47, 823⟩]
    (all_cons_true s3138 rfl) (by decide +kernel)

theorem s3382 : ShapeChecker.valid (HotList128.window) (fun _ => true) 33 ⟨0, [103,79,67,31], 33, 103⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [157,103,67,31], 34, 157⟩, ⟨0, [127,103,79,67,31], 40, 127⟩]
    (all_cons_true s3364 (all_cons_true s3381 rfl)) (by decide +kernel)

theorem s3435 : ShapeChecker.valid (HotList128.window) (fun _ => true) 37 ⟨0, [19,17,7], 20, 19⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [31,19,17,7], 25, 31⟩]
    (all_cons_true s3434 rfl) (by decide +kernel)

end SevenSegments
