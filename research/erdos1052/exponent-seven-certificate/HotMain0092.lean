import HotMain0002
import HotMain0016
import HotMain0020
import HotMain0044
import HotMain0045
import HotMain0046
import HotMain0071
import HotMain0074
import HotMain0075
import HotMain0079
import HotMain0081
import HotMain0084
import HotMain0089
import HotMain0090
import HotMain0091
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s267 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨1, [1663,191,127,73,31], 47, 1663⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [8191,1663,191,127,73,31], 60, 8191⟩, ⟨0, [6143,1663,191,127,73,31], 58, 6143⟩, ⟨1, [9343,1663,191,127,31], 54, 9343⟩]
    (all_cons_true s262 (all_cons_true s265 (all_cons_true s266 rfl))) (by decide +kernel)

theorem s438 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨1, [3301,191,73,31], 41, 3301⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [3967,3301,191,73], 48, 3967⟩, ⟨0, [6143,3301,191,73,31], 52, 6143⟩, ⟨0, [4583,3301,73,31], 44, 4583⟩]
    (all_cons_true s413 (all_cons_true s430 (all_cons_true s437 rfl))) (by decide +kernel)

theorem s672 : ShapeChecker.valid (HotList128.window) (fun _ => true) 32 ⟨1, [383,127,73,31,13], 41, 383⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [743,383,127,73,13], 44, 743⟩, ⟨1, [991,383,127,73,13], 46, 991⟩, ⟨0, [761,383,73,31,13], 42, 761⟩, ⟨0, [1523,383,73,31,13], 43, 1523⟩]
    (all_cons_true s575 (all_cons_true s634 (all_cons_true s668 (all_cons_true s671 rfl)))) (by decide +kernel)

theorem s954 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨1, [1531,103,73,31], 39, 1531⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [3061,103,73,31], 40, 3061⟩, ⟨1, [3967,1531,103,73], 46, 3967⟩]
    (all_cons_true s950 (all_cons_true s953 rfl)) (by decide +kernel)

theorem s1716 : ShapeChecker.valid (HotList128.window) (fun _ => true) 33 ⟨2, [127,61,37,13], 34, 127⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [383,127,61,37,13], 41, 383⟩, ⟨2, [487,127,37,13], 37, 487⟩, ⟨1, [443,127,61,13], 36, 443⟩, ⟨1, [311,127,61,37], 37, 311⟩, ⟨1, [761,61,37,13], 35, 761⟩, ⟨1, [887,127,61,13], 37, 887⟩, ⟨0, [467,127,61,37], 36, 467⟩]
    (all_cons_true s1528 (all_cons_true s1617 (all_cons_true s1660 (all_cons_true s1688 (all_cons_true s1698 (all_cons_true s1708 (all_cons_true s1715 rfl))))))) (by decide +kernel)

theorem s1871 : ShapeChecker.valid (HotList128.window) (fun _ => true) 33 ⟨2, [103,61,37], 30, 103⟩ = true := by
  exact ShapeChecker.join_segment [⟨2, [823,61,37], 33, 823⟩, ⟨1, [887,103,61], 33, 887⟩, ⟨2, [1951,103,37], 35, 1951⟩]
    (all_cons_true s1846 (all_cons_true s1869 (all_cons_true s1870 rfl))) (by decide +kernel)

theorem s1939 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [1531,991,751,37,13], 48, 1531⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [3061,991,751,37,13], 49, 3061⟩]
    (all_cons_true s1938 rfl) (by decide +kernel)

theorem s2038 : ShapeChecker.valid (HotList128.window) (fun _ => true) 32 ⟨1, [191,127,103,37,31], 42, 191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [383,191,127,103,37,31], 49, 383⟩, ⟨0, [443,191,127,103,31], 44, 443⟩]
    (all_cons_true s2030 (all_cons_true s2037 rfl)) (by decide +kernel)

theorem s2379 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨1, [751,151,127,61,13], 44, 751⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1663,751,151,127,61], 51, 1663⟩, ⟨1, [1951,751,151,127,13], 49, 1951⟩, ⟨1, [3301,751,151,61], 45, 3301⟩, ⟨0, [1811,751,127,61,13], 46, 1811⟩, ⟨0, [1523,751,151,61,13], 46, 1523⟩, ⟨0, [2927,751,151,127,13], 48, 2927⟩, ⟨1, [4831,751,127,61,13], 49, 4831⟩]
    (all_cons_true s2198 (all_cons_true s2310 (all_cons_true s2337 (all_cons_true s2360 (all_cons_true s2371 (all_cons_true s2377 (all_cons_true s2378 rfl))))))) (by decide +kernel)

theorem s2659 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [1663,751,607,191,127,61], 59, 1663⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,1663,751,607,191,127,61], 72, 8191⟩]
    (all_cons_true s2658 rfl) (by decide +kernel)

theorem s2796 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [487,383,127,47,19,13], 47, 487⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [607,487,383,127,47,13], 52, 607⟩]
    (all_cons_true s2795 rfl) (by decide +kernel)

theorem s2863 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [1951,1663,1531,1213,751,127], 68, 1951⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [3061,1951,1663,1213,751,127], 69, 3061⟩]
    (all_cons_true s2862 rfl) (by decide +kernel)

theorem s3001 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [1531,751,607,103,61], 51, 1531⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [3061,751,607,103,61], 52, 3061⟩, ⟨0, [1951,1531,751,607,103], 56, 1951⟩]
    (all_cons_true s2971 (all_cons_true s3000 rfl)) (by decide +kernel)

theorem s3383 : ShapeChecker.valid (HotList128.window) (fun _ => true) 34 ⟨0, [79,67,31,13], 30, 79⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [103,79,67,31], 33, 103⟩]
    (all_cons_true s3382 rfl) (by decide +kernel)

theorem s3436 : ShapeChecker.valid (HotList128.window) (fun _ => true) 38 ⟨0, [17,7,5], 18, 17⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [19,17,7], 20, 19⟩]
    (all_cons_true s3435 rfl) (by decide +kernel)

end SevenSegments
