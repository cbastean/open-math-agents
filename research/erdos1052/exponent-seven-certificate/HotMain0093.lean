import HotMain0004
import HotMain0022
import HotMain0039
import HotMain0047
import HotMain0061
import HotMain0070
import HotMain0074
import HotMain0081
import HotMain0082
import HotMain0085
import HotMain0086
import HotMain0089
import HotMain0090
import HotMain0092
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s472 : ShapeChecker.valid (HotList128.window) (fun _ => true) 32 ⟨1, [191,127,73,31,13], 40, 191⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1663,191,127,73,31], 47, 1663⟩, ⟨1, [3967,191,127,73,13], 47, 3967⟩, ⟨1, [3301,191,73,31], 41, 3301⟩, ⟨0, [1487,191,127,73,13], 44, 1487⟩, ⟨0, [1523,191,73,31,13], 42, 1523⟩, ⟨0, [6143,191,127,73,31,13], 51, 6143⟩]
    (all_cons_true s267 (all_cons_true s378 (all_cons_true s438 (all_cons_true s455 (all_cons_true s470 (all_cons_true s471 rfl)))))) (by decide +kernel)

theorem s1088 : ShapeChecker.valid (HotList128.window) (fun _ => true) 32 ⟨1, [383,103,73,31], 37, 383⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1531,103,73,31], 39, 1531⟩, ⟨1, [823,383,73,31], 40, 823⟩, ⟨0, [743,383,103,73], 40, 743⟩, ⟨1, [991,383,103,73], 42, 991⟩, ⟨0, [1487,383,103,73], 41, 1487⟩]
    (all_cons_true s954 (all_cons_true s1066 (all_cons_true s1077 (all_cons_true s1084 (all_cons_true s1087 rfl))))) (by decide +kernel)

theorem s1887 : ShapeChecker.valid (HotList128.window) (fun _ => true) 34 ⟨2, [61,37,13], 27, 61⟩ = true := by
  exact ShapeChecker.join_segment [⟨2, [127,61,37,13], 34, 127⟩, ⟨2, [103,61,37], 30, 103⟩, ⟨1, [191,61,37,13], 33, 191⟩]
    (all_cons_true s1716 (all_cons_true s1871 (all_cons_true s1886 rfl))) (by decide +kernel)

theorem s1940 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [991,751,383,37,13], 46, 991⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1531,991,751,37,13], 48, 1531⟩]
    (all_cons_true s1939 rfl) (by decide +kernel)

theorem s2039 : ShapeChecker.valid (HotList128.window) (fun _ => true) 33 ⟨2, [127,103,37,31], 36, 127⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [191,127,103,37,31], 42, 191⟩]
    (all_cons_true s2038 rfl) (by decide +kernel)

theorem s2513 : ShapeChecker.valid (HotList128.window) (fun _ => true) 32 ⟨1, [151,127,61,47,13], 40, 151⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [751,151,127,61,13], 44, 751⟩, ⟨1, [487,151,127,47,13], 43, 487⟩, ⟨0, [563,151,127,61,13], 42, 563⟩, ⟨0, [1523,151,61,47,13], 42, 1523⟩, ⟨0, [761,151,61,47,13], 41, 761⟩]
    (all_cons_true s2379 (all_cons_true s2450 (all_cons_true s2492 (all_cons_true s2510 (all_cons_true s2512 rfl))))) (by decide +kernel)

theorem s2686 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [751,607,191,127,61,13], 52, 751⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1663,751,607,191,127,61], 59, 1663⟩, ⟨0, [1951,751,607,191,127,13], 57, 1951⟩, ⟨0, [3301,751,607,191,61], 53, 3301⟩]
    (all_cons_true s2659 (all_cons_true s2684 (all_cons_true s2685 rfl))) (by decide +kernel)

theorem s2864 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [1663,1531,1213,751,127,61], 63, 1663⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1951,1663,1531,1213,751,127], 68, 1951⟩]
    (all_cons_true s2863 rfl) (by decide +kernel)

theorem s3023 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [751,607,383,103,61], 49, 751⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1531,751,607,103,61], 51, 1531⟩, ⟨0, [823,751,607,383,61], 52, 823⟩, ⟨0, [1213,751,383,103,61], 50, 1213⟩]
    (all_cons_true s3001 (all_cons_true s3016 (all_cons_true s3022 rfl))) (by decide +kernel)

theorem s3384 : ShapeChecker.valid (HotList128.window) (fun _ => true) 35 ⟨0, [67,31,13,5], 26, 67⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [79,67,31,13], 30, 79⟩]
    (all_cons_true s3383 rfl) (by decide +kernel)

end SevenSegments
