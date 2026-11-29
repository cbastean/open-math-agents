import HotMain0037
import HotMain0093
import HotMain0094
import HotMain0095
import HotMain0096
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s2043 : ShapeChecker.valid (HotList128.window) (fun _ => true) 35 ⟨2, [37,31,13], 26, 37⟩ = true := by
  exact ShapeChecker.join_segment [⟨2, [73,31,13], 27, 73⟩, ⟨2, [61,37,13], 27, 61⟩, ⟨1, [47,37,31,13], 30, 47⟩, ⟨2, [103,37,31], 29, 103⟩, ⟨0, [71,37,31,13], 29, 71⟩]
    (all_cons_true s1091 (all_cons_true s1887 (all_cons_true s1968 (all_cons_true s2040 (all_cons_true s2042 rfl))))) (by decide +kernel)

theorem s2868 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [607,383,127,61,47,13], 49, 607⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [751,607,383,127,61,13], 53, 751⟩]
    (all_cons_true s2867 rfl) (by decide +kernel)

end SevenSegments
