import HotMain0082
import HotMain0085
import HotMain0093
import HotMain0095
import HotMain0098
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s2894 : ShapeChecker.valid (HotList128.window) (fun _ => true) 33 ⟨1, [127,61,47,19,13], 37, 127⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [151,127,61,47,13], 40, 151⟩, ⟨0, [191,127,61,47,19,13], 43, 191⟩, ⟨0, [383,127,61,47,19,13], 44, 383⟩, ⟨0, [281,127,61,19,13], 38, 281⟩, ⟨0, [227,127,61,47,13], 39, 227⟩]
    (all_cons_true s2513 (all_cons_true s2715 (all_cons_true s2869 (all_cons_true s2883 (all_cons_true s2893 rfl))))) (by decide +kernel)

end SevenSegments
