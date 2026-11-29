import HotMain0092
import HotMain0097
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s2869 : ShapeChecker.valid (HotList128.window) (fun _ => true) 32 ⟨0, [383,127,61,47,19,13], 44, 383⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [487,383,127,47,19,13], 47, 487⟩, ⟨0, [607,383,127,61,47,13], 49, 607⟩]
    (all_cons_true s2796 (all_cons_true s2868 rfl)) (by decide +kernel)

end SevenSegments
