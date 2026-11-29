import HotMain0106
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem exhaustive : ShapeChecker.valid (HotList128.window) (fun _ => true) 41 ⟨3, [], 13, 3⟩ = true := by
  exact ShapeChecker.join_segment [⟨2, [5], 14, 5⟩]
    (all_cons_true s3439 rfl) (by decide +kernel)

end SevenSegments
