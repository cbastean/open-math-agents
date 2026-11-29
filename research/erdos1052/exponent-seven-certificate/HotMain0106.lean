import HotMain0105
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s3439 : ShapeChecker.valid (HotList128.window) (fun _ => true) 40 ⟨2, [5], 14, 5⟩ = true := by
  exact ShapeChecker.join_segment [⟨2, [7,5], 17, 7⟩]
    (all_cons_true s3438 rfl) (by decide +kernel)

end SevenSegments
