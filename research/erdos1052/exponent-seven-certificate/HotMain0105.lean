import HotMain0027
import HotMain0092
import HotMain0104
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s3438 : ShapeChecker.valid (HotList128.window) (fun _ => true) 39 ⟨2, [7,5], 17, 7⟩ = true := by
  exact ShapeChecker.join_segment [⟨2, [13,5], 18, 13⟩, ⟨0, [17,7,5], 18, 17⟩, ⟨2, [19,7], 19, 19⟩]
    (all_cons_true s3388 (all_cons_true s3436 (all_cons_true s3437 rfl))) (by decide +kernel)

end SevenSegments
