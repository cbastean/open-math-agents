import HotMain0068
import HotMain0102
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s3291 : ShapeChecker.valid (HotList128.window) (fun _ => true) 37 ⟨2, [19,13], 20, 19⟩ = true := by
  exact ShapeChecker.join_segment [⟨2, [31,19,13], 25, 31⟩, ⟨2, [37,13], 21, 37⟩]
    (all_cons_true s3285 (all_cons_true s3290 rfl)) (by decide +kernel)

end SevenSegments
