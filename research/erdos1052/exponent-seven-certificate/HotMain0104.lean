import HotMain0027
import HotMain0095
import HotMain0103
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s3388 : ShapeChecker.valid (HotList128.window) (fun _ => true) 38 ⟨2, [13,5], 18, 13⟩ = true := by
  exact ShapeChecker.join_segment [⟨2, [19,13], 20, 19⟩, ⟨0, [17,13,5], 19, 17⟩, ⟨2, [31,13,5], 23, 31⟩]
    (all_cons_true s3291 (all_cons_true s3386 (all_cons_true s3387 rfl))) (by decide +kernel)

end SevenSegments
