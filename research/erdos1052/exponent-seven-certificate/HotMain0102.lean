import HotMain0073
import HotMain0097
import HotMain0101
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s3285 : ShapeChecker.valid (HotList128.window) (fun _ => true) 36 ⟨2, [31,19,13], 25, 31⟩ = true := by
  exact ShapeChecker.join_segment [⟨2, [37,31,13], 26, 37⟩, ⟨1, [47,31,19,13], 29, 47⟩, ⟨2, [61,19,13], 26, 61⟩]
    (all_cons_true s2043 (all_cons_true s3276 (all_cons_true s3284 rfl))) (by decide +kernel)

end SevenSegments
