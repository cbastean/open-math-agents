import HotMain0080
import HotMain0100
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s3276 : ShapeChecker.valid (HotList128.window) (fun _ => true) 35 ⟨1, [47,31,19,13], 29, 47⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [61,47,19,13], 30, 61⟩, ⟨1, [103,47,31,19], 32, 103⟩]
    (all_cons_true s3267 (all_cons_true s3275 rfl)) (by decide +kernel)

end SevenSegments
