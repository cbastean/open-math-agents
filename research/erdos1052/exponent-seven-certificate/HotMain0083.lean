import HotMain0073
import HotMain0080
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s3411 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [223,127,73,61,17], 40, 223⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [487,223,127,73,17], 43, 487⟩, ⟨0, [1087,223,127,73,61], 46, 1087⟩]
    (all_cons_true s3400 (all_cons_true s3410 rfl)) (by decide +kernel)

end SevenSegments
