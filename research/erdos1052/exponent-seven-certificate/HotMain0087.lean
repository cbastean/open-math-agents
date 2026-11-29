import HotMain0085
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s3375 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [3967,823,631,127,67], 53, 3967⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [7933,823,631,127,67], 54, 7933⟩]
    (all_cons_true s3374 rfl) (by decide +kernel)

theorem s3426 : ShapeChecker.valid (HotList128.window) (fun _ => true) 33 ⟨0, [73,61,17,7], 28, 73⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [127,73,61,17,7], 35, 127⟩]
    (all_cons_true s3425 rfl) (by decide +kernel)

end SevenSegments
