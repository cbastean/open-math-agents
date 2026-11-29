import HotMain0085
import HotMain0096
import HotMain0099
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s3267 : ShapeChecker.valid (HotList128.window) (fun _ => true) 34 ⟨1, [61,47,19,13], 30, 61⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [127,61,47,19,13], 37, 127⟩, ⟨1, [103,61,47,19], 33, 103⟩, ⟨0, [113,61,47,13], 31, 113⟩]
    (all_cons_true s2894 (all_cons_true s3244 (all_cons_true s3266 rfl))) (by decide +kernel)

end SevenSegments
