import HotMain0054
import HotMain0071
import HotMain0077
import HotMain0085
import HotMain0086
import HotMain0095
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s1968 : ShapeChecker.valid (HotList128.window) (fun _ => true) 34 ⟨1, [47,37,31,13], 30, 47⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [383,47,37,31,13], 37, 383⟩, ⟨0, [191,47,37,31,13], 36, 191⟩]
    (all_cons_true s1961 (all_cons_true s1967 rfl)) (by decide +kernel)

theorem s2867 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [751,607,383,127,61,13], 53, 751⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1213,751,383,127,61,13], 54, 1213⟩]
    (all_cons_true s2866 rfl) (by decide +kernel)

theorem s3244 : ShapeChecker.valid (HotList128.window) (fun _ => true) 33 ⟨1, [103,61,47,19], 33, 103⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [383,103,61,47,19], 40, 383⟩, ⟨1, [151,103,61,47], 36, 151⟩, ⟨0, [227,103,61,47], 35, 227⟩, ⟨0, [191,103,61,47,19], 39, 191⟩, ⟨1, [487,103,47,19], 36, 487⟩, ⟨0, [281,103,61,19], 34, 281⟩]
    (all_cons_true s3140 (all_cons_true s3200 (all_cons_true s3218 (all_cons_true s3227 (all_cons_true s3240 (all_cons_true s3243 rfl)))))) (by decide +kernel)

end SevenSegments
