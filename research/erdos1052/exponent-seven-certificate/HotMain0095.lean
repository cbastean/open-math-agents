import HotMain0085
import HotMain0089
import HotMain0091
import HotMain0094
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s1091 : ShapeChecker.valid (HotList128.window) (fun _ => true) 34 ⟨2, [73,31,13], 27, 73⟩ = true := by
  exact ShapeChecker.join_segment [⟨2, [127,73,31,13], 34, 127⟩, ⟨2, [103,73,31], 30, 103⟩]
    (all_cons_true s689 (all_cons_true s1090 rfl)) (by decide +kernel)

theorem s1961 : ShapeChecker.valid (HotList128.window) (fun _ => true) 33 ⟨0, [383,47,37,31,13], 37, 383⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [751,383,37,31,13], 41, 751⟩]
    (all_cons_true s1960 rfl) (by decide +kernel)

theorem s2715 : ShapeChecker.valid (HotList128.window) (fun _ => true) 32 ⟨0, [191,127,61,47,19,13], 43, 191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [607,191,127,61,47,13], 48, 607⟩, ⟨0, [487,191,127,47,19,13], 46, 487⟩]
    (all_cons_true s2687 (all_cons_true s2714 rfl)) (by decide +kernel)

theorem s2866 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [1213,751,383,127,61,13], 54, 1213⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1531,1213,751,127,61,13], 56, 1531⟩]
    (all_cons_true s2865 rfl) (by decide +kernel)

theorem s3140 : ShapeChecker.valid (HotList128.window) (fun _ => true) 32 ⟨0, [383,103,61,47,19], 40, 383⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [607,383,103,61,47], 45, 607⟩, ⟨0, [487,383,103,47,19], 43, 487⟩, ⟨0, [751,383,103,61,19], 44, 751⟩]
    (all_cons_true s3041 (all_cons_true s3108 (all_cons_true s3139 rfl))) (by decide +kernel)

theorem s3386 : ShapeChecker.valid (HotList128.window) (fun _ => true) 37 ⟨0, [17,13,5], 19, 17⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [31,17,13,5], 24, 31⟩]
    (all_cons_true s3385 rfl) (by decide +kernel)

end SevenSegments
