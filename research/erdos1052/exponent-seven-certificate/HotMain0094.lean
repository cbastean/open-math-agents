import HotMain0008
import HotMain0080
import HotMain0081
import HotMain0090
import HotMain0092
import HotMain0093
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s689 : ShapeChecker.valid (HotList128.window) (fun _ => true) 33 ⟨2, [127,73,31,13], 34, 127⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [191,127,73,31,13], 40, 191⟩, ⟨1, [383,127,73,31,13], 41, 383⟩, ⟨1, [311,127,73,31], 37, 311⟩]
    (all_cons_true s472 (all_cons_true s672 (all_cons_true s688 rfl))) (by decide +kernel)

theorem s1090 : ShapeChecker.valid (HotList128.window) (fun _ => true) 33 ⟨2, [103,73,31], 30, 103⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [383,103,73,31], 37, 383⟩, ⟨1, [617,73,31], 31, 617⟩]
    (all_cons_true s1088 (all_cons_true s1089 rfl)) (by decide +kernel)

theorem s1960 : ShapeChecker.valid (HotList128.window) (fun _ => true) 32 ⟨0, [751,383,37,31,13], 41, 751⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [991,751,383,37,13], 46, 991⟩, ⟨0, [1531,751,37,31,13], 43, 1531⟩]
    (all_cons_true s1940 (all_cons_true s1959 rfl)) (by decide +kernel)

theorem s2040 : ShapeChecker.valid (HotList128.window) (fun _ => true) 34 ⟨2, [103,37,31], 29, 103⟩ = true := by
  exact ShapeChecker.join_segment [⟨2, [127,103,37,31], 36, 127⟩]
    (all_cons_true s2039 rfl) (by decide +kernel)

theorem s2687 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [607,191,127,61,47,13], 48, 607⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [751,607,191,127,61,13], 52, 751⟩]
    (all_cons_true s2686 rfl) (by decide +kernel)

theorem s2865 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [1531,1213,751,127,61,13], 56, 1531⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1663,1531,1213,751,127,61], 63, 1663⟩]
    (all_cons_true s2864 rfl) (by decide +kernel)

theorem s3041 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [607,383,103,61,47], 45, 607⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [751,607,383,103,61], 49, 751⟩, ⟨0, [823,607,383,61,47], 48, 823⟩]
    (all_cons_true s3023 (all_cons_true s3040 rfl)) (by decide +kernel)

theorem s3385 : ShapeChecker.valid (HotList128.window) (fun _ => true) 36 ⟨0, [31,17,13,5], 24, 31⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [61,17,13,5], 25, 61⟩, ⟨0, [67,31,13,5], 26, 67⟩]
    (all_cons_true s3344 (all_cons_true s3384 rfl)) (by decide +kernel)

end SevenSegments
