import PartThirteen013

/-! Kernel replay of a bounded group of independent branches. -/
open FrontierChecker
namespace RequireThirteen
set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s113 : valid (DivisorExclusions.keep [13]) 31 ⟨0, [223,127,67,61,37], 41, 223⟩ = true := by
  exact join_segment [⟨0, [1783,127,67,61,37], 44, 1783⟩, ⟨0, [1951,223,127,67,37], 46, 1951⟩]
    (all_cons_true s107 (all_cons_true s112 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s114 : valid (DivisorExclusions.keep [13]) 32 ⟨0, [127,67,61,37,7], 36, 127⟩ = true := by
  exact join_segment [⟨0, [223,127,67,61,37], 41, 223⟩]
    (all_cons_true s113 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s115 : valid (DivisorExclusions.keep [13]) 33 ⟨0, [67,61,37,7], 29, 67⟩ = true := by
  exact join_segment [⟨0, [127,67,61,37,7], 36, 127⟩]
    (all_cons_true s114 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s116 : valid (DivisorExclusions.keep [13]) 34 ⟨0, [61,37,17,7], 27, 61⟩ = true := by
  exact join_segment [⟨0, [73,61,17,7], 28, 73⟩, ⟨0, [67,61,37,7], 29, 67⟩]
    (all_cons_true s100 (all_cons_true s115 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s117 : valid (DivisorExclusions.keep [13]) 35 ⟨0, [37,31,17,7], 26, 37⟩ = true := by
  exact join_segment [⟨0, [61,37,17,7], 27, 61⟩]
    (all_cons_true s116 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s118 : valid (DivisorExclusions.keep [13]) 36 ⟨0, [31,19,17,7], 25, 31⟩ = true := by
  exact join_segment [⟨0, [37,31,17,7], 26, 37⟩]
    (all_cons_true s117 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s119 : valid (DivisorExclusions.keep [13]) 37 ⟨0, [19,17,7], 20, 19⟩ = true := by
  exact join_segment [⟨0, [31,19,17,7], 25, 31⟩]
    (all_cons_true s118 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s120 : valid (DivisorExclusions.keep [13]) 38 ⟨0, [17,7,5], 18, 17⟩ = true := by
  exact join_segment [⟨0, [19,17,7], 20, 19⟩]
    (all_cons_true s119 rfl) (by decide +kernel)

end RequireThirteen
