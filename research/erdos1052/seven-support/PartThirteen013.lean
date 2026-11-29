import PartThirteen012

/-! Kernel replay of a bounded group of independent branches. -/
open FrontierChecker
namespace RequireThirteen
set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s105 : valid (DivisorExclusions.keep [13]) 29 ⟨0, [2143,1783,127,61,37], 49, 2143⟩ = true := by
  exact join_segment [⟨0, [499711,2143,1783,127,37], 62, 499711⟩]
    (all_cons_true s104 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s106 : valid (DivisorExclusions.keep [13]) 29 ⟨0, [8191,1783,127,67,61,37], 57, 8191⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s107 : valid (DivisorExclusions.keep [13]) 30 ⟨0, [1783,127,67,61,37], 44, 1783⟩ = true := by
  exact join_segment [⟨0, [2143,1783,127,61,37], 49, 2143⟩, ⟨0, [8191,1783,127,67,61,37], 57, 8191⟩]
    (all_cons_true s105 (all_cons_true s106 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s108 : valid (DivisorExclusions.keep [13]) 26 ⟨0, [131071,75181,2143,1951,223], 72, 131071⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s109 : valid (DivisorExclusions.keep [13]) 27 ⟨0, [75181,2143,1951,223], 55, 75181⟩ = true := by
  exact join_segment [⟨0, [131071,75181,2143,1951,223], 72, 131071⟩]
    (all_cons_true s108 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s110 : valid (DivisorExclusions.keep [13]) 28 ⟨0, [37591,2143,1951,223], 54, 37591⟩ = true := by
  exact join_segment [⟨0, [75181,2143,1951,223], 55, 75181⟩]
    (all_cons_true s109 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s111 : valid (DivisorExclusions.keep [13]) 29 ⟨0, [2143,1951,223,127,37], 51, 2143⟩ = true := by
  exact join_segment [⟨0, [37591,2143,1951,223], 54, 37591⟩]
    (all_cons_true s110 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s112 : valid (DivisorExclusions.keep [13]) 30 ⟨0, [1951,223,127,67,37], 46, 1951⟩ = true := by
  exact join_segment [⟨0, [2143,1951,223,127,37], 51, 2143⟩]
    (all_cons_true s111 rfl) (by decide +kernel)

end RequireThirteen
