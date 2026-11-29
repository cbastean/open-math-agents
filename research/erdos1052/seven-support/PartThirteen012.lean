import PartThirteen011

/-! Kernel replay of a bounded group of independent branches. -/
open FrontierChecker
namespace RequireThirteen
set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s97 : valid (DivisorExclusions.keep [13]) 30 ⟨0, [487,271,127,73,7], 42, 487⟩ = true := by
  exact join_segment [⟨0, [3583,487,271,127,73], 51, 3583⟩]
    (all_cons_true s96 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s98 : valid (DivisorExclusions.keep [13]) 31 ⟨0, [271,127,73,61,7], 39, 271⟩ = true := by
  exact join_segment [⟨0, [541,127,73,61,7], 40, 541⟩, ⟨0, [487,271,127,73,7], 42, 487⟩]
    (all_cons_true s95 (all_cons_true s97 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s99 : valid (DivisorExclusions.keep [13]) 32 ⟨0, [127,73,61,17,7], 35, 127⟩ = true := by
  exact join_segment [⟨0, [223,127,73,61,17], 40, 223⟩, ⟨0, [271,127,73,61,7], 39, 271⟩]
    (all_cons_true s60 (all_cons_true s98 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s100 : valid (DivisorExclusions.keep [13]) 33 ⟨0, [73,61,17,7], 28, 73⟩ = true := by
  exact join_segment [⟨0, [127,73,61,17,7], 35, 127⟩]
    (all_cons_true s99 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s101 : valid (DivisorExclusions.keep [13]) 25 ⟨0, [63963007,1048573,2143,1783,127,37], 89, 63963007⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s102 : valid (DivisorExclusions.keep [13]) 26 ⟨0, [1048573,499711,2143,1783,127,37], 82, 1048573⟩ = true := by
  exact join_segment [⟨0, [63963007,1048573,2143,1783,127,37], 89, 63963007⟩]
    (all_cons_true s101 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s103 : valid (DivisorExclusions.keep [13]) 27 ⟨0, [524287,499711,2143,1783,127,37], 81, 524287⟩ = true := by
  exact join_segment [⟨0, [1048573,499711,2143,1783,127,37], 82, 1048573⟩]
    (all_cons_true s102 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s104 : valid (DivisorExclusions.keep [13]) 28 ⟨0, [499711,2143,1783,127,37], 62, 499711⟩ = true := by
  exact join_segment [⟨0, [524287,499711,2143,1783,127,37], 81, 524287⟩]
    (all_cons_true s103 rfl) (by decide +kernel)

end RequireThirteen
