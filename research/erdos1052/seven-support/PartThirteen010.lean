import PartThirteen009

/-! Kernel replay of a bounded group of independent branches. -/
open FrontierChecker
namespace RequireThirteen
set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s81 : valid (DivisorExclusions.keep [13]) 24 ⟨0, [524287,138493,16381,1021,127,61], 82, 524287⟩ = true := by
  exact join_segment [⟨0, [7995391,524287,138493,16381,1021,127], 99, 7995391⟩]
    (all_cons_true s80 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s82 : valid (DivisorExclusions.keep [13]) 25 ⟨0, [138493,16381,1021,127,61], 63, 138493⟩ = true := by
  exact join_segment [⟨0, [524287,138493,16381,1021,127,61], 82, 524287⟩]
    (all_cons_true s81 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s83 : valid (DivisorExclusions.keep [13]) 26 ⟨0, [69247,16381,1021,127,61], 62, 69247⟩ = true := by
  exact join_segment [⟨0, [138493,16381,1021,127,61], 63, 138493⟩]
    (all_cons_true s82 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s84 : valid (DivisorExclusions.keep [13]) 26 ⟨0, [130687,16381,541,127,61], 62, 130687⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s85 : valid (DivisorExclusions.keep [13]) 27 ⟨0, [16381,1021,541,127,61], 55, 16381⟩ = true := by
  exact join_segment [⟨0, [69247,16381,1021,127,61], 62, 69247⟩, ⟨0, [130687,16381,541,127,61], 62, 130687⟩]
    (all_cons_true s83 (all_cons_true s84 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s86 : valid (DivisorExclusions.keep [13]) 26 ⟨0, [130687,15493,8191,541], 62, 130687⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s87 : valid (DivisorExclusions.keep [13]) 27 ⟨0, [15493,8191,1021,541], 55, 15493⟩ = true := by
  exact join_segment [⟨0, [130687,15493,8191,541], 62, 130687⟩]
    (all_cons_true s86 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s88 : valid (DivisorExclusions.keep [13]) 28 ⟨0, [8191,1021,541,127,61], 54, 8191⟩ = true := by
  exact join_segment [⟨0, [16381,1021,541,127,61], 55, 16381⟩, ⟨0, [15493,8191,1021,541], 55, 15493⟩]
    (all_cons_true s85 (all_cons_true s87 rfl)) (by decide +kernel)

end RequireThirteen
