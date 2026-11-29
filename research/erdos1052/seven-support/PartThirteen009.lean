import PartThirteen008

/-! Kernel replay of a bounded group of independent branches. -/
open FrontierChecker
namespace RequireThirteen
set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s73 : valid (DivisorExclusions.keep [13]) 25 ⟨0, [15607,9343,8191,3583,541,127], 77, 15607⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s74 : valid (DivisorExclusions.keep [13]) 26 ⟨0, [9343,8191,3583,1951,541,127], 74, 9343⟩ = true := by
  exact join_segment [⟨0, [15607,9343,8191,3583,541,127], 77, 15607⟩]
    (all_cons_true s73 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s75 : valid (DivisorExclusions.keep [13]) 27 ⟨0, [8191,3583,1951,541,127,73], 67, 8191⟩ = true := by
  exact join_segment [⟨0, [9343,8191,3583,1951,541,127], 74, 9343⟩]
    (all_cons_true s74 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s76 : valid (DivisorExclusions.keep [13]) 28 ⟨0, [3583,1951,541,127,73], 54, 3583⟩ = true := by
  exact join_segment [⟨0, [4327,3583,1951,127,73], 57, 4327⟩, ⟨0, [8191,3583,1951,541,127,73], 67, 8191⟩]
    (all_cons_true s72 (all_cons_true s75 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s77 : valid (DivisorExclusions.keep [13]) 28 ⟨0, [4327,1951,127,73,7], 48, 4327⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s78 : valid (DivisorExclusions.keep [13]) 29 ⟨0, [1951,541,127,73,7], 45, 1951⟩ = true := by
  exact join_segment [⟨0, [3583,1951,541,127,73], 54, 3583⟩, ⟨0, [4327,1951,127,73,7], 48, 4327⟩]
    (all_cons_true s76 (all_cons_true s77 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s79 : valid (DivisorExclusions.keep [13]) 22 ⟨0, [16777183,7995391,138493,16381,1021,127], 104, 16777183⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s80 : valid (DivisorExclusions.keep [13]) 23 ⟨0, [7995391,524287,138493,16381,1021,127], 99, 7995391⟩ = true := by
  exact join_segment [⟨0, [16777183,7995391,138493,16381,1021,127], 104, 16777183⟩]
    (all_cons_true s79 rfl) (by decide +kernel)

end RequireThirteen
