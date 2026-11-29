import PartThirteen003

/-! Kernel replay of a bounded group of independent branches. -/
open FrontierChecker
namespace RequireThirteen
set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s33 : valid (DivisorExclusions.keep [13]) 29 ⟨0, [8191,487,223,127,73,17], 56, 8191⟩ = true := by
  exact join_segment [⟨0, [18541,8191,487,223,17], 57, 18541⟩, ⟨0, [15583,8191,223,127,73,17], 61, 15583⟩, ⟨0, [16381,487,223,127,73,17], 57, 16381⟩, ⟨0, [34543,8191,487,223,73], 60, 34543⟩]
    (all_cons_true s21 (all_cons_true s28 (all_cons_true s30 (all_cons_true s32 rfl)))) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s34 : valid (DivisorExclusions.keep [13]) 30 ⟨0, [487,223,127,73,17], 43, 487⟩ = true := by
  exact join_segment [⟨0, [8191,487,223,127,73,17], 56, 8191⟩]
    (all_cons_true s33 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s35 : valid (DivisorExclusions.keep [13]) 20 ⟨0, [16777183,524221,228223,131071,9343,1951,1087,127], 128, 16777183⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s36 : valid (DivisorExclusions.keep [13]) 21 ⟨0, [524287,524221,228223,131071,9343,1951,1087,127], 123, 524287⟩ = true := by
  exact join_segment [⟨0, [16777183,524221,228223,131071,9343,1951,1087,127], 128, 16777183⟩]
    (all_cons_true s35 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s37 : valid (DivisorExclusions.keep [13]) 22 ⟨0, [524221,228223,131071,9343,1951,1087,127], 104, 524221⟩ = true := by
  exact join_segment [⟨0, [524287,524221,228223,131071,9343,1951,1087,127], 123, 524287⟩]
    (all_cons_true s36 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s38 : valid (DivisorExclusions.keep [13]) 23 ⟨0, [262111,228223,131071,9343,1951,1087,127], 103, 262111⟩ = true := by
  exact join_segment [⟨0, [524221,228223,131071,9343,1951,1087,127], 104, 524221⟩]
    (all_cons_true s37 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s39 : valid (DivisorExclusions.keep [13]) 19 ⟨0, [4194271,2096893,524287,249727,228223,9343,1087,127], 137, 4194271⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s40 : valid (DivisorExclusions.keep [13]) 20 ⟨0, [2096893,524287,249727,228223,131071,9343,1087,127], 132, 2096893⟩ = true := by
  exact join_segment [⟨0, [4194271,2096893,524287,249727,228223,9343,1087,127], 137, 4194271⟩]
    (all_cons_true s39 rfl) (by decide +kernel)

end RequireThirteen
