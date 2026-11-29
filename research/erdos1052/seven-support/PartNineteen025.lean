import PartNineteen024

/-! Kernel replay of a bounded group of independent branches. -/
open FrontierChecker
namespace RequireNineteen
set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s201 : valid (DivisorExclusions.keep [19]) 22 ⟨0, [524221,131071,52321,7927,2143,631], 94, 524221⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s202 : valid (DivisorExclusions.keep [19]) 23 ⟨0, [262111,131071,52321,7927,2143,631], 93, 262111⟩ = true := by
  exact join_segment [⟨0, [524221,131071,52321,7927,2143,631], 94, 524221⟩]
    (all_cons_true s201 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s203 : valid (DivisorExclusions.keep [19]) 24 ⟨0, [131071,52321,8191,7927,2143,631], 88, 131071⟩ = true := by
  exact join_segment [⟨0, [262111,131071,52321,7927,2143,631], 93, 262111⟩]
    (all_cons_true s202 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s204 : valid (DivisorExclusions.keep [19]) 25 ⟨0, [52321,8191,7927,2143,631], 71, 52321⟩ = true := by
  exact join_segment [⟨0, [131071,52321,8191,7927,2143,631], 88, 131071⟩]
    (all_cons_true s203 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s205 : valid (DivisorExclusions.keep [19]) 26 ⟨0, [26161,8191,7927,2143,631], 70, 26161⟩ = true := by
  exact join_segment [⟨0, [52321,8191,7927,2143,631], 71, 52321⟩]
    (all_cons_true s204 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s206 : valid (DivisorExclusions.keep [19]) 26 ⟨0, [16381,7927,2143,631,127,103], 70, 16381⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s207 : valid (DivisorExclusions.keep [19]) 27 ⟨0, [8191,7927,2143,631,127,103], 69, 8191⟩ = true := by
  exact join_segment [⟨0, [26161,8191,7927,2143,631], 70, 26161⟩, ⟨0, [16381,7927,2143,631,127,103], 70, 16381⟩]
    (all_cons_true s205 (all_cons_true s206 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s208 : valid (DivisorExclusions.keep [19]) 28 ⟨0, [7927,2143,631,127,103], 56, 7927⟩ = true := by
  exact join_segment [⟨0, [8191,7927,2143,631,127,103], 69, 8191⟩]
    (all_cons_true s207 rfl) (by decide +kernel)

end RequireNineteen
