import PartNineteen009

/-! Kernel replay of a bounded group of independent branches. -/
open FrontierChecker
namespace RequireNineteen
set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s81 : valid (DivisorExclusions.keep [19]) 24 ⟨0, [895423,524287,131071,80263,16381,1951], 106, 895423⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s82 : valid (DivisorExclusions.keep [19]) 25 ⟨0, [524287,131071,80263,16381,1951,823,17], 100, 524287⟩ = true := by
  exact join_segment [⟨0, [1048573,131071,80263,16381,1951,823,17], 101, 1048573⟩, ⟨0, [1114111,524287,131071,80263,16381,1951,823], 116, 1114111⟩, ⟨0, [895423,524287,131071,80263,16381,1951], 106, 895423⟩]
    (all_cons_true s78 (all_cons_true s80 (all_cons_true s81 rfl))) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s83 : valid (DivisorExclusions.keep [19]) 26 ⟨0, [131071,80263,16381,1951,823,17], 81, 131071⟩ = true := by
  exact join_segment [⟨0, [524287,131071,80263,16381,1951,823,17], 100, 524287⟩]
    (all_cons_true s82 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s84 : valid (DivisorExclusions.keep [19]) 27 ⟨0, [80263,16381,1951,823,17], 64, 80263⟩ = true := by
  exact join_segment [⟨0, [131071,80263,16381,1951,823,17], 81, 131071⟩]
    (all_cons_true s83 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s85 : valid (DivisorExclusions.keep [19]) 26 ⟨0, [132667,131071,16381,823,127,79], 80, 132667⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s86 : valid (DivisorExclusions.keep [19]) 27 ⟨0, [131071,16381,1951,823,127,79,17], 78, 131071⟩ = true := by
  exact join_segment [⟨0, [132667,131071,16381,823,127,79], 80, 132667⟩]
    (all_cons_true s85 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s87 : valid (DivisorExclusions.keep [19]) 28 ⟨0, [16381,1951,823,127,79,17], 61, 16381⟩ = true := by
  exact join_segment [⟨0, [80263,16381,1951,823,17], 64, 80263⟩, ⟨0, [131071,16381,1951,823,127,79,17], 78, 131071⟩]
    (all_cons_true s84 (all_cons_true s86 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s88 : valid (DivisorExclusions.keep [19]) 29 ⟨0, [8191,1951,823,127,79,17], 60, 8191⟩ = true := by
  exact join_segment [⟨0, [15607,8191,823,127,79,17], 63, 15607⟩, ⟨0, [16381,1951,823,127,79,17], 61, 16381⟩]
    (all_cons_true s75 (all_cons_true s87 rfl)) (by decide +kernel)

end RequireNineteen
