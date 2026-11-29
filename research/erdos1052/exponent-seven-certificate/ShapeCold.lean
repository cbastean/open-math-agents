import ShapeRows
import ShapeWheel
import DivisorFilter

namespace ShapeCold

def window (low bound d : ℕ) : List ℕ :=
  let row := ShapeWheel.mask d
  (FrontierChecker.powers low bound d).filter fun k =>
    let y := 2^k*d-1
    ShapeWheel.accepts row k y && DivisorFilter.passes y

theorem window_complete {low bound d k y : ℕ} (hd : 0 < d) (hk : 1 ≤ k)
    (hlo : low < y) (hhi : y ≤ bound) (hs : y+1=2^k*d) (he : ShapeRows.eligible y) :
    k ∈ window low bound d := by
  have hm := FrontierChecker.power_complete hd hk hlo hhi hs
  have q : 2^k*d-1=y := by omega
  apply List.mem_filter.mpr
  refine ⟨hm, ?_⟩
  simp only [q, Bool.and_eq_true]
  exact ⟨ShapeWheel.accepts_of_prime he.1 hs, DivisorFilter.passes_of_prime he.1 he.2.1 he.2.2⟩

end ShapeCold
