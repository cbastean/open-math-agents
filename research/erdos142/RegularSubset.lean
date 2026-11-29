import OneColour

/-! Every optimal subset in the uncoloured progression bound has controlled maximum degree. -/

namespace Erdos142OneColour

open Finset

def incident (x : ℕ) (w : ℕ × ℕ) : Prop :=
  x = w.1 ∨ x = w.1+w.2 ∨ x = w.1+2*w.2

instance (x : ℕ) (w : ℕ × ℕ) : Decidable (incident x w) := by unfold incident; infer_instance

def degree (N : ℕ) (S : Finset ℕ) (x : ℕ) : ℕ := ((triples N S).filter (incident x)).card

theorem count_erase (N : ℕ) (S : Finset ℕ) (x : ℕ) :
    (triples N (S.erase x)).card + degree N S x = (triples N S).card := by
  classical
  have eq : triples N (S.erase x) = (triples N S).filter (fun w => ¬incident x w) := by
    ext w
    simp only [triples,mem_filter,mem_product,mem_erase,incident]
    grind
  rw [eq,add_comm]
  exact card_filter_add_card_filter_not (incident x)

/-- An optimal uncoloured subset exists, and comparison with every nonempty subset uses only naturals. -/
theorem exists_min_subset {N : ℕ} {A : Finset ℕ} (hne : A.Nonempty) :
    ∃ S ⊆ A, S.Nonempty ∧ ∀ T ⊆ A, T.Nonempty →
      (S.card+(triples N S).card)*T.card^3 ≤ (T.card+(triples N T).card)*S.card^3 := by
  classical
  let choices := A.powerset.erase ∅
  have hin : A ∈ choices := mem_erase.mpr ⟨hne.ne_empty, mem_powerset.mpr Subset.rfl⟩
  let cost (T : Finset ℕ) : ℚ := ((T.card+(triples N T).card : ℕ) : ℚ)/((T.card:ℚ)^3)
  obtain ⟨S,hS,hmin⟩ := exists_min_image choices cost ⟨A,hin⟩
  obtain ⟨ns,sub⟩ := mem_erase.mp hS
  have hp : 0 < S.card := card_pos.mpr (nonempty_iff_ne_empty.mpr ns)
  refine ⟨S,mem_powerset.mp sub,nonempty_iff_ne_empty.mpr ns,?_⟩
  intro T hT ht
  have h0 := hmin T (mem_erase.mpr ⟨ht.ne_empty,mem_powerset.mpr hT⟩)
  have htpos : 0 < T.card := card_pos.mpr ht
  have hs' : (0:ℚ) < S.card := by exact_mod_cast hp
  have ht' : (0:ℚ) < T.card := by exact_mod_cast htpos
  have hcross := (div_le_div_iff₀ (pow_pos hs' 3) (pow_pos ht' 3)).mp h0
  exact_mod_cast hcross

private theorem delete_arith {s t e f d : ℕ} (hs : t+1=s) (he : f+d=e)
    (hmin : (s+e)*t^3 ≤ (t+f)*s^3) : s*d ≤ 3*e+2*s := by
  subst s e
  have more : (t+1)^3 ≤ t^3+3*(t+1)^2 := by nlinarith only [Nat.zero_le t]
  have mult := Nat.mul_le_mul_left (t+1+(f+d)) more
  have bound : (t+1)*d * ((t+1)^2) ≤ (3*(f+d)+2*(t+1))*((t+1)^2) := by
    nlinarith only [hmin,mult]
  exact Nat.le_of_mul_le_mul_right bound (by positivity)

/-- In a minimizing subset, every point lies in at most two more progressions than the average
incidence count `3*T(S)/|S|`. -/
theorem degree_of_min {A S : Finset ℕ} {N : ℕ} (hS : S ⊆ A) (hsize : 2 ≤ S.card)
    (hmin : ∀ T ⊆ A, T.Nonempty → (S.card+(triples N S).card)*T.card^3 ≤
      (T.card+(triples N T).card)*S.card^3) {x : ℕ} (hx : x ∈ S) :
    S.card*degree N S x ≤ 3*(triples N S).card+2*S.card := by
  classical
  have hcount : (S.erase x).card+1=S.card := card_erase_add_one hx
  have hne : (S.erase x).Nonempty := card_pos.mp (by omega)
  exact delete_arith hcount (count_erase N S x)
    (hmin (S.erase x) ((erase_subset _ _).trans hS) hne)

end Erdos142OneColour
