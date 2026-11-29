import Mathlib

/-! An averaging bound for extracting a 3AP-free subset and the resulting one-colour chart. -/
namespace SparseRothChart
open Finset

/-- On a fixed sum fibre, the first-coordinate projection is injective and its image
is a reflection of a subset of D. -/
theorem average_on_sumset (A D : Finset ℕ) (hD : ThreeAPFree (D : Set ℕ)) :
    A.card * D.card ≤ ((A ×ˢ D).image (fun p => p.1+p.2)).card * addRothNumber A := by
  let f := fun p : ℕ × ℕ => p.1+p.2
  let F := fun t => (A ×ˢ D).filter (fun p => f p = t)
  have upper (t : ℕ) : (F t).card ≤ addRothNumber A := by
    let B := (F t).image Prod.fst
    have memB {x : ℕ} (hx : x ∈ B) : x ∈ A ∧ ∃ d ∈ D, x+d=t := by
      obtain ⟨⟨a,d⟩,had,rfl⟩ := mem_image.mp hx
      obtain ⟨ham,hs⟩ := mem_filter.mp had
      obtain ⟨ha,hd⟩ := mem_product.mp ham
      exact ⟨ha,d,hd,hs⟩
    have hfree : ThreeAPFree (B : Set ℕ) := by
      intro x hx y hy z hz he
      obtain ⟨dx,hdx,ex⟩ := (memB hx).2
      obtain ⟨dy,hdy,ey⟩ := (memB hy).2
      obtain ⟨dz,hdz,ez⟩ := (memB hz).2
      have hd := hD hdx hdy hdz (by omega)
      omega
    have hinj : Set.InjOn Prod.fst (F t : Set (ℕ × ℕ)) := by
      rintro ⟨x,d⟩ hx ⟨y,e⟩ hy he
      have hx' : x+d=t := (mem_filter.mp hx).2
      have hy' : y+e=t := (mem_filter.mp hy).2
      change x=y at he
      exact Prod.ext he (by omega)
    calc (F t).card = B.card := (card_image_of_injOn hinj).symm
         _ ≤ addRothNumber A := hfree.le_addRothNumber (fun _ hx => (memB hx).1)
  calc A.card * D.card = (A ×ˢ D).card := by rw [card_product]
       _ = ∑ t ∈ (A ×ˢ D).image f, (F t).card := card_eq_sum_card_image f _
       _ ≤ ∑ _t ∈ (A ×ˢ D).image f, addRothNumber A := sum_le_sum fun t _ => upper t
       _ = _ := by simp [f]

/-- An extremal set in range N leaves at most 2N−1 possible translates meeting A. -/
theorem extract {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 N) :
    ∃ B ⊆ A, ThreeAPFree (B : Set ℕ) ∧
      A.card * rothNumberNat N ≤ (2*N-1) * B.card := by
  obtain ⟨D,hsub,hcard,hfree⟩ := rothNumberNat_spec N
  obtain ⟨B,hBA,hBC,hB⟩ := addRothNumber_spec A
  refine ⟨B,hBA,hB,?_⟩
  have sumset : (A ×ˢ D).image (fun p => p.1+p.2) ⊆ Icc 1 (2*N-1) := by
    intro s hs
    obtain ⟨⟨a,d⟩,had,rfl⟩ := mem_image.mp hs
    obtain ⟨ha,hd⟩ := mem_product.mp had
    obtain ⟨ha1,haN⟩ := mem_Icc.mp (hA ha)
    have hdN := mem_range.mp (hsub hd)
    apply mem_Icc.mpr
    dsimp
    omega
  have hsum := card_le_card sumset
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hsum
  rw [← hcard, hBC]
  exact (average_on_sumset A D hfree).trans (Nat.mul_le_mul_right _ hsum)

/-- The size estimate required by the one-colour chart. -/
theorem sized_subset {N : ℕ} {A : Finset ℕ} (hN : 0 < N) (hA : A ⊆ Icc 1 N)
    (hpos : A.Nonempty) (hs : A.card*N ≤ (rothNumberNat N)^2) :
    ∃ B ⊆ A, B.Nonempty ∧ ThreeAPFree (B : Set ℕ) ∧ A.card^3 ≤ 4*N*B.card^2 := by
  obtain ⟨B,hBA,hB,hsize⟩ := extract hA
  have ha := card_pos.mpr hpos
  have hr : 0 < rothNumberNat N := by
    by_contra! h
    have hz : rothNumberNat N = 0 := by omega
    rw [hz, zero_pow (by decide)] at hs
    exact (not_lt_of_ge hs) (Nat.mul_pos ha hN)
  have hb : 0 < B.card := by
    by_contra! h
    have hz : B.card = 0 := by omega
    rw [hz,mul_zero] at hsize
    exact (not_lt_of_ge hsize) (Nat.mul_pos ha hr)
  have hm : A.card * rothNumberNat N ≤ 2*N*B.card :=
    hsize.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have h3 : A.card^3 ≤ 4*N*B.card^2 := by
    apply Nat.le_of_mul_le_mul_left _ hN
    calc N*A.card^3 = A.card^2*(A.card*N) := by ring
         _ ≤ A.card^2*(rothNumberNat N)^2 := Nat.mul_le_mul_left _ hs
         _ = (A.card*rothNumberNat N)^2 := by ring
         _ ≤ (2*N*B.card)^2 := Nat.pow_le_pow_left hm 2
         _ = N*(4*N*B.card^2) := by ring
  exact ⟨B,hBA,card_pos.mp hb,hB,h3⟩

def Chart (K N : ℕ) (A : Finset ℕ) : Prop :=
  ∃ B ⊆ A, B.Nonempty ∧ ∃ (q : ℕ) (c : ℕ → Fin q) (E : Finset (ℕ × ℕ)),
    (∀ a t : ℕ, 0 < t → a ∈ B → a+t ∈ B → a+2*t ∈ B →
      c a = c (a+t) → c (a+t) = c (a+2*t) → (a,t) ∈ E) ∧
    A.card^3*q^2*(B.card+E.card) ≤ K*N*B.card^3

/-- Use the singleton-colour, empty-exception construction from PR #44391. -/
theorem sparse_chart {N : ℕ} {A : Finset ℕ} (hN : 0 < N) (hA : A ⊆ Icc 1 N)
    (hpos : A.Nonempty) (hs : A.card*N ≤ (rothNumberNat N)^2) : Chart 4 N A := by
  obtain ⟨B,hBA,hposB,hB,h3⟩ := sized_subset hN hA hpos hs
  refine ⟨B,hBA,hposB,1,fun _ => 0,∅,?_,?_⟩
  · intro a t ht h0 h1 h2 _ _
    have he := hB h0 h1 h2 (by omega)
    omega
  · simpa [pow_succ, Nat.mul_assoc] using Nat.mul_le_mul_right B.card h3

/-- Behrend's theorem in Mathlib supplies the sparse-chart condition. -/
theorem sparse_of_behrend {N a : ℕ}
    (ha : (a : ℝ) ≤ (N : ℝ) * Real.exp (-8 * Real.sqrt (Real.log N))) :
    a*N ≤ (rothNumberNat N)^2 := by
  let x := Real.sqrt (Real.log N)
  have hb : (N : ℝ)*Real.exp (-4*x) ≤ rothNumberNat N := Behrend.roth_lower_bound
  have he : Real.exp (-8*x) = Real.exp (-4*x)^2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hreal : (a : ℝ) * N ≤ (rothNumberNat N : ℝ)^2 := by
    calc (a : ℝ)*N ≤ ((N : ℝ)*Real.exp (-8*x))*N := mul_le_mul_of_nonneg_right ha (by positivity)
         _ = ((N : ℝ)*Real.exp (-4*x))^2 := by rw [he]; ring
         _ ≤ (rothNumberNat N : ℝ)^2 := pow_le_pow_left₀ (by positivity) hb 2
  exact_mod_cast hreal

theorem behrend_chart {N : ℕ} {A : Finset ℕ} (hN : 0 < N) (hA : A ⊆ Icc 1 N)
    (hpos : A.Nonempty)
    (hs : (A.card : ℝ) ≤ (N : ℝ) * Real.exp (-8 * Real.sqrt (Real.log N))) : Chart 4 N A :=
  sparse_chart hN hA hpos (sparse_of_behrend hs)

end SparseRothChart
