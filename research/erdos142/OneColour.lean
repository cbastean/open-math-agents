import Mathlib

/-! A finite palette can be replaced by one colour without increasing the constant in the
weighted three-progression bound. Restrict to a suitable colour class and count only actual
progressions in that class. The argument uses the cubic power-mean inequality and is valid for
every nonempty input, including uneven colour classes and arbitrary supersets of the exceptions. -/

namespace Erdos142OneColour

open Finset

/-- Oriented nonconstant three-term progressions whose first term belongs to `B`. -/
def triples (N : ℕ) (B : Finset ℕ) : Finset (ℕ × ℕ) :=
  (B ×ˢ Icc 1 N).filter (fun p => p.1 + p.2 ∈ B ∧ p.1 + 2*p.2 ∈ B)

theorem choose_class {q s e a K N : ℕ} (b w : Fin q → ℕ)
    (hen : 0 < s) (hs : ∑ i, b i = s) (he : ∑ i, w i ≤ e)
    (hc : a^3*q^2*(s+e) ≤ K*N*s^3) :
    ∃ i, 0 < b i ∧ a^3*(b i+w i) ≤ K*N*b i^3 := by
  have hq : 0 < q := by
    by_contra! hz
    obtain rfl : q = 0 := by omega
    simp at hs
    omega
  have powb : s^3 ≤ q^2*(∑ i, b i^3) := by
    simpa [hs] using pow_sum_le_card_mul_sum_pow (s := (univ : Finset (Fin q)))
      (f := b) (fun i _ => Nat.zero_le (b i)) 2
  have hz : ∃ i, 0 < b i := by
    by_contra! h
    have h0 : ∀ i, b i = 0 := fun i => Nat.eq_zero_of_le_zero (h i)
    simp [h0] at hs
    omega
  obtain ⟨j,hj⟩ := hz
  by_contra! bad
  have weak (i : Fin q) : K*N*b i^3 ≤ a^3*(b i+w i) := by
    by_cases hp : 0 < b i
    · exact (bad i hp).le
    · simp [show b i=0 by omega]
  have lt := Finset.sum_lt_sum (s := (univ : Finset (Fin q))) (fun i _ => weak i)
    ⟨j, mem_univ j, bad j hj⟩
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, hs] at lt
  have ht := lt_of_lt_of_le lt (Nat.mul_le_mul_left _ (Nat.add_le_add_left he s))
  have hq2 : 0 < q^2 := by positivity
  have hfalse := calc
    a^3*q^2*(s+e) ≤ K*N*s^3 := hc
    _ ≤ K*N*(q^2*(∑ i, b i^3)) := Nat.mul_le_mul_left _ powb
    _ = q^2*(K*N*(∑ i, b i^3)) := by ring
    _ < q^2*(a^3*(s+e)) := Nat.mul_lt_mul_of_pos_left ht hq2
    _ = a^3*q^2*(s+e) := by ring
  exact (lt_irrefl _ hfalse)

/-- Compress a chart to one of its colour classes, preserving the exact constant `K`. -/
theorem compress {A B : Finset ℕ} {N K q : ℕ} (hB : B ⊆ A) (hne : B.Nonempty)
    (c : ℕ → Fin q) (E : Finset (ℕ × ℕ))
    (cover : ∀ a t : ℕ, 0<t → a∈B → a+t∈B → a+2*t∈B →
      c a = c (a+t) → c (a+t) = c (a+2*t) → (a,t)∈E)
    (cost : A.card^3*q^2*(B.card+E.card) ≤ K*N*B.card^3) :
    ∃ S ⊆ A, S.Nonempty ∧ A.card^3*(S.card+(triples N S).card) ≤ K*N*S.card^3 := by
  classical
  let S (i : Fin q) := B.filter (fun x => c x=i)
  let F (i : Fin q) := E.filter (fun z => c z.1=i)
  have hs : ∑ i, (S i).card = B.card := by
    simpa [S] using Finset.sum_card_fiberwise_eq_card_filter B (univ : Finset (Fin q)) c
  have he : ∑ i, (F i).card = E.card := by
    simpa [F] using Finset.sum_card_fiberwise_eq_card_filter E (univ : Finset (Fin q)) (fun z => c z.1)
  obtain ⟨i,hi,hc⟩ := choose_class (fun i => (S i).card) (fun i => (F i).card)
    (card_pos.mpr hne) hs he.le cost
  have hsub : triples N (S i) ⊆ F i := by
    intro z hz
    obtain ⟨⟨ha,ht⟩,hm,hz'⟩ := (show (z.1∈S i ∧ z.2∈Icc 1 N) ∧ z.1+z.2∈S i ∧ z.1+2*z.2∈S i by
      simpa [triples] using hz)
    obtain ⟨ha0,ha1⟩ := mem_filter.mp ha
    obtain ⟨hm0,hm1⟩ := mem_filter.mp hm
    obtain ⟨hz0,hz1⟩ := mem_filter.mp hz'
    exact mem_filter.mpr ⟨cover z.1 z.2 (mem_Icc.mp ht).1 ha0 hm0 hz0 (ha1.trans hm1.symm)
      (hm1.trans hz1.symm), ha1⟩
  refine ⟨S i, (filter_subset _ _).trans hB, card_pos.mp hi, ?_⟩
  exact (Nat.mul_le_mul_left _ (Nat.add_le_add_left (card_le_card hsub) _)).trans hc

/-- For a subset of `[1,N]`, the original weighted colouring condition is equivalent, with the
same `K`, to a cardinality estimate involving only an uncoloured subset and its own triples. -/
theorem chart_iff {A : Finset ℕ} {N K : ℕ} (hA : A ⊆ Icc 1 N) :
    (∃ B ⊆ A, B.Nonempty ∧ ∃ (q : ℕ) (c : ℕ → Fin q) (E : Finset (ℕ × ℕ)),
      (∀ a t : ℕ, 0<t → a∈B → a+t∈B → a+2*t∈B →
        c a = c (a+t) → c (a+t) = c (a+2*t) → (a,t)∈E) ∧
      A.card^3*q^2*(B.card+E.card) ≤ K*N*B.card^3) ↔
    (∃ S ⊆ A, S.Nonempty ∧ A.card^3*(S.card+(triples N S).card) ≤ K*N*S.card^3) := by
  constructor
  · rintro ⟨B,hB,hne,q,c,E,hcov,hcost⟩
    exact compress hB hne c E hcov hcost
  · rintro ⟨S,hS,hne,hcost⟩
    refine ⟨S,hS,hne,1,(fun _ => 0),triples N S,?_,by simpa using hcost⟩
    intro a t ht ha hm hl _ _
    have hup := (mem_Icc.mp (hA (hS hm))).2
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,mem_Icc.mpr ⟨ht,by omega⟩⟩,hm,hl⟩

end Erdos142OneColour
