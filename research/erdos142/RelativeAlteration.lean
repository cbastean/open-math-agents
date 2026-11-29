import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2

/-!
The fixed-size alteration lemma `Cross142.triple_alteration` in @connoranderson's PR #37334
counts independent sets in a 3-uniform hypergraph. Its sampling calculation credits
@dwilfand-sys. @dongbei-vb reported the factor-64 chart-to-relative-extraction
argument on the large-sumset board (note #218158) and a factor-16 thinning lemma
in a different formulation on the small-sumset board (note #236691).
Here the independence number is explicitly Mathlib's `addRothNumber S`, and
the extracted set lies inside the particular nonempty chart piece `S`.
-/

namespace Cross142Relative

open Finset

/-- Each nonconstant unordered progression has one orientation with positive step. -/
def triples (N : ℕ) (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  (S ×ˢ Icc 1 N).filter (fun p => p.1+p.2 ∈ S ∧ p.1+2*p.2 ∈ S)

private def vertices (p : ℕ × ℕ) : Finset ℕ :=
  {p.1, p.1+p.2, p.1+2*p.2}

/-- Relative alteration with the independence number of the original set. -/
theorem relative_alteration {N : ℕ} (S : Finset ℕ) (hS : S ⊆ Icc 1 N) :
    S.card^3 ≤ 64*(S.card+(triples N S).card)*(addRothNumber S)^2 := by
  classical
  have edgeInfo {p : ℕ × ℕ} (hp : p ∈ triples N S) :
      (p.1 ∈ S ∧ p.2 ∈ Icc 1 N) ∧ p.1+p.2 ∈ S ∧ p.1+2*p.2 ∈ S := by
    simpa [triples] using hp
  have hsub p (hp : p ∈ triples N S) : vertices p ⊆ S := by
    simpa only [vertices, insert_subset_iff, singleton_subset_iff] using
      And.intro (edgeInfo hp).1.1 (edgeInfo hp).2
  have hcard p (hp : p ∈ triples N S) : (vertices p).card = 3 := by
    have hd := (mem_Icc.mp (edgeInfo hp).1.2).1
    have h₁ : p.1 ≠ p.1+p.2 := by omega
    have h₂ : p.1 ≠ p.1+2*p.2 := by omega
    have h₃ : p.1+p.2 ≠ p.1+2*p.2 := by omega
    unfold vertices
    rw [card_insert_of_notMem (by simpa only [mem_insert, mem_singleton] using not_or_intro h₁ h₂),
      card_insert_of_notMem (by simpa only [mem_singleton] using h₃)]
    simp
  have hremove (T : Finset ℕ) (hT : T ⊆ S) :
      T.card ≤ addRothNumber S + ((triples N S).filter (fun p => vertices p ⊆ T)).card := by
    let bad := (triples N S).filter (fun p => vertices p ⊆ T)
    let U := T \ bad.image Prod.fst
    have hUT : U ⊆ T := sdiff_subset
    have ordered {a b c : ℕ} (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U)
        (hlt : a < b) (heq : a+c = b+b) : False := by
      let d := b-a
      have h₁ : a+d = b := by dsimp [d]; omega
      have h₂ : a+2*d = c := by dsimp [d]; omega
      have hbN := (mem_Icc.mp (hS (hT (hUT hb)))).2
      have hstep : d ∈ Icc 1 N := mem_Icc.mpr (by dsimp [d]; omega)
      have hedge : (a,d) ∈ triples N S := mem_filter.mpr
        ⟨mem_product.mpr ⟨hT (hUT ha), hstep⟩,
          by simpa only [h₁, h₂] using And.intro (hT (hUT hb)) (hT (hUT hc))⟩
      have hkeep : vertices (a,d) ⊆ T := by
        simp only [vertices, insert_subset_iff, singleton_subset_iff, h₁, h₂]
        exact ⟨hUT ha, hUT hb, hUT hc⟩
      exact (mem_sdiff.mp ha).2 (mem_image.mpr ⟨(a,d), mem_filter.mpr ⟨hedge,hkeep⟩, rfl⟩)
    have hfree : ThreeAPFree (U : Set ℕ) := by
      intro a ha b hb c hc heq
      rcases lt_trichotomy a b with h | h | h
      · exact (ordered ha hb hc h heq).elim
      · exact h
      · exact (ordered hc hb ha (by omega) (by omega)).elim
    exact (card_le_card_sdiff_add_card (s := T) (t := bad.image Prod.fst)).trans
      (Nat.add_le_add (hfree.le_addRothNumber (hUT.trans hT)) card_image_le)
  simpa only [mul_right_comm] using
    Cross142.triple_alteration S (triples N S) vertices (addRothNumber S) hsub hcard hremove

/-- A nonempty one-colour chart gives a three-progression-free subset of that same
piece, with a factor 64 in the square-size bound. -/
theorem extract_from_chart {N K a : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 N) (hne : S.Nonempty)
    (hchart : a^3*(S.card+(triples N S).card) ≤ K*N*S.card^3) :
    ∃ U ⊆ S, U.Nonempty ∧ ThreeAPFree (U : Set ℕ) ∧ a^3 ≤ 64*K*N*U.card^2 := by
  obtain ⟨U,hUS,hcard,hfree⟩ := addRothNumber_spec S
  have hpos := card_pos.mpr hne
  have hh := relative_alteration S hS
  rw [← hcard] at hh
  have hu : U.Nonempty := by
    apply card_pos.mp
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz] at hh
    exact (Nat.not_lt_of_ge hh) (by simpa using pow_pos hpos 3)
  refine ⟨U,hUS,hu,hfree,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (show 0 < S.card+(triples N S).card by omega)
  calc
    a^3*(S.card+(triples N S).card) ≤ K*N*S.card^3 := hchart
    _ ≤ K*N*(64*(S.card+(triples N S).card)*U.card^2) := Nat.mul_le_mul_left _ hh
    _ = 64*K*N*U.card^2*(S.card+(triples N S).card) := by ring

/-- If a different piece `B` supplies the chart, any piece `S` whose normalized
triple count is at most that of `B` also supplies the extracted independent set. -/
theorem extract_from_better_piece {N K a : ℕ} {S B : Finset ℕ}
    (hS : S ⊆ Icc 1 N) (hne : S.Nonempty) (hB : B.Nonempty)
    (hbetter : (S.card+(triples N S).card)*B.card^3 ≤ (B.card+(triples N B).card)*S.card^3)
    (hchart : a^3*(B.card+(triples N B).card) ≤ K*N*B.card^3) :
    ∃ U ⊆ S, U.Nonempty ∧ ThreeAPFree (U : Set ℕ) ∧ a^3 ≤ 64*K*N*U.card^2 := by
  apply extract_from_chart hS hne
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (card_pos.mpr hB) 3)
  calc
    a^3*(S.card+(triples N S).card)*B.card^3
        = a^3*((S.card+(triples N S).card)*B.card^3) := by ring
    _ ≤ a^3*((B.card+(triples N B).card)*S.card^3) := Nat.mul_le_mul_left _ hbetter
    _ = (a^3*(B.card+(triples N B).card))*S.card^3 := by ring
    _ ≤ (K*N*B.card^3)*S.card^3 := Nat.mul_le_mul_right _ hchart
    _ = K*N*S.card^3*B.card^3 := by ring

end Cross142Relative
