import Albert142

/-! A formulation of the common open estimate using the largest independent
subset of the original input. It neither selects nor searches over minimizers. -/

namespace Albert142
open Finset AlbertBranches142
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1

private theorem empty_triples {V : Finset ℕ} (free : ThreeAPFree (V : Set ℕ)) (N : ℕ) :
    triples N V = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨hvd,hm,hl⟩ := mem_filter.mp hw
  obtain ⟨hv,hd⟩ := mem_product.mp hvd
  have dd := (mem_Icc.mp hd).1
  have hh := free hv hm hl (by omega)
  omega

/-- All minimizers have cardinality comparable to the SAME invariant of A.
The lower inequality uses only minimality, and no sampling. -/
theorem comparable {N : ℕ} {A S : Finset ℕ} (hA : A⊆Icc 1 N) (sub : S⊆A)
    (hs : S.Nonempty) (opt : minimizing N A S) :
    addRothNumber A ≤ S.card ∧ S.card ≤ 1166*addRothNumber A := by
  obtain ⟨U,hu,huCard,huFree⟩ := addRothNumber_spec A
  constructor
  · rw [←huCard]
    rcases U.eq_empty_or_nonempty with h | h
    · simp [h]
    have cmp := opt U hu h
    rw [empty_triples huFree N,card_empty,add_zero] at cmp
    have cube : S.card * U.card^3 ≤ U.card*S.card^3 :=
      (Nat.mul_le_mul_right _ (Nat.le_add_right S.card _)).trans cmp
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    apply Nat.le_of_mul_le_mul_right (c:=U.card*S.card) _ (Nat.mul_pos (card_pos.mpr h) (card_pos.mpr hs))
    calc _ = S.card*U.card^3 := by ring
         _ ≤ U.card*S.card^3 := cube
         _ = _ := by ring
  · obtain ⟨V,hV,hf,sz⟩ := free_fraction hA sub hs opt
    exact sz.trans (Nat.mul_le_mul_left _ (hf.le_addRothNumber (hV.trans sub)))

/-- The common estimate on A alone is equivalent to the original conjunction
of the two branch goals, with universal constants in both directions. -/
theorem branches_iff_roth : (H1 ∧ H2) ↔ ∃ K : ℕ, ∀ N A, ambient N A →
    A.card^3 ≤ K*N*(addRothNumber A)^2 := by
  rw [branches_iff_size]
  constructor
  · rintro ⟨D,sz⟩
    refine ⟨D*1166^2,?_⟩
    intro N A ha
    have hne : A.Nonempty := by
      have ht := ha.2.2.2.2.1
      by_contra! h
      simp [h] at ht
    obtain ⟨S,sub,hs,opt⟩ := exists_min_subset (triples N) hne
    have cmp := (comparable ha.2.1 sub hs opt).2
    calc _ ≤ D*N*S.card^2 := sz N A ha S sub hs opt
         _ ≤ D*N*(1166*addRothNumber A)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cmp 2)
         _ = _ := by ring
  · rintro ⟨K,h⟩
    refine ⟨K,?_⟩
    intro N A ha S sub hs opt
    have cmp := (comparable ha.2.1 sub hs opt).1
    exact (h N A ha).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cmp 2))

#print axioms comparable
#print axioms branches_iff_roth
end Albert142
