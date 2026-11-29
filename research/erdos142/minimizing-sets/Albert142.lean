import Branches
import CoreBound
import DigitSampler

/-! A finite formalization of Albert (@archodev)'s argument from PR 51046.
The cardinality of the minimizing core remains the common open estimate. -/

namespace Albert142
open AlbertBranches142
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1

/-- Every nonempty minimizing core has at most 21218 positive-difference
three-term progressions per element, regardless of the ambient density. -/
theorem linear {N : ℕ} {A S : Finset ℕ} (sub : S ⊆ A) (ne : S.Nonempty)
    (opt : minimizing N A S) : (triples N S).card ≤ 21218*S.card := by
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (max N (4*6561)+1)
  let : Fact p.Prime := ⟨hprime⟩
  obtain ⟨F,hd,hg⟩ := AlbertMask.exists_mask (p:=p) (by omega)
  exact AlbertCore.triples_le_of_mask (N:=N) (by omega : N<p) F hd hg sub ne opt

/-- A constant fraction of the core can be kept without any nonconstant
three-term progression. -/
theorem free_fraction {N : ℕ} {A S : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N)
    (sub : S ⊆ A) (ne : S.Nonempty) (opt : minimizing N A S) :
    ∃ U ⊆ S, ThreeAPFree (U : Set ℕ) ∧ S.card ≤ 1166*U.card := by
  obtain ⟨U,hU,hcard,hfree⟩ := addRothNumber_spec S
  refine ⟨U,hU,hfree,?_⟩
  have ht := linear sub ne opt
  have halt := local_alteration (sub.trans hA)
  rw [←hcard] at halt
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  apply Nat.le_of_mul_le_mul_right (c:=S.card) _ (Finset.card_pos.mpr ne)
  calc S.card^2*S.card = S.card^3 := by ring
       _ ≤ 64*U.card^2*(S.card+(triples N S).card) := halt
       _ ≤ 64*U.card^2*(21219*S.card) := Nat.mul_le_mul_left _ (by omega)
       _ ≤ (1166*U.card)^2*S.card := by nlinarith only [Nat.zero_le (U.card^2*S.card)]

/-- Under the ambient hypotheses in PR 51046 the common bound is both
necessary and sufficient for the conjunction of its two proposed branches. -/
theorem branches_iff_size : (H1 ∧ H2) ↔ ∃ D : ℕ, ∀ N A, ambient N A →
    ∀ S ⊆ A, S.Nonempty → minimizing N A S → A.card^3 ≤ D*N*S.card^2 :=
  leaves_iff_size (C:=21218) (fun _ _ _ _ sub ne opt => linear sub ne opt)

#print axioms linear
#print axioms free_fraction
#print axioms branches_iff_size
end Albert142
