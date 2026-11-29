import Mathlib

/-! Finite affine sampling for Albert (@archodev)'s argument on Erdős #142,
PR 51046. The sampled sets and ordered positive-step triples are exactly the
ones counted in the two branches of that reduction. -/

namespace AlbertAffine
open Finset

abbrev line (p : ℕ) := ZMod p × ZMod p

def triples (N : ℕ) (S : Finset ℕ) :=
  (S ×ˢ Icc 1 N).filter (fun w => w.1+w.2 ∈ S ∧ w.1+2*w.2 ∈ S)

variable {p : ℕ} [Fact p.Prime]

def sample (F : Finset (ZMod p)) (S : Finset ℕ) (w : line p) :=
  S.filter fun x : ℕ => w.1*(x:ZMod p)+w.2 ∈ F

def good (F : Finset (ZMod p)) : Finset (line p) :=
  univ.filter fun z => z.1 ∈ F ∧ z.1+z.2 ∈ F ∧ z.1+2*z.2 ∈ F

private def coords (x d : ZMod p) (hd : d≠0) : line p ≃ line p where
  toFun w := (w.1*x+w.2,w.1*d)
  invFun z := (z.2/d,z.1-(z.2/d)*x)
  left_inv w := by ext <;> simp [hd]
  right_inv z := by ext <;> simp [hd]

private lemma double_count {α β : Type*} (A : Finset α) (B : Finset β)
    (R : α → β → Prop) [∀ a, DecidablePred (R a)] [∀ b, DecidablePred (fun a => R a b)] :
    ∑ a ∈ A, (B.filter (R a)).card = ∑ b ∈ B, (A.filter fun a => R a b).card := by
  classical
  simp_rw [card_filter]
  exact sum_comm

private lemma good_preimage (F : Finset (ZMod p)) (x d : ZMod p) (hd : d≠0) :
    (univ.filter fun w : line p => w.1*x+w.2 ∈ F ∧ w.1*(x+d)+w.2 ∈ F ∧
      w.1*(x+2*d)+w.2 ∈ F).card = (good F).card := by
  classical
  apply card_bij' (fun w _ => coords x d hd w) (fun z _ => (coords x d hd).symm z)
  · intro w hw
    obtain ⟨h₁,h₂,h₃⟩ := (mem_filter.mp hw).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,h₁,?_,?_⟩
    · convert h₂ using 1; dsimp [coords]; ring
    · convert h₃ using 1; dsimp [coords]; ring
  · intro z hz
    let w := (coords x d hd).symm z
    have e := (coords x d hd).apply_symm_apply z
    have ex : w.1*x+w.2 = z.1 := congrArg Prod.fst e
    have ed : w.1*d = z.2 := congrArg Prod.snd e
    obtain ⟨h₁,h₂,h₃⟩ := (mem_filter.mp hz).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,ex ▸ h₁,?_,?_⟩
    · change w.1*(x+d)+w.2 ∈ F
      rwa [show w.1*(x+d)+w.2=(w.1*x+w.2)+w.1*d by ring, ex, ed]
    · change w.1*(x+2*d)+w.2 ∈ F
      rwa [show w.1*(x+2*d)+w.2=(w.1*x+w.2)+2*(w.1*d) by ring, ex, ed]
  · intro w _; exact (coords x d hd).symm_apply_apply w
  · intro z _; exact (coords x d hd).apply_symm_apply z

private lemma single_preimage (F : Finset (ZMod p)) (x : ZMod p) :
    (univ.filter fun w : line p => w.1*x+w.2 ∈ F).card = F.card*p := by
  classical
  let e := coords x 1 (one_ne_zero : (1:ZMod p)≠0)
  have hh : (univ.filter fun w : line p => w.1*x+w.2 ∈ F).card =
      (F ×ˢ (univ : Finset (ZMod p))).card := by
    apply card_bij' (fun w _ => e w) (fun z _ => e.symm z)
    · intro w hw; exact mem_product.mpr ⟨(mem_filter.mp hw).2,mem_univ _⟩
    · intro z hz
      have he := congrArg Prod.fst (e.apply_symm_apply z)
      change (e.symm z).1*x+(e.symm z).2=z.1 at he
      exact mem_filter.mpr ⟨mem_univ _,he ▸ (mem_product.mp hz).1⟩
    · intro w _; exact e.symm_apply_apply w
    · intro z _; exact e.apply_symm_apply z
  simpa using hh

theorem vertex_total (F : Finset (ZMod p)) (S : Finset ℕ) :
    ∑ w : line p, (sample F S w).card = S.card*(F.card*p) := by
  unfold sample
  rw [double_count]
  simp [single_preimage]

theorem triple_total {N : ℕ} (hN : N<p) (F : Finset (ZMod p)) (S : Finset ℕ) :
    ∑ w : line p, (triples N (sample F S w)).card = (triples N S).card*(good F).card := by
  classical
  let R (w : line p) (z : ℕ × ℕ) : Prop := w.1*(z.1:ZMod p)+w.2 ∈ F ∧
    w.1*((z.1:ZMod p)+z.2)+w.2 ∈ F ∧ w.1*((z.1:ZMod p)+2*z.2)+w.2 ∈ F
  let : ∀ w, DecidablePred (R w) := fun _ => Classical.decPred _
  have eqF (w : line p) : triples N (sample F S w) = (triples N S).filter (R w) := by
    ext z
    simp [triples,sample,R,and_assoc,and_left_comm,and_comm]
  simp_rw [eqF]
  rw [double_count]
  calc ∑ z ∈ triples N S, (univ.filter fun w : line p => R w z).card =
        ∑ _z ∈ triples N S, (good F).card := by
          refine sum_congr rfl fun z hz => ?_
          have hd := mem_Icc.mp (mem_product.mp (mem_filter.mp hz).1).2
          have hn : (z.2:ZMod p) ≠ 0 := by
            intro h
            have hh := (ZMod.natCast_eq_zero_iff z.2 p).mp h
            have := Nat.le_of_dvd (by omega : 0<z.2) hh
            omega
          rw [← good_preimage F (z.1:ZMod p) (z.2:ZMod p) hn]
          congr 1
          ext w
          simp only [mem_filter,mem_univ,true_and,R]
       _ = _ := by simp

#print axioms vertex_total
#print axioms triple_total
end AlbertAffine
