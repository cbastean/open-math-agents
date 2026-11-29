import Reduction

/-!
# Consequences of Albert's minimizing-core estimate for PR 51046

The probabilistic estimate proposed in @archodev's comment 7248489475 is a
hypothesis here. The inequality for independent subsets uses the project’s
merged triple-alteration argument (Cross142.triple_alteration).
-/

namespace AlbertBranches142
open Finset
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1

def triples (N : ℕ) (S : Finset ℕ) :=
  (S ×ˢ Icc 1 N).filter (fun p => p.1+p.2∈S ∧ p.1+2*p.2∈S)

def minimizing (N : ℕ) (A S : Finset ℕ) : Prop :=
  ∀ T ⊆ A, T.Nonempty → (S.card+(triples N S).card)*T.card^3 ≤
    (T.card+(triples N T).card)*S.card^3

def ambient (N : ℕ) (A : Finset ℕ) : Prop :=
  0 < N ∧ A ⊆ Icc 1 N ∧ (A : Set ℕ).IsAPOfLengthFree 4 ∧
  (∀ t M : ℕ, 0 < M → M < N → N*(A ∩ Icc (t+1) (t+M)).card^3 < M*A.card^3) ∧
  N < A.card^3 ∧ 4*N < (triples N A).card ∧
  N*A.card < ((A ×ˢ A).image (fun p => p.1+p.2)).card^2 ∧ N^2 ≤ 4*A.card^3 ∧
  (rothNumberNat N)^2 < A.card*N ∧ (N : ℝ)*Real.exp (-8*Real.sqrt (Real.log N)) < A.card

/-- The global independent number in the merged alteration argument is replaced
by the independent number inside S. -/
theorem local_alteration {N : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 N) :
    S.card^3 ≤ 64 * (addRothNumber S)^2 * (S.card+(triples N S).card) := by
  classical
  let edge (e : ℕ × ℕ) : Finset ℕ := {e.1, e.1+e.2, e.1+2*e.2}
  apply Cross142.triple_alteration S (triples N S) edge
  · intro e he
    have h := mem_filter.mp he
    simpa only [edge, insert_subset_iff, singleton_subset_iff] using
      And.intro (mem_product.mp h.1).1 h.2
  · intro e he
    have hd := (mem_Icc.mp (mem_product.mp (mem_filter.mp he).1).2).1
    have h1 : e.1 ≠ e.1+e.2 := by omega
    have h2 : e.1 ≠ e.1+2*e.2 := by omega
    have h3 : e.1+e.2 ≠ e.1+2*e.2 := by omega
    dsimp [edge]
    rw [card_insert_of_notMem (by simpa only [mem_insert, mem_singleton] using not_or_intro h1 h2),
      card_insert_of_notMem (by simpa only [mem_singleton] using h3)]
    simp
  · intro V hV
    let bad := (triples N S).filter (fun e => edge e ⊆ V)
    let T := V \ bad.image Prod.fst
    have hTV : T ⊆ V := sdiff_subset
    have hTS := hTV.trans hV
    have kill {a d : ℕ} (hd : 0<d) (ha : a∈T) (hb : a+d∈T) (hc : a+2*d∈T) : False := by
      have hm := (mem_Icc.mp (hS (hTS hc))).2
      have hG : (a,d)∈triples N S := mem_filter.mpr
        ⟨mem_product.mpr ⟨hTS ha,mem_Icc.mpr ⟨hd, by omega⟩⟩,hTS hb,hTS hc⟩
      have he : edge (a,d) ⊆ V := by
        simpa only [edge, insert_subset_iff, singleton_subset_iff] using
          And.intro (hTV ha) (And.intro (hTV hb) (hTV hc))
      exact (mem_sdiff.mp ha).2 (mem_image.mpr ⟨(a,d), mem_filter.mpr ⟨hG,he⟩,rfl⟩)
    have free : ThreeAPFree (T : Set ℕ) := by
      intro x hx y hy z hz heq
      change x+z=y+y at heq
      by_contra hne
      have hxy : x ≠ y := by omega
      rcases lt_or_gt_of_ne hxy with h | h
      · exact kill (a:=x) (d:=y-x) (by omega) hx (by rwa [show x+(y-x)=y by omega])
          (by rwa [show x+2*(y-x)=z by omega])
      · exact kill (a:=z) (d:=y-z) (by omega) hz (by rwa [show z+(y-z)=y by omega])
          (by rwa [show z+2*(y-z)=x by omega])
    exact (card_le_card_sdiff_add_card (s:=V) (t:=bad.image Prod.fst)).trans
      (Nat.add_le_add (free.le_addRothNumber hTS) card_image_le)

theorem cost_gives_independent {N K : ℕ} {A S : Finset ℕ} (hS : S ⊆ Icc 1 N)
    (hne : S.Nonempty) (hcost : A.card^3*(S.card+(triples N S).card) ≤ K*N*S.card^3) :
    ∃ U ⊆ S, U.Nonempty ∧ ThreeAPFree (U:Set ℕ) ∧ A.card^3 ≤ (64*K)*N*U.card^2 := by
  obtain ⟨U,hU,hcard,hfree⟩ := addRothNumber_spec S
  have halt := local_alteration hS
  rw [←hcard] at halt
  have hs := card_pos.mpr hne
  have hd : 0 < S.card+(triples N S).card := by omega
  have hUpos : 0<U.card := by
    by_contra! h
    have h0 : U.card=0 := by omega
    have hz : S.card ^ 3 ≤ 0 := by simpa only [h0, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul] using halt
    exact (Nat.not_lt_of_ge hz) (pow_pos hs 3)
  refine ⟨U,hU,card_pos.mp hUpos,hfree,?_⟩
  apply Nat.le_of_mul_le_mul_right (c:=S.card+(triples N S).card) _ hd
  exact hcost.trans ((Nat.mul_le_mul_left (K*N) halt).trans_eq (by ring))

theorem independent_gives_cost {N K : ℕ} {A S U : Finset ℕ}
    (hSA : S⊆A) (opt : minimizing N A S) (hUS : U⊆S) (hne : U.Nonempty)
    (hf : ThreeAPFree (U:Set ℕ)) (hsize : A.card^3 ≤ K*N*U.card^2) :
    A.card^3*(S.card+(triples N S).card) ≤ K*N*S.card^3 := by
  have ht : triples N U = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨⟨ha,hd⟩,hb,hc⟩ := (show e.1∈U ∧ e.2∈Icc 1 N from mem_product.mp (mem_filter.mp he).1)
      |> fun h => And.intro h (mem_filter.mp he).2
    have hx := hf ha hb hc (by omega)
    have := (mem_Icc.mp hd).1
    omega
  have hh := opt U (hUS.trans hSA) hne
  rw [ht, card_empty, add_zero] at hh
  have hpow : (S.card+(triples N S).card)*U.card^2 ≤ S.card^3 := by
    apply Nat.le_of_mul_le_mul_right (c:=U.card) _ (card_pos.mpr hne)
    calc _ = (S.card+(triples N S).card)*U.card^3 := by ring
         _ ≤ _ := hh
         _ = _ := by ring
  exact (Nat.mul_le_mul_right _ hsize).trans ((by
    rw [show K*N*U.card^2*(S.card+(triples N S).card) =
      K*N*((S.card+(triples N S).card)*U.card^2) by ring]
    exact Nat.mul_le_mul_left _ hpow) : _ ≤ _)

theorem cost_of_size {a s t N D C : ℕ} (mass : a^3 ≤ D*N*s^2) (lin : t≤C*s) :
    a^3*(s+t) ≤ (D*(C+1))*N*s^3 := by
  calc _ ≤ (D*N*s^2)*(s+C*s) := Nat.mul_le_mul mass (Nat.add_le_add_left lin s)
       _ = _ := by ring

/-- It suffices to exhibit one competitor of the required size and low triple count.
Every minimizer then has the requisite size, with an explicit constant loss. -/
theorem size_from_competitor {N D C : ℕ} {A S V : Finset ℕ}
    (hne : S.Nonempty) (opt : minimizing N A S) (hV : V⊆A) (hv : V.Nonempty)
    (mass : A.card^3 ≤ D*N*V.card^2) (linV : (triples N V).card ≤ C*V.card) :
    A.card^3 ≤ (D*(C+1))*N*S.card^2 := by
  have h := opt V hV hv
  have hx : S.card*V.card^3 ≤ ((C+1)*V.card)*S.card^3 := by
    calc _ ≤ (S.card+(triples N S).card)*V.card^3 := Nat.mul_le_mul_right _ (by omega)
         _ ≤ _ := h
         _ ≤ _ := Nat.mul_le_mul_right _ (by nlinarith only [linV])
  have hr : V.card^2 ≤ (C+1)*S.card^2 := by
    apply Nat.le_of_mul_le_mul_right (c:=S.card*V.card) _ (Nat.mul_pos (card_pos.mpr hne) (card_pos.mpr hv))
    calc _ = S.card*V.card^3 := by ring
         _ ≤ _ := hx
         _ = _ := by ring
  exact mass.trans ((Nat.mul_le_mul_left (D*N) hr).trans_eq (by ring))

/-- The two public propositions use universal quantifiers over minimizing S.
The constants D,C below are independent of A,N,S. -/
theorem both_leaves {D C : ℕ}
    (size : ∀ N A, ambient N A → ∀ S ⊆ A, S.Nonempty → minimizing N A S →
      A.card^3 ≤ D*N*S.card^2)
    (linear : ∀ N A, ambient N A → ∀ S ⊆ A, S.Nonempty → minimizing N A S →
      (triples N S).card ≤ C*S.card) : H1 ∧ H2 := by
  constructor
  · refine ⟨64*(D*(C+1)), ?_⟩
    intro N A hn hA hf hflat h3 ht hsum h2 hr hden _P S hS hne opt _ _
    have ham : ambient N A := ⟨hn,hA,hf,hflat,h3,ht,hsum,h2,hr,hden⟩
    exact cost_gives_independent (hS.trans hA) hne (cost_of_size
      (size N A ham S hS hne opt) (linear N A ham S hS hne opt))
  · refine ⟨D*(C+1), ?_⟩
    intro N A hn hA hf hflat h3 ht hsum h2 hr hden _P S hS hne opt _ _
    have ham : ambient N A := ⟨hn,hA,hf,hflat,h3,ht,hsum,h2,hr,hden⟩
    exact cost_of_size (size N A ham S hS hne opt) (linear N A ham S hS hne opt)

/-- A single large low-triple competitor already gives the weighted conclusion for every
minimizer, without a linear bound on that minimizer. -/
theorem cost_from_competitor {N D C : ℕ} {A S V : Finset ℕ}
    (opt : minimizing N A S) (hV : V⊆A) (hv : V.Nonempty)
    (mass : A.card^3 ≤ D*N*V.card^2) (linV : (triples N V).card ≤ C*V.card) :
    A.card^3*(S.card+(triples N S).card) ≤ (D*(C+1))*N*S.card^3 := by
  have hh := opt V hV hv
  have hcost := cost_of_size mass linV
  apply Nat.le_of_mul_le_mul_right (c:=V.card^3) _ (pow_pos (card_pos.mpr hv) 3)
  calc _ = A.card^3 * ((S.card+(triples N S).card)*V.card^3) := by ring
       _ ≤ A.card^3 *((V.card+(triples N V).card)*S.card^3) := Nat.mul_le_mul_left _ hh
       _ = (A.card^3*(V.card+(triples N V).card))*S.card^3 := by ring
       _ ≤ ((D*(C+1))*N*V.card^3)*S.card^3 := Nat.mul_le_mul_right _ hcost
       _ = _ := by ring

/-- The uniform size bound is necessary for the two published leaves even before
assuming the triple estimate. The degree condition follows from minimality, as in the PR. -/
theorem size_necessary (h₁ : H1) (h₂ : H2) :
    ∃ D : ℕ, ∀ N A, ambient N A → ∀ S ⊆ A, S.Nonempty → minimizing N A S →
        A.card^3 ≤ D*N*S.card^2 := by
  obtain ⟨K₁,h₁⟩ := h₁
  obtain ⟨K₂,h₂⟩ := h₂
  refine ⟨max K₁ K₂, ?_⟩
  rintro N A ⟨hn,hA,hf,hflat,h3,ht,hsum,h2,hr,hden⟩ S hS hne opt
  have reg (x : ℕ) (hx : x∈S) :
      S.card*((triples N S).filter (fun w => x=w.1 ∨ x=w.1+w.2 ∨ x=w.1+2*w.2)).card
        ≤ 3*(triples N S).card + 2*S.card := by
    by_cases two : 2≤S.card
    · apply degree_of_min (triples N) hS two opt hx
      ext w
      simp only [triples, mem_filter, mem_product, mem_erase]
      grind
    · have hh := card_le_card (filter_subset
        (fun w : ℕ × ℕ => x=w.1 ∨ x=w.1+w.2 ∨ x=w.1+2*w.2) (triples N S))
      have hs : S.card=1 := by have := card_pos.mpr hne; omega
      rw [hs, one_mul]
      omega
  by_cases dbl : ((S ×ˢ S).image (fun w => w.1+w.2)).card^2 ≤ N*S.card
  · obtain ⟨U,hUS,_,_,small⟩ := h₁ N A hn hA hf hflat h3 ht hsum h2 hr hden S hS hne opt reg dbl
    exact small.trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (le_max_left ..))
      (Nat.pow_le_pow_left (card_le_card hUS) _))
  · have large := h₂ N A hn hA hf hflat h3 ht hsum h2 hr hden S hS hne opt reg (lt_of_not_ge dbl)
    apply Nat.le_of_mul_le_mul_right (c:=S.card) _ (card_pos.mpr hne)
    calc _ ≤ A.card^3*(S.card+(triples N S).card) := Nat.mul_le_mul_left _ (by omega)
         _ ≤ K₂*N*S.card^3 := large
         _ ≤ (max K₁ K₂)*N*S.card^3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right ..))
         _ = _ := by ring

theorem leaves_iff_size {C : ℕ}
    (linear : ∀ N A, ambient N A → ∀ S ⊆ A, S.Nonempty → minimizing N A S →
      (triples N S).card ≤ C*S.card) :
    (H1 ∧ H2) ↔ ∃ D : ℕ, ∀ N A, ambient N A → ∀ S ⊆ A, S.Nonempty → minimizing N A S →
      A.card^3 ≤ D*N*S.card^2 :=
  ⟨fun h => size_necessary h.1 h.2, fun ⟨_, h⟩ => both_leaves h linear⟩

#print axioms leaves_iff_size
#print axioms cost_from_competitor
#print axioms both_leaves
#print axioms independent_gives_cost
#print axioms size_from_competitor
end AlbertBranches142
