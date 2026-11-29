import Albert142
import Mathlib.Combinatorics.Additive.Corner.Roth

/-! Boundary mass and the span of a minimizing core in PR 51046. -/
namespace Boundary142

open Finset AlbertBranches142

def flat (N : ℕ) (A : Finset ℕ) : Prop :=
  ∀ t M : ℕ, 0<M → M<N → N*(A∩Icc (t+1) (t+M)).card^3 < M*A.card^3

/-- Removing a boundary set of length L from a proper window must remove more
than one third of its proportional share of the population. -/
theorem lost_mass {N M a b : ℕ} (hb : b≤a) (hM : M≤N)
    (strict : N*b^3 < M*a^3) : (N-M)*a < 3*N*(a-b) := by
  have cut := Nat.sub_add_cancel hM
  have rem := Nat.sub_add_cancel hb
  have bound : (N-M)*a^3 < N*(a-b)*(a^2+a*b+b^2) := by
    zify [hM, hb] at *
    nlinarith only [strict]
  have cb : a^2+a*b+b^2 ≤ 3*a^2 := by
    nlinarith only [Nat.mul_le_mul_left a hb, Nat.pow_le_pow_left hb 2]
  have hp : (N-M)*a*a^2 < 3*N*(a-b)*a^2 := by
    calc _ = (N-M)*a^3 := by ring
         _ < _ := bound
         _ ≤ _ := (Nat.mul_le_mul_left (N*(a-b)) cb).trans_eq (by ring)
  exact Nat.lt_of_mul_lt_mul_right hp

theorem boundary_mass {N : ℕ} {A : Finset ℕ} (h : flat N A)
    {t M : ℕ} (hp : 0<M) (hm : M<N) :
    (N-M)*A.card < 3*N*(A\Icc (t+1) (t+M)).card := by
  have cut := lost_mass (card_le_card inter_subset_left) hm.le (h t M hp hm)
  have diff := card_sdiff_add_card_inter A (Icc (t+1) (t+M))
  have eq : A.card-(A∩Icc (t+1) (t+M)).card = (A\Icc (t+1) (t+M)).card := by omega
  simpa only [eq] using cut

theorem endpoints {N : ℕ} {A : Finset ℕ} (hN : 1<N) (hA : A⊆Icc 1 N)
    (h : flat N A) : 1∈A ∧ N∈A := by
  have force (t : ℕ) (hh : A ⊆ Icc (t+1) (t+(N-1))) : False := by
    have hf := h t (N-1) (by omega) (by omega)
    rw [inter_eq_left.mpr hh] at hf
    exact (Nat.not_lt_of_ge (Nat.mul_le_mul_right _ (by omega : N-1≤N))) hf
  constructor
  · by_contra absent
    apply force 1
    intro x hx
    have hb := mem_Icc.mp (hA hx)
    have hne : x≠1 := fun h => absent (h ▸ hx)
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · by_contra absent
    apply force 0
    intro x hx
    have hb := mem_Icc.mp (hA hx)
    have hne : x≠N := fun h => absent (h ▸ hx)
    exact mem_Icc.mpr ⟨by omega, by omega⟩

/-- Every missing vertex creates at least one new progression, since adding a
vertex with no new progressions strictly improves the minimizing ratio. -/
theorem extension {N : ℕ} {A S : Finset ℕ} (hS : S⊆A) (hs : S.Nonempty)
    (opt : minimizing N A S) {x : ℕ} (hx : x∈A) (hxs : x∉S) :
    ∃ w ∈ triples N (insert x S), w∉triples N S := by
  by_contra! miss
  have hle := card_le_card (show triples N (insert x S) ⊆ triples N S from fun e he => miss e he)
  have hm := opt (insert x S) (insert_subset hx hS) (insert_nonempty ..)
  rw [card_insert_of_notMem hxs] at hm
  have hs0 := card_pos.mpr hs
  have hh := hm.trans (Nat.mul_le_mul_right (S.card^3) (Nat.add_le_add_left hle _))
  nlinarith only [hh, Nat.zero_le (S.card^2*(triples N S).card),
    Nat.zero_le (S.card*(triples N S).card), Nat.zero_le (S.card^3), hs0,
    Nat.zero_le (triples N S).card, Nat.zero_le (S.card^2)]

/-- Every ambient point lies between the two extreme extrapolations of any
interval containing S. This statement itself does not require flatness. -/
theorem envelope {N b c : ℕ} {A S : Finset ℕ} (hS : S⊆A) (hs : S.Nonempty)
    (opt : minimizing N A S) (hbox : S⊆Icc b c) {x : ℕ} (hx : x∈A) :
    2*b ≤ x+c ∧ x+b ≤ 2*c := by
  have bc : b≤c := by obtain ⟨u,hu⟩ := hs; exact (mem_Icc.mp (hbox hu)).1.trans (mem_Icc.mp (hbox hu)).2
  by_cases hxs : x∈S
  · have := mem_Icc.mp (hbox hxs); constructor <;> omega
  obtain ⟨⟨a,d⟩, hin, hout⟩ := extension hS hs opt hx hxs
  simp only [triples, mem_filter, mem_product, mem_insert] at hin hout
  have hd := (mem_Icc.mp hin.1.2).1
  have endpoints (u : ℕ) (h : u∈S) := mem_Icc.mp (hbox h)
  rcases hin with ⟨⟨h0,hstep⟩,h1,h2⟩
  rcases h0 with e0|h0 <;> rcases h1 with e1|h1 <;> rcases h2 with e2|h2
  all_goals first | exact False.elim (hout ⟨⟨h0,hstep⟩,h1,h2⟩) |
    (try have := endpoints _ h0)
    (try have := endpoints _ h1)
    (try have := endpoints _ h2)
    constructor <;> omega

theorem minimizing_span {N : ℕ} {A S : Finset ℕ} (hN : 1<N) (hA : A⊆Icc 1 N)
    (hflat : flat N A) (hS : S⊆A) (hs : S.Nonempty) (opt : minimizing N A S) :
    N-1 ≤ 3*(S.max' hs-S.min' hs) := by
  have box : S ⊆ Icc (S.min' hs) (S.max' hs) := fun x hx => mem_Icc.mpr ⟨min'_le _ _ hx,le_max' _ _ hx⟩
  obtain ⟨h1,hend⟩ := endpoints hN hA hflat
  have hl := (envelope hS hs opt box h1).1
  have hr := (envelope hS hs opt box hend).2
  omega

/-- Flatness at these short lengths holds for every set of the given cardinality. -/
theorem automatic_window {N M t : ℕ} (A : Finset ℕ) (hM : 0<M)
    (small : N*M^2 < A.card^3) :
    N*(A∩Icc (t+1) (t+M)).card^3 < M*A.card^3 := by
  have hk : (A∩Icc (t+1) (t+M)).card ≤ M := by
    calc _ ≤ (Icc (t+1) (t+M)).card := card_le_card inter_subset_right
         _ = _ := by simp [Nat.card_Icc]
  calc _ ≤ N*M^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk 3)
       _ = M*(N*M^2) := by ring
       _ < _ := Nat.mul_lt_mul_of_pos_left small hM

/-- The cubic mass deficit from any interval bounds the cost of every minimizing core.
Here near-sharpness is the reverse of the flatness inequality up to D. -/
theorem sharp_window {N M t D C : ℕ} {A S : Finset ℕ} (opt : minimizing N A S)
    (ne : (A∩Icc (t+1) (t+M)).Nonempty)
    (mass : M*A.card^3 ≤ D*N*(A∩Icc (t+1) (t+M)).card^3)
    (sparse : (triples N (A∩Icc (t+1) (t+M))).card ≤ C*M) :
    A.card^3*(S.card+(triples N S).card) ≤ D*(C+1)*N*S.card^3 := by
  let V := A∩Icc (t+1) (t+M)
  have hv : V.Nonempty := ne
  have hm := opt V inter_subset_left hv
  have hcard : V.card ≤ M := by
    calc V.card ≤ (Icc (t+1) (t+M)).card := card_le_card inter_subset_right
         _ = _ := by simp [Nat.card_Icc]
  have hcost : A.card^3*(V.card+(triples N V).card) ≤ D*(C+1)*N*V.card^3 := by
    calc _ ≤ A.card^3*(M+C*M) := Nat.mul_le_mul_left _ (Nat.add_le_add hcard sparse)
         _ = (C+1)*(M*A.card^3) := by ring
         _ ≤ (C+1)*(D*N*V.card^3) := Nat.mul_le_mul_left _ mass
         _ = _ := by ring
  apply Nat.le_of_mul_le_mul_right (c:=V.card^3) _ (pow_pos (card_pos.mpr hv) 3)
  calc _ = A.card^3*((S.card+(triples N S).card)*V.card^3) := by ring
       _ ≤ A.card^3*((V.card+(triples N V).card)*S.card^3) := Nat.mul_le_mul_left _ hm
       _ = (A.card^3*(V.card+(triples N V).card))*S.card^3 := by ring
       _ ≤ (D*(C+1)*N*V.card^3)*S.card^3 := Nat.mul_le_mul_right _ hcost
       _ = _ := by ring

theorem full_interval_flat (N : ℕ) : flat N (Icc 1 N) := by
  intro t M hp hm
  apply automatic_window _ hp
  have hsq := Nat.pow_lt_pow_left hm (by decide : 2 ≠ 0)
  calc N*M^2 < N*N^2 := Nat.mul_lt_mul_of_pos_left hsq (by omega)
       _ = (Icc 1 N).card^3 := by simp [Nat.card_Icc]; ring

/-- Even exact cubic flatness permits arbitrarily small minimizing-core fractions
when the four-progression exclusion is removed. -/
theorem full_interval_small_core (D : ℕ) :
    ∀ᶠ N : ℕ in Filter.atTop, flat N (Icc 1 N) ∧
      ∀ S ⊆ Icc 1 N, S.Nonempty → minimizing N (Icc 1 N) S → (D+1)*S.card < N := by
  let eps : ℝ := 1/(2*1166*((D:ℝ)+1))
  have heps : 0<eps := by dsimp [eps]; positivity
  filter_upwards [rothNumberNat_isLittleO_id.bound heps, Filter.eventually_ge_atTop 1] with N hN hn
  refine ⟨full_interval_flat N, ?_⟩
  intro S hS hne opt
  obtain ⟨U,hU,hfree,hs⟩ := Albert142.free_fraction (N:=N) (A:=Icc 1 N) (Subset.rfl) hS hne opt
  have hUsub : U⊆Ico 1 (N+1) := by
    refine (hU.trans hS).trans ?_
    intro x hx; obtain ⟨h1,h2⟩ := mem_Icc.mp hx; exact mem_Ico.mpr ⟨h1,by omega⟩
  have hur := hfree.le_addRothNumber hUsub
  rw [addRothNumber_Ico] at hur
  simp only [Nat.add_sub_cancel] at hur
  have hrs : (S.card:ℝ) ≤ 1166*(rothNumberNat N:ℝ) := by
    exact_mod_cast hs.trans (Nat.mul_le_mul_left 1166 hur)
  simp only [Real.norm_natCast] at hN
  have hr : ((rothNumberNat N:ℝ) * (2*1166*((D:ℝ)+1))) ≤ N := by
    apply (le_div_iff₀ (by positivity : (0:ℝ)<2*1166*((D:ℝ)+1))).mp
    simpa [eps, div_eq_mul_inv, mul_comm] using hN
  have hnpos : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have hh := mul_le_mul_of_nonneg_left hrs (show 0≤(D:ℝ)+1 by positivity)
  exact_mod_cast (show ((D:ℝ)+1)*(S.card:ℝ) < N by nlinarith only [hh,hr,hnpos])

#print axioms full_interval_small_core
#print axioms sharp_window
#print axioms minimizing_span
end Boundary142
