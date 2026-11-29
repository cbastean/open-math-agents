import LinearShifts
import FirstCrossing

/-! Consequences of suppressing parallel triples with a restricted range of shifts.
This extends the six-shift implication to a range that can grow as the crossing
density decreases. The trigger and the four permitted spacings come from PR #43300. -/

namespace Erdos142GrowingMenus
open Finset Erdos142 Erdos142ShortShifts

/-- The variable u is the square root of the normalized threshold in the shift estimate. -/
def MenuAt (Q n : ℕ) (u D : ℝ) : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 n → (A : Set ℕ).IsAPOfLengthFree 4 →
    (max 1 (n/1000000) : ℕ) * ((n:ℝ)*u^2) < ((max 1 (n/1000000)+tripleMass A : ℕ):ℝ) →
    ∃ d : ℕ, 0<d ∧ d ≤ Q ∧ ∀ s : ℕ, 0<s → s ≤ 4 → 1+((starts A d s).card:ℝ) ≤ D*n*u^2

private theorem size_bound (k n : ℕ) : r k n ≤ n := by
  apply csSup_le'
  rintro _ ⟨A,hA,_,rfl⟩
  simpa using card_le_card hA

private theorem interval_cover (L k : ℕ) : r 4 (k*L) ≤ k*r 4 L := by
  induction k with
  | zero => simpa using size_bound 4 0
  | succ k ih =>
    rw [Nat.succ_mul,Nat.succ_mul]
    exact (OMA.R_Erdos142_erdos_142_variants_lower_R2.maxCard_add_le 4 (k*L) L).trans
      (Nat.add_le_add_right ih _)

private theorem fit_scale {n G : ℕ} (hG : 0<G) (hlarge : 2*G ≤ n) :
    ∃ L, G*(L+1) ≤ n ∧ r 4 n ≤ (3*G)*r 4 L := by
  let L := n/G-1
  have h2 : 2 ≤ n/G := (Nat.le_div_iff_mul_le hG).mpr hlarge
  have hid : L+1=n/G := by dsimp [L]; omega
  have hfit : G*(L+1) ≤ n := by rw [hid,Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  have hup : n<(n/G+1)*G := Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hG
  have hmul := Nat.mul_le_mul_right G (show n/G+1 ≤ 3*L by dsimp [L]; omega)
  have hlen : n ≤ (3*G)*L := by nlinarith only [hup,hmul]
  exact ⟨L,hfit,(OMA.R_Erdos142_erdos_142_variants_lower_R2.maxCard_monotone 4 hlen).trans
    (interval_cover L _)⟩

/-- At the input length itself the loss is at most linear in the maximum
displacement. @pmcao independently proved a fixed-cutoff obstruction
with a cutoff-dependent constant in project note #250013. -/
theorem at_length (n Q : ℕ) (hlarge : 2*(4644*Q+218655) ≤ n) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 n ∧ (A : Set ℕ).IsAPOfLengthFree 4 ∧
      ∀ d : ℕ, 0<d → d ≤ Q → ∃ s : ℕ, 0<s ∧ s ≤ 4 ∧
        r 4 n ≤ (13932*Q+655965)*(starts A d s).card := by
  obtain ⟨L,hfit,hsize⟩ := fit_scale (by omega) hlarge
  obtain ⟨A,hA,hf,hw⟩ := Erdos142LinearShifts.linear_shift_lower Q L
  refine ⟨A,hA.trans (Icc_subset_Icc_right hfit),hf,?_⟩
  intro d h₀ h₁
  obtain ⟨s,hs,hs',ht⟩ := hw d h₀ h₁
  refine ⟨s,hs,hs',?_⟩
  rw [show 13932*Q+655965=3*(4644*Q+218655) by omega]
  exact hsize.trans (Nat.mul_le_mul_left _ ht)

private theorem witness_bound {n Q L : ℕ} {u D : ℝ} (hn : 0<n) (hQ : 0<Q)
    (hu : 0<u) (hu1 : u ≤ 1) (hD : 1 ≤ D) (menu : MenuAt Q n u D)
    {A : Finset ℕ} (hA : A ⊆ Icc 1 n) (hf : (A : Set ℕ).IsAPOfLengthFree 4)
    (hw : ∀ d : ℕ, 0<d → d ≤ Q → ∃ s : ℕ, 0<s ∧ s ≤ 4 ∧ r 4 L ≤ (starts A d s).card) :
    (r 4 L : ℝ) ≤ D*n*u := by
  let q := max 1 (n/1000000)
  by_cases trigger : (q:ℝ)*((n:ℝ)*u^2) < ((q+tripleMass A : ℕ):ℝ)
  · obtain ⟨d,hd,hsmall,hgood⟩ := menu A hA hf trigger
    obtain ⟨s,hs,hs',hwit⟩ := hw d hd hsmall
    have hg := hgood s hs hs'
    have he : (r 4 L:ℝ) ≤ (starts A d s).card := by exact_mod_cast hwit
    have hu' : u^2 ≤ u := by nlinarith [mul_nonneg hu.le (sub_nonneg.mpr hu1)]
    have := mul_le_mul_of_nonneg_left hu' (show 0 ≤ D*n by positivity)
    linarith
  · obtain ⟨s,hs,hs',hwit⟩ := hw 1 (by decide) hQ
    have hsub : starts A 1 s ⊆ triplesAt A s := by
      intro x hx
      obtain ⟨h₀,h₁,h₂,_⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨h₀,h₁,h₂⟩
    have lower : (r 4 L)^2 ≤ tripleMass A :=
      (Nat.pow_le_pow_left (hwit.trans (card_le_card hsub)) 2).trans
        (single_le_sum (f:=fun i => (triplesAt A i).card^2) (fun _ _ => Nat.zero_le _)
          (mem_Icc.mpr ⟨hs,hs'⟩))
    have upper := le_of_not_gt trigger
    rw [Nat.cast_add] at upper
    have small : q ≤ n := by dsimp [q]; omega
    have hqn : (q:ℝ) ≤ n := by exact_mod_cast small
    have hl : (r 4 L:ℝ)^2 ≤ tripleMass A := by exact_mod_cast lower
    have hcalc := mul_le_mul_of_nonneg_right hqn (show 0 ≤ (n:ℝ)*u^2 by positivity)
    have hr : (r 4 L:ℝ) ≤ n*u := by
      apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2≠0)).mp
      nlinarith only [hl,upper,hcalc,Nat.cast_nonneg (α:=ℝ) q]
    exact hr.trans (by simpa only [one_mul,mul_assoc] using
      mul_le_mul_of_nonneg_right hD (show 0 ≤ (n:ℝ)*u by positivity))

/-- Linear loss in the maximum tested shift, with no restriction on the shape
of the input. The hypothesis 1 ≤ n u covers the rounding loss at short scales. -/
theorem menu_loss {G Q n : ℕ} {u D : ℝ} (hG : 0<G) (hQ : 0<Q) (hn : 0<n)
    (hu : 0<u) (hu1 : u ≤ 1) (hnu : 1 ≤ n*u) (hD : 1 ≤ D) (menu : MenuAt Q n u D)
    (model : ∀ L : ℕ, ∃ A : Finset ℕ, A ⊆ Icc 1 (G*(L+1)) ∧
      (A : Set ℕ).IsAPOfLengthFree 4 ∧ ∀ d : ℕ, 0<d → d ≤ Q →
      ∃ s : ℕ, 0<s ∧ s ≤ 4 ∧ r 4 L ≤ (starts A d s).card) :
    (r 4 n:ℝ) ≤ 3*G*D*n*u := by
  have hDnu : 1 ≤ D*((n:ℝ)*u) :=
    one_le_mul_of_one_le_of_one_le hD hnu
  by_cases sml : n<2*G
  · have hz : r 4 n ≤ 3*G := (size_bound 4 n).trans (by omega)
    have hreal : (r 4 n:ℝ) ≤ 3*(G:ℝ) := by exact_mod_cast hz
    exact hreal.trans (by simpa only [←mul_assoc, mul_one] using
      mul_le_mul_of_nonneg_left hDnu (show 0 ≤ 3*(G:ℝ) by positivity))
  obtain ⟨L,hfit,hc⟩ := fit_scale hG (le_of_not_gt sml)
  obtain ⟨A,hA,hf,hw⟩ := model L
  have hrel := witness_bound hn hQ hu hu1 hD menu (hA.trans (Icc_subset_Icc_right hfit)) hf hw
  have hc' : (r 4 n:ℝ) ≤ (3*(G:ℝ))*(r 4 L:ℝ) := by exact_mod_cast hc
  have hc'' := mul_le_mul_of_nonneg_left hrel (show 0 ≤ 3*(G:ℝ) by positivity)
  exact hc'.trans (by simpa only [mul_assoc] using hc'')

/-- A menu of size O(ρ^(-η)) loses only η in the exponent. At a crossing
ρ=r₃(n)/n, the hypothesis 1≤nρ^θ holds whenever 0≤θ≤1 and n>0. Taking
θ=(1+δ)/2 leaves an exponent above one half as long as η<δ/2. -/
theorem growing_menu_comparison {n Q : ℕ} {ρ θ η B D : ℝ}
    (hn : 0<n) (hQ : 0<Q) (hρ : 0<ρ) (hρ1 : ρ ≤ 1) (hθ : 0 ≤ θ)
    (hnu : 1 ≤ n*ρ^θ) (hD : 1 ≤ D)
    (rangeBound : ((Q+1:ℕ):ℝ) ≤ B*ρ^(-η)) (menu : MenuAt Q n (ρ^θ) D) :
    (r 4 n:ℝ) ≤ 655965*D*B*n*ρ^(θ-η) := by
  let G := 4644*Q+218655
  have hmain := menu_loss (G:=G) (by dsimp [G]; omega) hQ hn (Real.rpow_pos_of_pos hρ _)
    (Real.rpow_le_one hρ.le hρ1 hθ) hnu hD menu (Erdos142LinearShifts.linear_shift_lower Q)
  have hint : G ≤ 218655*(Q+1) := by dsimp [G]; omega
  have hreal : (G:ℝ) ≤ 218655*((Q+1:ℕ):ℝ) := by exact_mod_cast hint
  have hg := hreal.trans (mul_le_mul_of_nonneg_left rangeBound (by norm_num))
  calc (r 4 n:ℝ) ≤ 3*G*D*n*ρ^θ := hmain
       _ = G*(3*D*n*ρ^θ) := by ring
       _ ≤ (218655*(B*ρ^(-η)))*(3*D*n*ρ^θ) :=
         mul_le_mul_of_nonneg_right hg (by positivity)
       _ = _ := by rw [show θ-η = -η+θ by ring, Real.rpow_add hρ]; ring

/-- Allowing up to Bρ^(-δ/4) shifts still forces an extremal comparison with
exponent 1/2+δ/4. The condition nρ≥1 holds at each positive dyadic crossing. -/
theorem quarter_saving {n Q : ℕ} {ρ δ B D : ℝ}
    (hn : 0<n) (hQ : 0<Q) (hρ : 0<ρ) (hρ1 : ρ ≤ 1) (hδ : 0<δ) (hδ1 : δ ≤ 1)
    (hnρ : 1 ≤ n*ρ) (hD : 1 ≤ D)
    (rangeBound : ((Q+1:ℕ):ℝ) ≤ B*ρ^(-(δ/4)))
    (menu : MenuAt Q n (ρ^((1+δ)/2)) D) :
    (r 4 n:ℝ) ≤ 655965*D*B*n*ρ^(1/2+δ/4) := by
  have hle : ρ ≤ ρ^((1+δ)/2) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (show (1+δ)/2 ≤ 1 by linarith)
  have hunit := hnρ.trans (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg n))
  have h := growing_menu_comparison hn hQ hρ hρ1 (by linarith : 0 ≤ (1+δ)/2)
    hunit hD rangeBound menu
  rwa [show (1+δ)/2-δ/4=1/2+δ/4 by ring] at h

end Erdos142GrowingMenus
