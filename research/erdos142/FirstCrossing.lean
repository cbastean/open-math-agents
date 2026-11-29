import ShortShifts

/-! A six-displacement version of the shift conclusion in PR #43300 already
implies a strict exponent improvement at every first crossing. The interval
cover uses the registered subadditivity of the extremal numbers. -/

namespace Erdos142ShortShifts
open Finset Erdos142

def triplesAt (A : Finset ℕ) (s : ℕ) :=
  A.filter fun x => x+s ∈ A ∧ x+2*s ∈ A

def tripleMass (A : Finset ℕ) : ℕ := ∑ s ∈ Icc 1 4, (triplesAt A s).card^2

/-- Restrict the successful displacement in the triggered estimate to the first six. -/
def SixShiftsAt (n : ℕ) (ρ δ D : ℝ) : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 n → (A : Set ℕ).IsAPOfLengthFree 4 →
    (max 1 (n/1000000) : ℕ) * ((n:ℝ)*ρ^(1+δ)) <
      ((max 1 (n/1000000) + tripleMass A : ℕ) : ℝ) →
    ∃ d : ℕ, 0<d ∧ d≤6 ∧ ∀ s : ℕ, 0<s → s≤4 →
      1 + ((starts A d s).card:ℝ) ≤ D*n*ρ^(1+δ)

private theorem size_le (k n : ℕ) : r k n ≤ n := by
  apply csSup_le'
  rintro _ ⟨A,hA,_,rfl⟩
  simpa using card_le_card hA

private theorem interval_cover (L b : ℕ) : r 4 (b*L) ≤ b*r 4 L := by
  induction b with
  | zero => simpa using size_le 4 0
  | succ b ih =>
    rw [Nat.succ_mul,Nat.succ_mul]
    exact (OMA.R_Erdos142_erdos_142_variants_lower_R2.maxCard_add_le 4 (b*L) L).trans
      (Nat.add_le_add_right ih _)

private theorem mass_lower {A : Finset ℕ} {L : ℕ}
    (hw : ∀ d : ℕ, 0<d → d≤6 → ∃ s : ℕ, 0<s ∧ s≤4 ∧ r 4 L ≤ (starts A d s).card) :
    (r 4 L)^2 ≤ tripleMass A := by
  obtain ⟨s,hs,h4,hc⟩ := hw 1 (by decide) (by decide)
  have hsub : starts A 1 s ⊆ triplesAt A s := by
    intro x hx
    obtain ⟨h₀,h₁,h₂,_⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨h₀,h₁,h₂⟩
  exact (Nat.pow_le_pow_left (hc.trans (card_le_card hsub)) 2).trans
    (single_le_sum (f:=fun i => (triplesAt A i).card^2) (fun _ _ => Nat.zero_le _) (mem_Icc.mpr ⟨hs,h4⟩))

/-- The two cases of the trigger bound the model extremizer. This proof also
applies away from first crossings and requires no lower bound on the trigger mass. -/
theorem six_shift_implication {n : ℕ} {ρ δ D : ℝ} (hn : 41666 ≤ n)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hδ : 0 < δ) (hD : 1 ≤ D) (menu : SixShiftsAt n ρ δ D) :
    (r 4 n:ℝ) ≤ 168 * D * n * ρ^((1+δ)/2) := by
  let L := (n-83)/167
  have hL : 167*L+83 ≤ n := by dsimp [L]; omega
  have hlen : n ≤ 168*L := by dsimp [L]; omega
  have hc : r 4 n ≤ 168 * r 4 L :=
    (OMA.R_Erdos142_erdos_142_variants_lower_R2.maxCard_monotone 4 hlen).trans (interval_cover L 168)
  obtain ⟨A,hA,hfree,hw⟩ := six_shift_lower L
  have hA' := hA.trans (Icc_subset_Icc_right hL)
  let q := max 1 (n/1000000)
  let u := ρ^((1+δ)/2)
  have hu : 0 < u := Real.rpow_pos_of_pos hρ _
  have hu1 : u ≤ 1 := Real.rpow_le_one hρ.le hρ1 (by linarith)
  have hpow : ρ^(1+δ) = u^2 := by
    dsimp [u]
    rw [←Real.rpow_natCast _ 2, ←Real.rpow_mul hρ.le]
    congr 1
    push_cast
    ring
  have hbound : (r 4 L : ℝ) ≤ D*n*u := by
    by_cases htr : (q:ℝ)*((n:ℝ)*ρ^(1+δ)) < ((q+tripleMass A : ℕ):ℝ)
    · obtain ⟨d,hd,h6,hgood⟩ := menu A hA' hfree htr
      obtain ⟨s,hs,h4,hwit⟩ := hw d hd h6
      have hh := hgood s hs h4
      have hcast : (r 4 L:ℝ) ≤ (starts A d s).card := by exact_mod_cast hwit
      rw [hpow] at hh
      have hcomp : D*n*u^2 ≤ D*n*u := by
        exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hu.le (sub_nonneg.mpr hu1)]) (by positivity)
      linarith
    · have hm : ((r 4 L:ℝ))^2 ≤ tripleMass A := by exact_mod_cast mass_lower hw
      have hlo := le_of_not_gt htr
      rw [Nat.cast_add,hpow] at hlo
      have hqn : q ≤ n := by dsimp [q]; omega
      have hq : (q:ℝ) ≤ n := by exact_mod_cast hqn
      have hn' : (0:ℝ) ≤ n := by positivity
      have hqmul := mul_le_mul_of_nonneg_right hq (mul_nonneg hn' (sq_nonneg u))
      have hsmall : (r 4 L:ℝ) ≤ n*u := by
        apply (pow_le_pow_iff_left₀ (by positivity) (mul_nonneg hn' hu.le) (by decide : 2≠0)).mp
        nlinarith only [hm,hlo,hqmul,Nat.cast_nonneg (α:=ℝ) q]
      calc (r 4 L:ℝ) ≤ n*u := hsmall
           _ ≤ D*n*u := by simpa only [one_mul,mul_assoc] using mul_le_mul_of_nonneg_right hD (mul_nonneg hn' hu.le)
  have hc' : (r 4 n:ℝ) ≤ 168 * (r 4 L:ℝ) := by exact_mod_cast hc
  calc (r 4 n:ℝ) ≤ 168*(r 4 L:ℝ) := hc'
       _ ≤ 168*(D*n*u) := by linarith
       _ = _ := by ring

/-- A uniform constant for all first crossings, including the finite initial range. -/
theorem first_crossing_implication {δ D : ℝ} (hδ : 0 < δ) (hD : 1 ≤ D)
    (menus : ∀ m n : ℕ, 0<n → 2^m*r 3 n=n → (∀ j, 0<j → j<n → j<2^m*r 3 j) →
      SixShiftsAt n (1/2^m) δ D) :
    ∀ m n : ℕ, 0<n → 2^m*r 3 n=n → (∀ j, 0<j → j<n → j<2^m*r 3 j) →
      (r 4 n:ℝ) ≤ max (168*D) ((41666:ℝ)^((1+δ)/2)) * n * ((1:ℝ)/2^m)^((1+δ)/2) := by
  intro m n hn he hf
  let θ := (1+δ)/2
  let ρ := (1:ℝ)/2^m
  have hr : 0<ρ := by dsimp [ρ]; positivity
  have hθ : 0≤θ := by dsimp [θ]; linarith
  by_cases hsize : 41666≤n
  · have hr1 : ρ ≤ 1 := by
      dsimp [ρ]
      exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
    have bound := six_shift_implication hsize hr hr1 hδ hD (menus m n hn he hf)
    exact bound.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)) (Real.rpow_nonneg hr.le _))
  · have hr3 : 0 < r 3 n := by
      by_contra! h
      have hz : r 3 n=0 := by omega
      rw [hz,mul_zero] at he
      omega
    have hpn : 2^m ≤ n := by simpa [he] using Nat.mul_le_mul_left (2^m) hr3
    have hden : (2:ℝ)^m ≤ 41666 := by exact_mod_cast (hpn.trans (by omega : n≤41666))
    have hbase : 1 ≤ (41666:ℝ)*ρ := by
      dsimp [ρ]
      rw [mul_one_div]
      exact (one_le_div (by positivity)).mpr hden
    have hfactor : 1 ≤ (41666:ℝ)^θ*ρ^θ := by
      rw [←Real.mul_rpow (by norm_num) hr.le]
      exact Real.one_le_rpow hbase hθ
    have hs : (r 4 n:ℝ) ≤ n := by exact_mod_cast size_le 4 n
    calc (r 4 n:ℝ) ≤ n := hs
         _ ≤ ((41666:ℝ)^θ*ρ^θ)*n := le_mul_of_one_le_left (by positivity) hfactor
         _ = (41666:ℝ)^θ*n*ρ^θ := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right
           (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)) (Real.rpow_nonneg hr.le _)

/-- The dyadic crossing selection of @Mapika (PR #37548) and @midnitefox
(PR #43156), specialized to length four. -/
private theorem transfer_scale {N : ℕ} (hN : 0<N) :
    ∃ m n : ℕ, 0<n ∧ 2^m*r 3 n=n ∧ (∀ j, 0<j → j<n → j<2^m*r 3 j) ∧
      N<2^(m+1)*r 3 N ∧ n*r 4 N≤2*N*r 4 n := by
  classical
  have pos {j : ℕ} (hj : 0<j) : 0 < r 3 j := by
    have hs : ({1} : Finset ℕ) ⊆ Icc 1 j := by grind
    have hf := OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP
      (V := {1}) (by decide : 1<3) (by
        rintro ⟨a,d,hd,h⟩
        have := h 0 (by omega)
        have := h 1 (by omega)
        simp_all)
    have hp : 1 ≤ r 3 j := by
      simpa using OMA.R_Erdos142_erdos_142_variants_lower_R2.card_le_maxCard hs hf
    omega
  let m := Nat.log 2 (N/r 3 N)
  have hm : 2^m*r 3 N ≤ N := Nat.mul_le_of_le_div _ _ _
    (Nat.pow_log_le_self 2 (Nat.div_pos (size_le 3 N) (pos hN)).ne')
  have hex : ∃ j, 0<j ∧ 2^m*r 3 j ≤ j := ⟨N,hN,hm⟩
  let n := Nat.find hex
  obtain ⟨hn,he⟩ := Nat.find_spec hex
  have hnN : n≤N := Nat.find_min' hex ⟨hN,hm⟩
  have hfirst j (hj : 0<j) (hlt : j<n) : j<2^m*r 3 j :=
    lt_of_not_ge fun h => Nat.find_min hex hlt ⟨hj,h⟩
  refine ⟨m,n,hn,le_antisymm he ?_,hfirst,
    Nat.lt_mul_of_div_lt (Nat.lt_pow_succ_log_self (by omega) _) (pos hN),?_⟩
  · by_cases h : 1<n
    · have prev : n-1 < 2^m*r 3 n := (hfirst (n-1) (by omega) (by omega)).trans_le
        (Nat.mul_le_mul_left _ (OMA.R_Erdos142_erdos_142_variants_lower_R2.maxCard_monotone 3 (Nat.sub_le n 1)))
      omega
    · exact (show n≤1 by omega).trans (mul_pos (Nat.pow_pos (by omega)) (pos hn))
  · let b := N/n+1
    have hr : r 4 N ≤ b*r 4 n := (OMA.R_Erdos142_erdos_142_variants_lower_R2.maxCard_monotone 4
      (Nat.lt_mul_of_div_lt (Nat.lt_succ_self (N/n)) hn).le).trans (interval_cover n b)
    have hb : n*b ≤ 2*N := by
      dsimp [b]
      rw [Nat.mul_succ]
      have := Nat.mul_div_le N n
      omega
    nlinarith only [Nat.mul_le_mul_left n hr,Nat.mul_le_mul_right (r 4 n) hb]

/-- The finite displacement restriction alone would settle the global
relative extremal-number comparison with exponent strictly above one half. -/
theorem global_comparison {δ D : ℝ} (hδ : 0 < δ) (hD : 1 ≤ D)
    (menus : ∀ m n : ℕ, 0<n → 2^m*r 3 n=n → (∀ j, 0<j → j<n → j<2^m*r 3 j) →
      SixShiftsAt n (1/2^m) δ D) :
    ∃ θ C : ℝ, 1/2 < θ ∧ 0<C ∧ ∀ N : ℕ, 0<N →
      (r 4 N:ℝ) ≤ C * N * ((r 3 N:ℝ)/N)^θ := by
  let θ := (1+δ)/2
  let K := max (168*D) ((41666:ℝ)^θ)
  have ht : 1/2<θ := by dsimp [θ]; linarith
  have ht0 : 0≤θ := by linarith
  have hK : 0<K := lt_of_lt_of_le (by positivity : 0<168*D) (le_max_left _ _)
  refine ⟨θ,2*K*2^θ,ht,by positivity,?_⟩
  intro N hN
  obtain ⟨m,n,hn,he,hfirst,hround,hblock⟩ := transfer_scale hN
  have hden := first_crossing_implication hδ hD menus m n hn he hfirst
  change (r 4 n:ℝ) ≤ K*n*((1:ℝ)/2^m)^θ at hden
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hnN : (0:ℝ)<N := by exact_mod_cast hN
  have hround' : (N:ℝ) ≤ 2^(m+1)*(r 3 N:ℝ) := by exact_mod_cast hround.le
  have hunit : (1:ℝ)/2^m ≤ 2*((r 3 N:ℝ)/N) := by
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) hnN,pow_succ] at *
    linarith only [hround']
  have hp := Real.rpow_le_rpow (by positivity : (0:ℝ)≤1/2^m) hunit ht0
  rw [Real.mul_rpow (by norm_num) (by positivity)] at hp
  have hb : (n:ℝ)*(r 4 N:ℝ) ≤ 2*N*(r 4 n:ℝ) := by exact_mod_cast hblock
  apply le_of_mul_le_mul_left (a:=(n:ℝ)) _ hn'
  calc (n:ℝ)*(r 4 N:ℝ) ≤ 2*N*(r 4 n:ℝ) := hb
       _ ≤ 2*N*(K*n*((1:ℝ)/2^m)^θ) := by gcongr
       _ ≤ 2*N*(K*n*((2:ℝ)^θ*((r 3 N:ℝ)/N)^θ)) := by gcongr
       _ = _ := by ring

end Erdos142ShortShifts
