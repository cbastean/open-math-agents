import SparseSubset

/-! Uniform one-colour charts below a fixed polynomial density.

The chart uses @scott-cmd11's criterion in PR #44391. Prior cyclic
translate-averaging arguments appear in @Rexarrior's PR #42668 and in
PRs #46526 and #48519. The accompanying module uses sum fibres in the naturals.
-/

namespace SparseRothChart
open Finset

theorem chart_mono {K L N : ℕ} {A : Finset ℕ} (hKL : K ≤ L) (h : Chart K N A) :
    Chart L N A := by
  obtain ⟨B,hBA,hB,q,c,E,hap,hs⟩ := h
  exact ⟨B,hBA,hB,q,c,E,hap,hs.trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hKL))⟩

theorem singleton_chart {K N : ℕ} {A : Finset ℕ} (ha : A.Nonempty)
    (hs : A.card^3 ≤ K*N) : Chart K N A := by
  obtain ⟨b,hb⟩ := ha
  refine ⟨{b},singleton_subset_iff.mpr hb,singleton_nonempty _,1,fun _ => 0,∅,?_,?_⟩
  · intro a t ht h0 h1
    have ha := mem_singleton.mp h0
    have hat := mem_singleton.mp h1
    omega
  · simpa using hs

/-- For any fixed exponent below one, this explicit cutoff places the entire
polynomial range under Mathlib's Behrend bound for the chart. -/
theorem polynomial_behrend {N : ℕ} {α : ℝ} (hN : 0 < N) (hα : α < 1)
    (hcut : Real.exp ((8/(1-α))^2) ≤ (N : ℝ)) :
    (N : ℝ)^α ≤ N * Real.exp (-8 * Real.sqrt (Real.log N)) := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hd := sub_pos.mpr hα
  have hlog := (Real.le_log_iff_exp_le hn).mpr hcut
  have hr := Real.sqrt_le_sqrt hlog
  rw [Real.sqrt_sq (by positivity)] at hr
  have hmul := (div_le_iff₀ hd).mp hr
  have hsqrt := Real.sq_sqrt (le_trans (sq_nonneg _) hlog)
  have hprod := mul_le_mul_of_nonneg_left hmul (Real.sqrt_nonneg (Real.log N))
  rw [Real.rpow_def_of_pos hn]
  calc Real.exp (Real.log N*α) ≤ Real.exp (Real.log N+(-8*Real.sqrt (Real.log N))) := by
         apply Real.exp_le_exp.mpr
         nlinarith [congrArg (fun u : ℝ => u*α) hsqrt]
       _ = _ := by rw [Real.exp_add, Real.exp_log hn]

/-- An all-interval uniform constant for every fixed real exponent below one. -/
theorem polynomial_chart {N : ℕ} {A : Finset ℕ} {α : ℝ} (hN : 0 < N)
    (hA : A ⊆ Icc 1 N) (ha : A.Nonempty) (hα : α < 1) (hs : (A.card : ℝ) ≤ (N : ℝ)^α) :
    Chart (max 4 (⌈Real.exp ((8/(1-α))^2)⌉₊ ^ 2)) N A := by
  by_cases hcut : Real.exp ((8/(1-α))^2) ≤ (N:ℝ)
  · exact chart_mono (le_max_left _ _) (behrend_chart hN hA ha
      (hs.trans (polynomial_behrend hN hα hcut)))
  · apply singleton_chart ha
    have hC : (N:ℝ) ≤ (⌈Real.exp ((8/(1-α))^2)⌉₊ : ℕ) :=
      (le_of_not_ge hcut).trans (Nat.le_ceil _)
    have hCN : N ≤ ⌈Real.exp ((8/(1-α))^2)⌉₊ := by exact_mod_cast hC
    have hcard : A.card ≤ N := by simpa [Nat.card_Icc] using card_le_card hA
    calc A.card^3 ≤ N^3 := Nat.pow_le_pow_left hcard _
         _ = N^2*N := by ring
         _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left hCN 2).trans (le_max_right _ _))

/-- Keep the multiplicative constant in the density estimate, so the cost
can be optimized over all interval lengths at once. -/
theorem coefficient_chart {C N : ℕ} {A : Finset ℕ} (hN : 0 < N)
    (hA : A ⊆ Icc 1 N) (ha : A.Nonempty)
    (hs : (A.card : ℝ) ≤ C*((N:ℝ)*Real.exp (-8*Real.sqrt (Real.log N)))) :
    Chart (4*C) N A := by
  let x := Real.sqrt (Real.log N)
  have hb : (N:ℝ)*Real.exp (-4*x) ≤ rothNumberNat N := Behrend.roth_lower_bound
  have hr : 0 < rothNumberNat N := by
    have t : (0:ℝ) < rothNumberNat N := lt_of_lt_of_le (by positivity) hb
    exact_mod_cast t
  have hexp : Real.exp (-8*x) = Real.exp (-4*x)^2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hcast : (A.card:ℝ)*N ≤ (C:ℝ)*(rothNumberNat N:ℝ)^2 := by
    calc (A.card:ℝ)*N ≤ ((C:ℝ)*((N:ℝ)*Real.exp (-8*x)))*N :=
           mul_le_mul_of_nonneg_right hs (by positivity)
         _ = (C:ℝ)*((N:ℝ)*Real.exp (-4*x))^2 := by rw [hexp]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb 2) (by positivity)
  have hsize : A.card*N ≤ C*(rothNumberNat N)^2 := by exact_mod_cast hcast
  obtain ⟨B,hBA,hB,hextract⟩ := extract hA
  have hBpos : 0 < B.card := by
    by_contra! h
    have hzero : B.card = 0 := by omega
    rw [hzero,mul_zero] at hextract
    exact (not_lt_of_ge hextract) (Nat.mul_pos (card_pos.mpr ha) hr)
  have hm : A.card * rothNumberNat N ≤ 2*N*B.card :=
    hextract.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have h3 : A.card^3 ≤ (4*C)*N*B.card^2 := by
    apply Nat.le_of_mul_le_mul_left _ hN
    calc N*A.card^3 = A.card^2*(A.card*N) := by ring
         _ ≤ A.card^2*(C*(rothNumberNat N)^2) := Nat.mul_le_mul_left _ hsize
         _ = C*(A.card*rothNumberNat N)^2 := by ring
         _ ≤ C*(2*N*B.card)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm 2)
         _ = _ := by ring
  refine ⟨B,hBA,card_pos.mp hBpos,1,fun _ => 0,∅,?_,?_⟩
  · intro a t ht h0 h1 h2 _ _
    have he := hB h0 h1 h2 (by omega)
    omega
  · simpa [pow_succ,Nat.mul_assoc] using Nat.mul_le_mul_right B.card h3

/-- Completing the square in `sqrt(log N)` gives a smaller all-length cost. -/
theorem polynomial_chart_uniform {N : ℕ} {A : Finset ℕ} {α : ℝ} (hN : 0 < N)
    (hA : A ⊆ Icc 1 N) (ha : A.Nonempty) (hα : α < 1) (hs : (A.card:ℝ) ≤ (N:ℝ)^α) :
    Chart (4 * ⌈Real.exp (16/(1-α))⌉₊) N A := by
  let x := Real.sqrt (Real.log N)
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hd := sub_pos.mpr hα
  have hx : x^2 = Real.log N := Real.sq_sqrt (Real.log_nonneg (by exact_mod_cast hN))
  have hquad : 0 ≤ ((1-α)*Real.log N-8*x + 16/(1-α))*(1-α) := by
    rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hd), ←hx]
    nlinarith [sq_nonneg ((1-α)*x - 4)]
  have hineq := (mul_nonneg_iff_of_pos_right hd).mp hquad
  apply coefficient_chart hN hA ha (hs.trans ?_)
  calc (N:ℝ)^α = Real.exp (Real.log N*α) := Real.rpow_def_of_pos hn _
       _ ≤ Real.exp (16/(1-α)+(Real.log N+(-8*x))) := Real.exp_le_exp.mpr (by linarith)
       _ = Real.exp (16/(1-α))*((N:ℝ)*Real.exp (-8*x)) := by
         rw [Real.exp_add, Real.exp_add (Real.log _) _, Real.exp_log hn]
       _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)

theorem cubic_chart_uniform {N : ℕ} {A : Finset ℕ} (hN : 0 < N) (hA : A ⊆ Icc 1 N)
    (ha : A.Nonempty) (hs : A.card^3 ≤ N^2) : Chart (4 * ⌈Real.exp 48⌉₊) N A := by
  have hpow : ((N:ℝ)^((2:ℝ)/3))^3 = (N:ℝ)^2 := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
    norm_num
  have hcast : (A.card : ℝ)^3 ≤ (N:ℝ)^2 := by exact_mod_cast hs
  rw [← hpow] at hcast
  have hsize := (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp hcast
  simpa [show 16/(1-(2:ℝ)/3)=48 by norm_num] using
    polynomial_chart_uniform hN hA ha (by norm_num) hsize

/-- Cubic estimates with an arbitrary coefficient. The cutoff parameter can be
chosen so that `D*(D-24) ≥ log C`. -/
theorem cubic_coefficient_chart {C N : ℕ} {D : ℝ} {A : Finset ℕ}
    (hN : 0 < N) (hA : A ⊆ Icc 1 N) (ha : A.Nonempty) (hs : A.card^3 ≤ C*N^2)
    (hD : 24 ≤ D) (hC : (C:ℝ) ≤ Real.exp (D*(D-24))) :
    Chart (max 4 (C * ⌈Real.exp (D^2)⌉₊)) N A := by
  by_cases hcut : Real.exp (D^2) ≤ (N:ℝ)
  · let x := Real.sqrt (Real.log N)
    have hn : (0:ℝ) < N := by exact_mod_cast hN
    have hlog := (Real.le_log_iff_exp_le hn).mpr hcut
    have hx : D ≤ x := by simpa [x,Real.sqrt_sq (show 0 ≤ D by linarith)] using Real.sqrt_le_sqrt hlog
    have hx2 : x^2 = Real.log N := Real.sq_sqrt ((sq_nonneg D).trans hlog)
    have hd := mul_le_mul hx (show D-24 ≤ x-24 by linarith) (by linarith : 0 ≤ D-24)
      (by linarith : 0 ≤ x)
    have he : (C:ℝ) ≤ (N:ℝ) * Real.exp (-8*x)^3 := by
      calc (C:ℝ) ≤ Real.exp (D*(D-24)) := hC
           _ ≤ Real.exp (Real.log N + 3*(-8*x)) := Real.exp_le_exp.mpr (by nlinarith)
           _ = _ := by rw [Real.exp_add, Real.exp_log hn, ← Real.exp_nat_mul]; norm_num
    have hcast : (A.card : ℝ)^3 ≤ (C:ℝ)*N^2 := by exact_mod_cast hs
    have hb : (A.card : ℝ)^3 ≤ ((N:ℝ)*Real.exp (-8*x))^3 := by
      calc (A.card:ℝ)^3 ≤ (C:ℝ)*N^2 := hcast
           _ ≤ ((N:ℝ)*Real.exp (-8*x)^3)*N^2 := mul_le_mul_of_nonneg_right he (by positivity)
           _ = _ := by ring
    apply chart_mono (le_max_left _ _) (behrend_chart hN hA ha ?_)
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp hb
  · apply singleton_chart ha
    have hceil : (N:ℝ) ≤ (⌈Real.exp (D^2)⌉₊ : ℕ) :=
      (le_of_not_ge hcut).trans (Nat.le_ceil _)
    have hCN : N ≤ ⌈Real.exp (D^2)⌉₊ := by exact_mod_cast hceil
    calc A.card^3 ≤ C*N^2 := hs
         _ = (C*N)*N := by ring
         _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left C hCN).trans (le_max_right _ _))

theorem cubic_chart {N : ℕ} {A : Finset ℕ} (hN : 0 < N) (hA : A ⊆ Icc 1 N)
    (ha : A.Nonempty) (hs : A.card^3 ≤ N^2) :
    Chart (max 4 ⌈Real.exp 576⌉₊) N A := by
  simpa [show (24:ℝ)^2=576 by norm_num] using
    cubic_coefficient_chart (D:=24) (C:=1) hN hA ha (by simpa) (by norm_num)
    (by norm_num)

/-- A corresponding all-interval chart when the sumset squared dominates
the cube of the cardinality. -/
theorem sumset_chart {N : ℕ} {A : Finset ℕ} (hN : 0 < N) (hA : A ⊆ Icc 1 N)
    (ha : A.Nonempty) (hs : A.card^3 ≤ ((A ×ˢ A).image (fun p => p.1+p.2)).card^2) :
    Chart (max 4 (4 * ⌈Real.exp 625⌉₊)) N A := by
  have hsum : ((A ×ˢ A).image (fun p => p.1+p.2)).card ≤ 2*N := by
    apply le_trans (card_le_card (t:=Icc 1 (2*N)) ?_)
    · simp
    · rintro z hz
      obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hz
      have ha' := mem_Icc.mp (hA (mem_product.mp hab).1)
      have hb' := mem_Icc.mp (hA (mem_product.mp hab).2)
      exact mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩
  have hc : A.card^3 ≤ 4*N^2 := by
    calc A.card^3 ≤ _ := hs.trans (Nat.pow_le_pow_left hsum 2)
         _ = _ := by ring
  have hcoef : (4:ℝ) ≤ Real.exp (25*(25-24)) := by
    have := Real.add_one_le_exp (25:ℝ)
    norm_num at *
    linarith
  simpa [show (25:ℝ)^2=625 by norm_num] using
    cubic_coefficient_chart (D:=25) hN hA ha hc (by norm_num) hcoef

end SparseRothChart
