import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1

/-! A reverse implication between the two open Erdős 142 comparison statements.
The shift iteration and its bound below are Pixelstorm44's translation argument
as formalized in maz777's parent reduction, PR 41871. -/

namespace Erdos142Comparison

open Erdos142 Real Filter Finset
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1 (free_of_noAP)
open OMA.R_Erdos142_erdos_142_variants_lower_R2 (card_le_maxCard)

private theorem iterateCover {N : ℕ} (hN : 2 ≤ N)
    {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) (m : ℕ) :
    ∃ U ⊆ Finset.Icc 1 N, ∃ s t : ℕ → ℕ,
      (U.card : ℝ) ≤ N * exp (-((A.card : ℝ)/(2*N)) * m) ∧
      ∀ x ∈ Finset.Icc 1 N, x ∉ U → ∃ i < m, ∃ y ∈ A, x+s i = y+t i := by
  let p : ℝ := (A.card : ℝ)/(2*N)
  change ∃ U ⊆ Finset.Icc 1 N, ∃ s t : ℕ → ℕ, (U.card : ℝ) ≤ N * exp (-p * m) ∧ _
  induction m with
  | zero =>
    refine ⟨_, Finset.Subset.rfl, fun _ => 0, fun _ => 0, ?_, ?_⟩
    · simp [Nat.card_Icc]
    · intro x hx hn
      exact (hn hx).elim
  | succ m ih =>
    obtain ⟨U, hU, s, t, hcount, hcovered⟩ := ih
    obtain ⟨u, v, V, hVU, hV, hnew⟩ := popularShift N hN A U hA hU
    refine ⟨V, hVU.trans hU, Function.update s m u, Function.update t m v, ?_, ?_⟩
    · calc
        (V.card : ℝ) ≤ (1-p) * U.card := hV
        _ ≤ exp (-p) * U.card := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith [Real.add_one_le_exp (-p)]
        _ ≤ exp (-p) * (N * exp (-p * m)) :=
          mul_le_mul_of_nonneg_left hcount (exp_pos _).le
        _ = N * exp (-p * (m+1 : ℕ)) := by
          rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, exp_add]
          ring
    · intro x hx hxV
      by_cases hxU : x ∈ U
      · obtain ⟨y, hy, hxy⟩ := hnew x hxU hxV
        exact ⟨m, by omega, y, hy, by simpa using hxy⟩
      · obtain ⟨i, hi, y, hy, hxy⟩ := hcovered x hx hxU
        exact ⟨i, by omega, y, hy, by simpa [Function.update_of_ne (Nat.ne_of_lt hi)] using hxy⟩

/-- An extremal set supplies a cover of cost at most 3N(1+log N)/|A|. -/
private theorem cover {N : ℕ} (hN : 2 ≤ N) {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (ha : 0 < A.card) :
    ∃ q : ℕ, ∃ s t : ℕ → ℕ,
      (q : ℝ)*A.card ≤ 3*N*(1+log N) ∧
      ∀ x ∈ Finset.Icc 1 N, ∃ i < q, ∃ y ∈ A, x+s i = y+t i := by
  have hNr : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hAr : (0:ℝ) < A.card := by exact_mod_cast ha
  have hAN : (A.card : ℝ) ≤ N := by exact_mod_cast (Finset.card_mono hA).trans_eq (Nat.card_Icc 1 N)
  have hlog : 0 ≤ log (N:ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  let p : ℝ := A.card/(2*(N:ℝ))
  have hp : 0 < p := by dsimp [p]; positivity
  let z : ℝ := (1+log N)/p
  let q := ⌈z⌉₊
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hlo : 1+log N ≤ (q:ℝ)*p := (div_le_iff₀ hp).mp (Nat.le_ceil z)
  have hhi : (q:ℝ) < z+1 := Nat.ceil_lt_add_one hz
  obtain ⟨U, _, s, t, hcnt, hc⟩ := iterateCover hN hA q
  have hlt : (U.card : ℝ) < 1 := by
    calc
      (U.card : ℝ) ≤ N * exp (-p*q) := hcnt
      _ < N * exp (-log N) := by
        apply mul_lt_mul_of_pos_left _ hNr
        apply exp_lt_exp.mpr
        linarith [mul_comm (q:ℝ) p]
      _ = 1 := by rw [exp_neg, exp_log hNr]; exact mul_inv_cancel₀ hNr.ne'
  have hzero : U.card = 0 := by
    have : U.card < 1 := by exact_mod_cast hlt
    omega
  refine ⟨q, s, t, ?_, fun x hx => hc x hx (by simp [Finset.card_eq_zero.mp hzero])⟩
  have heq : z*(A.card:ℝ) = (1+log N)*(2*N) := by dsimp [z,p]; field_simp
  have h := mul_le_mul_of_nonneg_right hhi.le hAr.le
  rw [add_mul, heq, one_mul] at h
  nlinarith [mul_nonneg hNr.le hlog]
private theorem colored_extremizer {N : ℕ} (hN : 2 ≤ N) {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hfree : (A : Set ℕ).IsAPOfLengthFree 4) (hpos : 0 < A.card) :
    ∃ (q : ℕ) (f : ℕ → ℕ), (q : ℝ)*A.card ≤ 3*N*(1+log N) ∧
      (∀ x ∈ Finset.Icc 1 N, f x < q) ∧
      ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a+i*d ∈ Finset.Icc 1 N ∧ f (a+i*d) = f a := by
  classical
  obtain ⟨q,s,t,hcost,hcover⟩ := cover hN hA hpos
  let f (x : ℕ) := if hx : x ∈ Finset.Icc 1 N then (hcover x hx).choose else 0
  have hcol x (hx : x ∈ Finset.Icc 1 N) :
      f x < q ∧ ∃ y ∈ A, x+s (f x) = y+t (f x) := by
    simpa only [f, dif_pos hx] using (hcover x hx).choose_spec
  have hproper : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4,
      a+i*d ∈ Finset.Icc 1 N ∧ f (a+i*d) = f a := by
    rintro ⟨a,d,hd,hm⟩
    have haI : a ∈ Finset.Icc 1 N := by simpa using (hm 0 (by omega)).1
    obtain ⟨b,_,hb⟩ := (hcol a haI).2
    apply no_positive_step (by omega : 1 < 4) hfree
    refine ⟨b,d,hd,?_⟩
    intro i hi
    obtain ⟨y,hy,hyEq⟩ := (hcol _ (hm i hi).1).2
    rw [(hm i hi).2] at hyEq
    have : b+i*d = y := by omega
    simpa [this] using hy

  exact ⟨q,f,hcost,fun x hx => (hcol x hx).1,hproper⟩

private theorem extrema_bounds {k n : ℕ} (hk : 1<k) (hn : 2≤n) : 0<r k n ∧ r k n≤n := by
  obtain ⟨A,hA,_,hcard⟩ := extremizer hk n
  have h1 : ({1}:Finset ℕ) ⊆ Icc 1 n := by simpa using (show 1≤n by omega)
  have hf : (({1}:Finset ℕ):Set ℕ).IsAPOfLengthFree k := by
    apply free_of_noAP hk
    rintro ⟨a,d,hd,hh⟩
    have ha := hh 0 (by omega)
    have hb := hh 1 hk
    simp at ha hb
    omega
  have hpos := card_le_maxCard h1 hf
  have one : 1≤r k n := by simpa [Erdos142.r] using hpos
  exact ⟨by omega,hcard ▸ (Finset.card_mono hA).trans_eq (Nat.card_Icc 1 n)⟩

private theorem extremal_cover {n : ℕ} (hn : 2≤n) :
    ∃ (t : ℕ) (B : Fin t → Finset ℕ), Icc 1 n ⊆ univ.biUnion B ∧
      (∀ i, B i ⊆ Icc 1 n ∧ (B i : Set ℕ).IsAPOfLengthFree 3) ∧
      (t : ℝ)*r 3 n ≤ 3*n*(1+log n) := by
  classical
  obtain ⟨A,hA,hfree,size⟩ := extremizer (by decide : 1<3) n
  have hp : 0<A.card := size.trans_gt (extrema_bounds (by decide) hn).1
  obtain ⟨t,u,v,cost,cv⟩ := cover hn hA hp
  let B := fun i : Fin t => (Icc 1 n).filter (fun x => ∃ y∈A,x+u i=y+v i)
  refine ⟨t,B,?_,?_,by simpa [size] using cost⟩
  · intro x hx
    obtain ⟨i,hi,y,hy,hs⟩ := cv x hx
    exact mem_biUnion.mpr ⟨⟨i,hi⟩,mem_univ _,mem_filter.mpr ⟨hx,y,hy,hs⟩⟩
  · intro i
    refine ⟨filter_subset _ _,free_of_noAP (by decide) ?_⟩
    rintro ⟨a,d,hd,h⟩
    have h0 := (mem_filter.mp (h 0 (by decide))).2
    obtain ⟨b,hb,eq⟩ := h0
    simp at eq
    apply no_positive_step (by decide : 1<3) hfree
    refine ⟨b,d,hd,?_⟩
    intro j hj
    obtain ⟨y,hy,ey⟩ := (mem_filter.mp (h j hj)).2
    have : b+j*d=y := by omega
    simpa [this] using hy

private theorem color_lower {n q : ℕ} {f : ℕ→ℕ} (hf : ∀x∈Icc 1 n,f x<q)
    (hn4 : ¬∃ a d : ℕ, 0<d ∧ ∀i<4,a+i*d ∈ Icc 1 n ∧ f (a+i*d)=f a) :
    n ≤ q*r 4 n := by
  classical
  let C (i : Fin q) := (Icc 1 n).filter (fun x => f x=i)
  have free (i : Fin q) : (C i : Set ℕ).IsAPOfLengthFree 4 := by
    apply free_of_noAP (by decide)
    rintro ⟨a,d,hd,h⟩
    have ha := (mem_filter.mp (h 0 (by decide))).2
    simp at ha
    apply hn4
    exact ⟨a,d,hd,fun j hj => ⟨(mem_filter.mp (h j hj)).1,((mem_filter.mp (h j hj)).2).trans ha.symm⟩⟩
  have inc : Icc 1 n ⊆ univ.biUnion C := fun x hx => mem_biUnion.mpr
    ⟨⟨f x,hf x hx⟩,mem_univ _,mem_filter.mpr ⟨hx,rfl⟩⟩
  calc
    n = (Icc 1 n).card := (Nat.card_Icc 1 n).symm
    _ ≤ (univ.biUnion C).card := card_mono inc
    _ ≤ ∑i,(C i).card := card_biUnion_le
    _ ≤ ∑_i : Fin q,r 4 n := sum_le_sum (fun i _ => card_le_maxCard (filter_subset _ _) (free i))
    _ = _ := by simp

/-- With the logarithmic Roth bound, a relative extremal-density exponent
strictly above one half supplies an interval cover with exponent above one half. -/
theorem ramsey_of_relative_density (roth : H1)
    (density : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2.H1) : H2 := by
  classical
  obtain ⟨θ,C,hθ,hC,event⟩ := density
  obtain ⟨N,hN⟩ := eventually_atTop.1 event
  let σ := (θ+1/2)/2
  have hs : 1/2<σ := by dsimp [σ]; linarith
  have hs0 : 0<σ := by linarith
  have hθs : σ<θ := by dsimp [σ]; linarith
  let η := θ/σ-1
  have he : 0<η := by dsimp [η]; have := (lt_div_iff₀ hs0).mpr (show 1*σ<θ by linarith); linarith
  have hexp : (1+η)*σ=θ := by dsimp [η]; field_simp; ring
  obtain ⟨K,hK,hlog⟩ := roth η he
  let D := (3*K)^σ * (C+(N:ℝ)^θ)
  refine ⟨σ,D,hs,by dsimp [D]; positivity,?_⟩
  intro n q hn f hf hn4
  obtain ⟨t,B,cov,free,cost⟩ := extremal_cover hn
  refine ⟨t,B,cov,free,?_⟩
  let x := (n : ℝ)/r 3 n
  have hp : (0:ℝ)<r 3 n := by exact_mod_cast (extrema_bounds (by decide) hn).1
  have hp4 : (0:ℝ)<r 4 n := by exact_mod_cast (extrema_bounds (by decide) hn).1
  have hnR : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hx : 0<x := div_pos hnR hp
  have inv : (r 3 n : ℝ)/n = x⁻¹ := by simp [x]
  have hl := hlog n hn
  rw [inv, Real.inv_rpow hx.le, ← div_eq_mul_inv] at hl
  have hlog' := (div_le_iff₀ (Real.rpow_pos_of_pos hx η)).mp hl
  have hT : (t:ℝ) ≤ (3*K)*x^(1+η) := by
    calc
      (t:ℝ) ≤ 3*x*(1+log n) := by
        calc
          _ ≤ (3*n*(1+log n))/(r 3 n : ℝ) := (le_div_iff₀ hp).mpr cost
          _ = _ := by dsimp [x]; ring
      _ ≤ 3*x*(K*x^η) := mul_le_mul_of_nonneg_left hlog' (by positivity)
      _ = _ := by rw [Real.rpow_add hx,Real.rpow_one]; ring
  have hQ := color_lower hf hn4
  have hQr : (n:ℝ) ≤ q*(r 4 n : ℝ) := by exact_mod_cast hQ
  have hq1 : 1≤q := by have hh := hf 1 (mem_Icc.mpr ⟨le_rfl,by omega⟩); omega
  have hqR : (1:ℝ)≤q := by exact_mod_cast hq1
  have relative : x^θ ≤ (C+(N:ℝ)^θ)*q := by
    by_cases large : N≤n
    · have hD := hN n large
      rw [inv,Real.inv_rpow hx.le,←div_eq_mul_inv] at hD
      have hr := (le_div_iff₀ (Real.rpow_pos_of_pos hx θ)).mp hD
      have hX : x^θ ≤ C*q := by
        apply le_of_mul_le_mul_right (a:=(r 4 n:ℝ)) _ hp4
        calc
          _ = (r 4 n : ℝ)*x^θ := mul_comm _ _
          _ ≤ C*n := hr
          _ ≤ C*(q*(r 4 n:ℝ)) := mul_le_mul_of_nonneg_left hQr hC.le
          _ = _ := by ring
      exact hX.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.rpow_nonneg (by positivity) _)) (by positivity))
    · have hpr : 1≤r 3 n := (extrema_bounds (by decide) hn).1
      have hpr' : (1:ℝ)≤r 3 n := by exact_mod_cast hpr
      have hxN : x≤N := (div_le_self hnR.le hpr').trans (by exact_mod_cast (show n≤N by omega))
      calc
        x^θ ≤ (N:ℝ)^θ := Real.rpow_le_rpow hx.le hxN (by linarith)
        _ ≤ C+(N:ℝ)^θ := le_add_of_nonneg_left hC.le
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hqR
  calc
    (t:ℝ)^σ ≤ ((3*K)*x^(1+η))^σ := Real.rpow_le_rpow (by positivity) hT hs0.le
    _ = (3*K)^σ * x^θ := by rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hx.le _),←Real.rpow_mul hx.le,hexp]
    _ ≤ (3*K)^σ * ((C+(N:ℝ)^θ)*q) := mul_le_mul_of_nonneg_left relative (by positivity)
    _ = D*q := by dsimp [D]; ring

private theorem cover_lower {n t : ℕ} {B : Fin t → Finset ℕ} (cov : Icc 1 n ⊆ univ.biUnion B)
    (free : ∀i, B i ⊆ Icc 1 n ∧ (B i : Set ℕ).IsAPOfLengthFree 3) :
    n ≤ t*r 3 n := calc
  n = (Icc 1 n).card := (Nat.card_Icc 1 n).symm
  _ ≤ (univ.biUnion B).card := card_mono cov
  _ ≤ ∑i,(B i).card := card_biUnion_le
  _ ≤ ∑_i : Fin t,r 3 n := sum_le_sum (fun i _ => card_le_maxCard (free i).1 (free i).2)
  _ = _ := by simp

/-- The converse holds at every interval length at least two, before passing to
eventual bounds. Unlike the first-crossing argument, it needs no subdivision. -/
theorem relative_density_of_ramsey (roth : H1) (ramsey : H2) :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2.H1 := by
  classical
  obtain ⟨σ,D,hσ,hD,conv⟩ := ramsey
  let η := (σ-1/2)/2
  have hη : 0<η := by dsimp [η]; linarith
  have hgap : 1/2<σ-η := by dsimp [η]; linarith
  obtain ⟨K,hK,hlog⟩ := roth η hη
  refine ⟨σ-η,3*D*K,hgap,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  obtain ⟨A,hA,hfree,size⟩ := extremizer (by decide : 1<4) n
  have hpos : 0<A.card := size.trans_gt (extrema_bounds (by decide) hn).1
  obtain ⟨q,f,cost,hf,hn4⟩ := colored_extremizer hn hA hfree hpos
  obtain ⟨t,B,cover,free,hcmp⟩ := conv n q hn f hf hn4
  have hcnt := cover_lower cover free
  let x := (n:ℝ)/r 3 n
  have hp : (0:ℝ)<r 3 n := by exact_mod_cast (extrema_bounds (by decide) hn).1
  have hnR : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hx : 0<x := div_pos hnR hp
  have inv : (r 3 n:ℝ)/n = x⁻¹ := by simp [x]
  have hxt : x≤t := (div_le_iff₀ hp).mpr (by exact_mod_cast hcnt)
  have hl := hlog n hn
  rw [inv,Real.inv_rpow hx.le,←div_eq_mul_inv] at hl
  have hl' := (div_le_iff₀ (Real.rpow_pos_of_pos hx η)).mp hl
  have r4n : (0:ℝ)≤r 4 n := by positivity
  have hh : x^σ*(r 4 n : ℝ) ≤ 3*D*K*n*x^η := calc
    _ ≤ (D*q)*(r 4 n:ℝ) := mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow hx.le hxt (by linarith : 0≤σ)).trans hcmp) r4n
    _ = D*((q:ℝ)*A.card) := by rw [size]; ring
    _ ≤ D*(3*n*(1+log n)) := mul_le_mul_of_nonneg_left cost hD.le
    _ ≤ D*(3*n*(K*x^η)) := by gcongr
    _ = _ := by ring
  rw [inv,Real.inv_rpow hx.le,Real.rpow_sub hx,inv_div,
    ←mul_div_assoc,le_div_iff₀ (Real.rpow_pos_of_pos hx σ),mul_comm (r 4 n : ℝ)]
  exact hh

theorem ramsey_iff_relative_density (roth : H1) :
    H2 ↔ OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2.H1 :=
  ⟨relative_density_of_ramsey roth,ramsey_of_relative_density roth⟩

end Erdos142Comparison


#print axioms Erdos142Comparison.ramsey_of_relative_density
#print axioms Erdos142Comparison.ramsey_iff_relative_density


