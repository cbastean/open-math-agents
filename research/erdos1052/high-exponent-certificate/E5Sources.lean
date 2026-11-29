import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R3

/-! At every binary level at least 20, the exponent-five, single repeated
odd-prime case forces 11 and exactly one of 17 and 23. The two path-product
certificates establish the disjunction. The remaining 3-adic budget excludes
simultaneous divisibility. The proof that 13 divides the number comes from
@cbastean's ForcedThirteen.lean. The support certificate for the case
without 11 is from @ssupt's PR #47993, commit e11ec48cd4f1d3e74fe688bdedd980f13b1967eb.
Its generic bounds apply at every level considered here. -/


namespace H1Sources

def cost (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

def price (p : ℕ) : ℚ :=
  if p = 5 then (8233 / 6250 : ℚ) else
  if p = 7 then (4983 / 4000 : ℚ) else
  if p = 11 then (27957 / 25000 : ℚ) else
  if p = 13 then (109003 / 100000 : ℚ) else
  if p = 19 then (109773 / 100000 : ℚ) else
  if p = 37 then (26071 / 25000 : ℚ) else
  if p = 43 then (102509 / 100000 : ℚ) else
  if p = 53 then (51429 / 50000 : ℚ) else
  if p = 71 then (6383 / 6250 : ℚ) else
  if p = 73 then (101539 / 100000 : ℚ) else
  if p = 103 then (101217 / 100000 : ℚ) else
  if p = 127 then (25239 / 25000 : ℚ) else
  cost p

def beta (p : ℕ) : ℚ := price p / (101 / 100 : ℚ) ^ padicValNat 3 (p + 1)

def default (p : ℕ) : ℚ := cost p / (101 / 100 : ℚ) ^ padicValNat 3 (p + 1)

private def special : Finset ℕ := {5, 7, 11, 13, 19, 37, 43, 53, 71, 73, 103, 127}

private lemma ordinary {c : ℕ} (h : c ∉ special) : price c = cost c := by
  simp [special, not_or] at h
  simp [price, h]

theorem beta_bounds {p : ℕ} (hp : p.Prime) (_hp2 : p ≠ 2) :
    (1 + 1 / (p : ℚ)) / (101 / 100 : ℚ)^padicValNat 3 (p + 1) ≤ beta p ∧
      beta p ≤ (((p : ℚ) + 1) / ((p : ℚ) - 1)) / (101 / 100 : ℚ)^padicValNat 3 (p + 1) := by
  have H : 1 + 1/(p : ℚ) ≤ price p ∧ price p ≤ cost p := by
    by_cases h : p ∈ special
    · simp [special] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [price, cost]
    · rw [ordinary h]
      refine ⟨?_, le_rfl⟩
      have h0 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
      dsimp [cost]
      apply (le_div_iff₀ (by linarith : (0:ℚ) < p - 1)).2
      field_simp
      linarith
  exact ⟨div_le_div_of_nonneg_right H.1 (by positivity), div_le_div_of_nonneg_right H.2 (by positivity)⟩

private def units (x : ℕ) : ℕ :=
  if 27 ∣ x then 3 else if 9 ∣ x then 2 else if 3 ∣ x then 1 else 0

private lemma units_le (x : ℕ) (hx : 0 < x) : units x ≤ padicValNat 3 x := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  unfold units
  split_ifs with h27 h9 h3
  · exact (padicValNat_dvd_iff_le hx.ne').mp h27
  · exact (padicValNat_dvd_iff_le hx.ne').mp h9
  · exact (padicValNat_dvd_iff_le hx.ne').mp (show 3^1 ∣ x by simpa using h3)
  · exact Nat.zero_le _

private def finiteCheck (c p : ℕ) : Prop :=
  (c ∣ p+1 ∧ p ≠ 2 ∧ p ≠ 17 ∧ p ≠ 23 ∧ p ≠ 47 ∧ p ≠ 31 ∧ p ≠ 61 ∧ (¬7 ∣ p+1 ∨ p=13) ∧
    (¬5 ∣ p+1 ∨ p=19) ∧ p.Prime) →
    (1+1/(c:ℚ)) * (price p / (101/100:ℚ)^units (p+1)) ≤ price c

private instance (c p : ℕ) : Decidable (finiteCheck c p) := by
  unfold finiteCheck
  infer_instance

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_5 : ∀ i : Fin 5, finiteCheck 5 (5*i.val-1) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_7 : ∀ i : Fin 4, finiteCheck 7 (7*i.val-1) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_11 : ∀ i : Fin 8, finiteCheck 11 (11*i.val-1) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_13 : ∀ i : Fin 13, finiteCheck 13 (13*i.val-1) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_19 : ∀ i : Fin 3, finiteCheck 19 (19*i.val-1) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_37 : ∀ i : Fin 4, finiteCheck 37 (37*i.val-1) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_43 : ∀ i : Fin 26, finiteCheck 43 (43*i.val-1) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_53 : ∀ i : Fin 4, finiteCheck 53 (53*i.val-1) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_71 : ∀ i : Fin 4, finiteCheck 71 (71*i.val-1) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_73 : ∀ i : Fin 17, finiteCheck 73 (73*i.val-1) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_103 : ∀ i : Fin 8, finiteCheck 103 (103*i.val-1) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_127 : ∀ i : Fin 10, finiteCheck 127 (127*i.val-1) := by decide +kernel

theorem beta_step {p c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h17 : p ≠ 17) (h23 : p ≠ 23) (h47 : p ≠ 47) (h31 : p ≠ 31) (h61 : p ≠ 61) (h7 : 7 ∣ p + 1 → p=13)
    (h5 : 5 ∣ p + 1 → p = 19) (hd : c ∣ p + 1) (hn : beta c ≠ default c) :
    ((1+1/(c:ℚ))/(101/100:ℚ)^padicValNat 3 (c+1)) * beta p ≤ beta c := by
  have hs : c ∈ special := by
    by_contra hn'
    exact hn (by simp [beta, default, ordinary hn'])
  have local_bound (check : finiteCheck c p) : (1+1/(c:ℚ)) * beta p ≤ price c := by
    have hpre := check ⟨hd, hp2, h17, h23, h47, h31, h61, or_iff_not_imp_left.mpr (by simpa using h7), or_iff_not_imp_left.mpr (by simpa using h5), hp⟩
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hpre
    have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 101/100) (units_le (p+1) (by omega))
    have hprice : 0 ≤ price p := by
      by_cases h : p ∈ special
      · simp [special] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [price]
      · have hh : (1:ℚ) < p := by exact_mod_cast hp.one_lt
        rw [ordinary h]
        exact div_nonneg (by positivity) (by linarith)
    exact div_le_div_of_nonneg_left hprice (by positivity) hpow
  have tail_bound (N : ℕ) (hN : 1 < N) (hsmall : N ≤ p)
      (hcap : (1+1/(c:ℚ))*(((N:ℚ)+1)/(N-1)) ≤ price c) : (1+1/(c:ℚ)) * beta p ≤ price c := by
    have hNq : (1:ℚ) < N := by exact_mod_cast hN
    have hNp : (N:ℚ) ≤ p := by exact_mod_cast hsmall
    have hpos : 0 ≤ ((p:ℚ)+1)/((p:ℚ)-1) := div_nonneg (by positivity) (by linarith)
    refine (mul_le_mul_of_nonneg_left ((beta_bounds hp hp2).2.trans
      ((div_le_self hpos (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 101/100))).trans ?_)) (by positivity)).trans hcap
    apply (div_le_div_iff₀ (by linarith : (0:ℚ)<p-1) (by linarith : (0:ℚ)<N-1)).2
    nlinarith
  have hcp : (1+1/(c:ℚ))*beta p ≤ price c := by
    simp [special] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · by_cases hsmall : p < 22
      · apply local_bound
        obtain ⟨j,hj⟩ := hd
        have hjlt : j < 5 := by omega
        have hr : p = 5*j-1 := by omega
        exact hr ▸ finite_5 ⟨j,hjlt⟩
      · exact tail_bound 22 (by decide) (by omega) (by norm_num [price])
    · by_cases hsmall : p < 24
      · apply local_bound
        obtain ⟨j,hj⟩ := hd
        have hjlt : j < 4 := by omega
        have hr : p = 7*j-1 := by omega
        exact hr ▸ finite_7 ⟨j,hjlt⟩
      · exact tail_bound 24 (by decide) (by omega) (by norm_num [price])
    · by_cases hsmall : p < 81
      · apply local_bound
        obtain ⟨j,hj⟩ := hd
        have hjlt : j < 8 := by omega
        have hr : p = 11*j-1 := by omega
        exact hr ▸ finite_11 ⟨j,hjlt⟩
      · exact tail_bound 81 (by decide) (by omega) (by norm_num [price])
    · by_cases hsmall : p < 166
      · apply local_bound
        obtain ⟨j,hj⟩ := hd
        have hjlt : j < 13 := by omega
        have hr : p = 13*j-1 := by omega
        exact hr ▸ finite_13 ⟨j,hjlt⟩
      · exact tail_bound 166 (by decide) (by omega) (by norm_num [price])
    · by_cases hsmall : p < 48
      · apply local_bound
        obtain ⟨j,hj⟩ := hd
        have hjlt : j < 3 := by omega
        have hr : p = 19*j-1 := by omega
        exact hr ▸ finite_19 ⟨j,hjlt⟩
      · exact tail_bound 48 (by decide) (by omega) (by norm_num [price])
    · by_cases hsmall : p < 131
      · apply local_bound
        obtain ⟨j,hj⟩ := hd
        have hjlt : j < 4 := by omega
        have hr : p = 37*j-1 := by omega
        exact hr ▸ finite_37 ⟨j,hjlt⟩
      · exact tail_bound 131 (by decide) (by omega) (by norm_num [price])
    · by_cases hsmall : p < 1117
      · apply local_bound
        obtain ⟨j,hj⟩ := hd
        have hjlt : j < 26 := by omega
        have hr : p = 43*j-1 := by omega
        exact hr ▸ finite_43 ⟨j,hjlt⟩
      · exact tail_bound 1117 (by decide) (by omega) (by norm_num [price])
    · by_cases hsmall : p < 211
      · apply local_bound
        obtain ⟨j,hj⟩ := hd
        have hjlt : j < 4 := by omega
        have hr : p = 53*j-1 := by omega
        exact hr ▸ finite_53 ⟨j,hjlt⟩
      · exact tail_bound 211 (by decide) (by omega) (by norm_num [price])
    · by_cases hsmall : p < 283
      · apply local_bound
        obtain ⟨j,hj⟩ := hd
        have hjlt : j < 4 := by omega
        have hr : p = 71*j-1 := by omega
        exact hr ▸ finite_71 ⟨j,hjlt⟩
      · exact tail_bound 283 (by decide) (by omega) (by norm_num [price])
    · by_cases hsmall : p < 1200
      · apply local_bound
        obtain ⟨j,hj⟩ := hd
        have hjlt : j < 17 := by omega
        have hr : p = 73*j-1 := by omega
        exact hr ▸ finite_73 ⟨j,hjlt⟩
      · exact tail_bound 1200 (by decide) (by omega) (by norm_num [price])
    · by_cases hsmall : p < 822
      · apply local_bound
        obtain ⟨j,hj⟩ := hd
        have hjlt : j < 8 := by omega
        have hr : p = 103*j-1 := by omega
        exact hr ▸ finite_103 ⟨j,hjlt⟩
      · exact tail_bound 822 (by decide) (by omega) (by norm_num [price])
    · by_cases hsmall : p < 1197
      · apply local_bound
        obtain ⟨j,hj⟩ := hd
        have hjlt : j < 10 := by omega
        have hr : p = 127*j-1 := by omega
        exact hr ▸ finite_127 ⟨j,hjlt⟩
      · exact tail_bound 1197 (by decide) (by omega) (by norm_num [price])
  dsimp [beta]
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hcp (by positivity)

theorem caps :
    beta 5 ≤ 16466/12625 ∧ beta 7 ≤ 4983/4000 ∧
    beta 11 ≤ 27957/25250 ∧ beta 53 ≤ 1 ∧
    beta 71 ≤ 51064/51005 ∧ beta 107 ≤ 1 ∧ beta 127 ≤ 25239/25000 ∧ beta 191 ≤ 1920/1919 := by
  have v (x m r : ℕ) (h : x=3^m*r) (hr : ¬3 ∣ r) : padicValNat 3 x = m := by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    subst x
    have hr0 : r ≠ 0 := fun e => hr (e ▸ dvd_zero _)
    rw [padicValNat.mul (pow_ne_zero _ (by decide)) hr0, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd hr, add_zero]
  norm_num [beta, price, v 6 1 2 (by decide) (by decide), v 8 0 8 (by decide) (by decide),
    v 12 1 4 (by decide) (by decide), v 54 3 2 (by decide) (by decide),
    v 72 2 8 (by decide) (by decide), v 108 3 4 (by decide) (by decide), v 128 0 128 (by decide) (by decide), v 192 1 64 (by decide) (by decide), cost]

end H1Sources


namespace H1Sources

theorem short_leaf {q : ℕ} (hp : q.Prime) (hne : q ≠ 2) (h3 : 3 ∣ q + 1)
    (hf : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3) (hsmall : q < 201) :
    q ∈ ({5,11,17,23,47,53,71,107,191} : Finset ℕ) := by
  have check : ∀ i : Fin 201, (i.val.Prime ∧ i.val ≠ 2 ∧ 3 ∣ i.val+1 ∧
        ∀ x ∈ (i.val+1).primeFactors, x=2 ∨ x=3) →
      i.val ∈ ({5,11,17,23,47,53,71,107,191} : Finset ℕ) := by decide +kernel
  apply check ⟨q,hsmall⟩
  refine ⟨hp, hne, h3, fun c hc => ?_⟩
  by_cases h2 : c=2
  · exact Or.inl h2
  · exact Or.inr (hf c (Nat.prime_of_mem_primeFactors hc) h2 (Nat.dvd_of_mem_primeFactors hc))

end H1Sources

namespace SmallSource
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (mersenne_bound two_pow_of_no_odd_prime)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R3

/-- Bound the two sorts of terminal primes using their individual certified weights. -/
theorem leaf_product {L : Finset ℕ} {β : ℕ → ℚ}
    (hprime : ∀ q ∈ L, q.Prime ∧ q ≠ 2)
    (hleaf : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=3)
    (hex : ∀ q ∈ L, q ≠ 3 ∧ q ≠ 31)
    (hpos : ∀ q ∈ L, 0 < β q)
    (hB : ∀ q ∈ L, β q ≤ (((q:ℚ)+1)/((q:ℚ)-1))/(101/100)^padicValNat 3 (q+1))
    (hn17 : 17 ∉ L)
    (hn23 : 23 ∉ L)
    (hn47 : 47 ∉ L)
    (h5 : β 5 ≤ 16466/12625)
    (h7 : β 7 ≤ 4983/4000)
    (h11 : β 11 ≤ 27957/25250)
    (h53 : β 53 ≤ 1)
    (h71 : β 71 ≤ 51064/51005)
    (h107 : β 107 ≤ 1)
    (h127 : β 127 ≤ 25239/25000)
    (h191 : β 191 ≤ 1920/1919)
    : (∏ q ∈ L, β q) ≤ ((4983/4000) * (25239/25000) * (2048/2047)) * ((16466/12625) * ((27957/25250) * ((51064/51005) * ((1920/1919))))) := by
  classical
  let M := L.filter (fun q => ¬3 ∣ q+1)
  let Z := L.filter (fun q => 3 ∣ q+1)
  let W : ℕ → ℚ := fun q => if q=3 ∨ q=31 then 1 else max 1 (β q)
  have hm : (∏ q ∈ M, β q) ≤ 4983/4000 * (25239/25000) * (2048/2047) := by
    have h := mersenne_bound W M
      (fun q hq => (hprime q (mem_filter.mp hq).1).1)
      (fun q hq => two_pow_of_no_odd_prime (fun c hc hc2 hd =>
        (mem_filter.mp hq).2 (hleaf q (mem_filter.mp hq).1 c hc hc2 hd ▸ hd)))
      (by
        intro q hq
        obtain ⟨hqL,hn3⟩ := mem_filter.mp hq
        have hne := not_or.mpr (hex q hqL)
        have hq2 : (2:ℚ) ≤ q := by exact_mod_cast (hprime q hqL).1.two_le
        simp only [W,if_neg hne]
        refine ⟨lt_of_lt_of_le (by norm_num : (0:ℚ)<1) (le_max_left ..),max_le ?_ ?_⟩
        · apply (le_div_iff₀ (by linarith : (0:ℚ)<q-1)).mpr
          linarith
        · simpa [padicValNat.eq_zero_of_not_dvd hn3] using hB q hqL)
      (by simp [W])
    have hle : (∏ q ∈ M, β q) ≤ ∏ q ∈ M, W q := by
      apply Finset.prod_le_prod
      · exact fun q hq => (hpos q (mem_filter.mp hq).1).le
      · intro q hq
        simpa only [W,if_neg (not_or.mpr (hex q (mem_filter.mp hq).1))] using le_max_right 1 (β q)
    have h7' : max 1 (β 7) ≤ 4983/4000 := max_le (by norm_num) h7
    have h127' : max 1 (β 127) ≤ 25239/25000 := max_le (by norm_num) h127
    have hp127 : (0:ℚ) ≤ max 1 (β 127) := le_trans (by norm_num) (le_max_left ..)
    norm_num [W] at h
    exact hle.trans (h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul h7' h127' hp127 (by norm_num)) (by norm_num)))
  let A : Finset ℕ := {5,11,53,71,107,191}
  let V : ℕ → ℚ := fun q => max 1 (β q)
  have hz : (∏ q ∈ Z, β q) ≤ (16466/12625) * ((27957/25250) * ((51064/51005) * ((1920/1919)))) := by
    have hl : (∏ q ∈ Z, β q) ≤ ∏ q ∈ Z, V q :=
      Finset.prod_le_prod (fun q hq => (hpos q (mem_filter.mp hq).1).le) (fun q _ => le_max_right ..)
    have ha : (∏ q ∈ Z, V q) ≤ ∏ q ∈ A, V q := by
      apply prod_le_active
      · exact fun q _ => le_trans (by norm_num : (0:ℚ) ≤ 1) (le_max_left ..)
      · intro q hq hnot
        obtain ⟨hqL,hqd⟩ := mem_filter.mp hq
        have hqlo : 201 ≤ q := by
          by_contra! hh
          have hx := H1Sources.short_leaf (hprime q hqL).1 (hprime q hqL).2 hqd (hleaf q hqL) (by omega)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hnot (by simp [A])
          · exact hnot (by simp [A])
          · exact hn17 hqL
          · exact hn23 hqL
          · exact hn47 hqL
          · exact hnot (by simp [A])
          · exact hnot (by simp [A])
          · exact hnot (by simp [A])
          · exact hnot (by simp [A])
        apply max_le le_rfl
        exact (hB q hqL).trans (by
          simpa [show ((100:ℚ)+1)/100=101/100 by norm_num] using
            leaf3_tail_le_one (d:=100) (by decide) hqlo hqd)
      · exact fun q _ => le_max_left ..
    have h5' : V 5 ≤ 16466/12625 := max_le (by norm_num) h5
    have h11' : V 11 ≤ 27957/25250 := max_le (by norm_num) h11
    have h53' : V 53 ≤ 1 := max_le (by norm_num) h53
    have h71' : V 71 ≤ 51064/51005 := max_le (by norm_num) h71
    have h107' : V 107 ≤ 1 := max_le (by norm_num) h107
    have h191' : V 191 ≤ 1920/1919 := max_le (by norm_num) h191
    have hv (q : ℕ) : 0 ≤ V q := le_trans (by norm_num) (le_max_left ..)
    apply (hl.trans ha).trans
    simp [A]
    calc V 5 * (V 11 * (V 53 * (V 71 * (V 107 * (V 191))))) ≤ (16466/12625) * ((27957/25250) * ((1) * ((51064/51005) * ((1) * ((1920/1919)))))) := by
          gcongr
      _ = _ := by ring
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => 3 ∣ q+1) β, mul_comm]
  exact mul_le_mul hm hz (Finset.prod_nonneg (fun q hq => (hpos q (mem_filter.mp hq).1).le)) (by norm_num)

end SmallSource

namespace SmallSource
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R3
open H1Sources (beta beta_bounds beta_step caps)

theorem close {m : ℕ} {P F : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2^m+1)*(1+3^5)*(∏ p ∈ P, (p+1)) = 2^(m+1)*3^5*(∏ p ∈ P, p))
    (hm : 2^20 ≤ m) (hFP : F ⊆ P) (h31 : 31 ∈ F)
    (hFcl : ∀ q ∈ P \ F, ∀ c ∈ F, ¬c ∣ q+1)
    (hrem : (∑ p ∈ P \ F, padicValNat 3 (p+1)) ≤ 4)
    (hKK : ((((1+3^5)*(∏ p ∈ F, (p+1)) : ℕ) : ℚ) / ((3^5*(∏ p ∈ F, p) : ℕ) : ℚ)) ≤
      (244*32*62:ℚ)/(243*31*61)*(2097154/2097153))
    (hn17 : 17 ∉ P) (hn23 : 23 ∉ P) (hn47 : 47 ∉ P) (h61 : 61 ∈ F)
    (h7 : ∀ p ∈ P, 7 ∣ p+1 → p=13) (h5 : ∀ p ∈ P, 5 ∣ p+1 → p=19) : False := by
  classical
  have hp' (p : ℕ) (hp : p ∈ P \ F) := hP p (mem_sdiff.mp hp).1
  have hf (p : ℕ) (hp : p ∈ F) := (hP p (hFP hp)).1
  have hk : 0 < 3^5 * ∏ p ∈ F, p := mul_pos (by positivity) (prod_pos fun p hp => (hf p hp).pos)
  obtain ⟨L, hLP, hterm, hmain⟩ := master_gen_t hp' (hK_strip3 hf) hk (strip_subset hFP E)
    (t := 101/100) (by norm_num) hrem beta (fun p hp => beta_bounds (hp' p hp).1 (hp' p hp).2)
    (by
      intro p hp c _ hd _ hdiff
      obtain ⟨hpP,hpF⟩ := mem_sdiff.mp hp
      exact beta_step (hP p hpP).1 (hP p hpP).2 (fun he => hn17 (he ▸ hpP))
        (fun he => hn23 (he ▸ hpP)) (fun he => hn47 (he ▸ hpP))
        (fun he => hpF (he ▸ h31)) (fun he => hpF (he ▸ h61)) (h7 p hpP) (h5 p hpP) hd hdiff)
  have hL (q : ℕ) (hq : q ∈ L) := hp' q (hLP hq)
  have hleaf (q : ℕ) (hq : q ∈ L) (c : ℕ) (hc : c.Prime) (h2 : c ≠ 2) (hd : c ∣ q+1) : c=3 := by
    rcases mem_insert.mp (hterm q hq c hc h2 hd) with he | hcF
    · exact he
    · exact (hFcl q (hLP hq) c hcF hd).elim
  have hpos (q : ℕ) (hq : q ∈ L) : 0 < beta q :=
    lt_of_lt_of_le (div_pos (by positivity) (pow_pos (by norm_num) _))
      (beta_bounds (hL q hq).1 (hL q hq).2).1
  obtain ⟨c5,c7,c11,c53,c71,c107,c127,c191⟩ := caps
  have hprod := leaf_product hL hleaf (fun q hq =>
    ⟨fun he => h3P (he ▸ (mem_sdiff.mp (hLP hq)).1),
     fun he => (mem_sdiff.mp (hLP hq)).2 (he ▸ h31)⟩) hpos
    (fun q hq => (beta_bounds (hL q hq).1 (hL q hq).2).2)
    (fun h => hn17 ((Finset.mem_sdiff.mp (hLP h)).1)) (fun h => hn23 ((Finset.mem_sdiff.mp (hLP h)).1)) (fun h => hn47 ((Finset.mem_sdiff.mp (hLP h)).1)) c5 c7 c11 c53 c71 c107 c127 c191
  let K : ℚ := (244*32*62)/(243*31*61)*(2097154/2097153)*(101/100)^4
  let R : ℚ := ((4983/4000) * (25239/25000) * (2048/2047)) * ((16466/12625) * ((27957/25250) * ((51064/51005) * ((1920/1919)))))
  apply close_20 (KK:=K) (R:=R) hm _ (by norm_num [K]) (by norm_num [R]) (by norm_num [K,R])
  apply hmain.trans
  dsimp only [K,R]
  apply mul_le_mul _ hprod (Finset.prod_nonneg fun q hq => (hpos q hq).le) (by positivity)
  rw [← mul_assoc (1+1/(2:ℚ)^m) _ ((101/100)^4)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKK (by positivity)) (by positivity)

end SmallSource

namespace H1No47

def cost (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

def price (p : ℕ) : ℚ :=
  if p = 5 then (41109 / 31250 : ℚ) else
  if p = 7 then (1244541 / 1000000 : ℚ) else
  if p = 11 then (558491 / 500000 : ℚ) else
  if p = 13 then (1088973 / 1000000 : ℚ) else
  if p = 19 then (13703 / 12500 : ℚ) else
  if p = 37 then (260357 / 250000 : ℚ) else
  if p = 43 then (10239 / 10000 : ℚ) else
  if p = 47 then (1022979 / 1000000 : ℚ) else
  if p = 73 then (507011 / 500000 : ℚ) else
  if p = 103 then (1011189 / 1000000 : ℚ) else
  if p = 127 then (1008131 / 1000000 : ℚ) else
  if p = 191 then (1005487 / 1000000 : ℚ) else
  if p = 257 then (50219 / 50000 : ℚ) else
  if p = 281 then (251337 / 250000 : ℚ) else
  if p = 751 then (500833 / 500000 : ℚ) else
  if p = 823 then (500733 / 500000 : ℚ) else
  cost p

def beta (p : ℕ) : ℚ := price p / (201 / 200 : ℚ) ^ padicValNat 3 (p + 1)

def default (p : ℕ) : ℚ := cost p / (201 / 200 : ℚ) ^ padicValNat 3 (p + 1)

private def special : Finset ℕ := {5, 7, 11, 13, 19, 37, 43, 47, 73, 103, 127, 191, 257, 281, 751, 823}

private lemma ordinary {c : ℕ} (h : c ∉ special) : price c = cost c := by
  simp [special, not_or] at h
  simp [price, h]

theorem beta_bounds {p : ℕ} (hp : p.Prime) (_hp2 : p ≠ 2) :
    (1 + 1 / (p : ℚ)) / (201 / 200 : ℚ)^padicValNat 3 (p + 1) ≤ beta p ∧
      beta p ≤ (((p : ℚ) + 1) / ((p : ℚ) - 1)) / (201 / 200 : ℚ)^padicValNat 3 (p + 1) := by
  have H : 1 + 1/(p : ℚ) ≤ price p ∧ price p ≤ cost p := by
    by_cases h : p ∈ special
    · simp [special] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [price, cost]
    · rw [ordinary h]
      refine ⟨?_, le_rfl⟩
      have h0 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
      dsimp [cost]
      apply (le_div_iff₀ (by linarith : (0:ℚ) < p - 1)).2
      field_simp
      linarith
  exact ⟨div_le_div_of_nonneg_right H.1 (by positivity), div_le_div_of_nonneg_right H.2 (by positivity)⟩

private def units (x : ℕ) : ℕ :=
  if 9 ∣ x then 2 else if 3 ∣ x then 1 else 0

private lemma units_le (x : ℕ) (hx : 0 < x) : units x ≤ padicValNat 3 x := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  unfold units
  split_ifs with h9 h3
  · exact (padicValNat_dvd_iff_le hx.ne').mp h9
  · exact (padicValNat_dvd_iff_le hx.ne').mp (show 3^1 ∣ x by simpa using h3)
  · exact Nat.zero_le _

private def finiteCheck (c p : ℕ) : Prop :=
  (c ∣ p+1 ∧ p ≠ 2 ∧ p ≠ 17 ∧ p ≠ 23 ∧ p ≠ 31 ∧ p ≠ 61 ∧ ¬9 ∣ p+1 ∧ (¬7 ∣ p+1 ∨ p=13) ∧
    (¬5 ∣ p+1 ∨ p=19) ∧ (∀ q ∈ ({5,7,11,13,19} : Finset ℕ), q ∣ p+1 → c≤q) ∧ p.Prime) →
    (1+1/(c:ℚ)) * (price p / (201/200:ℚ)^units (p+1)) ≤ price c

private instance (c p : ℕ) : Decidable (finiteCheck c p) := by
  unfold finiteCheck
  infer_instance

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_5 : ∀ i : Fin 5, finiteCheck 5 (5*i.val-1) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_7 : ∀ i : Fin 4, finiteCheck 7 (7*i.val-1) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_11 : ∀ i : Fin 8, finiteCheck 11 (11*i.val-1) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_13 : ∀ i : Fin 14, finiteCheck 13 (13*i.val-1) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_19 : ∀ i : Fin 3, finiteCheck 19 (19*i.val-1) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_37 : ∀ i : Fin 4, finiteCheck 37 (37*i.val-1) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_43 : ∀ i : Fin 74, finiteCheck 43 (43*i.val-1) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_47 : ∀ i : Fin 26, finiteCheck 47 (47*i.val-1) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_73 : ∀ i : Fin 86, finiteCheck 73 (73*i.val-1) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_103 : ∀ i : Fin 14, finiteCheck 103 (103*i.val-1) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_127 : ∀ i : Fin 62, finiteCheck 127 (127*i.val-1) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_191 : ∀ i : Fin 42, finiteCheck 191 (191*i.val-1) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_257 : ∀ i : Fin 16, finiteCheck 257 (257*i.val-1) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_281 : ∀ i : Fin 4, finiteCheck 281 (281*i.val-1) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_751 : ∀ i : Fin 8, finiteCheck 751 (751*i.val-1) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_823 : ∀ i : Fin 10, finiteCheck 823 (823*i.val-1) := by decide +kernel

theorem beta_step {p c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h17 : p ≠ 17) (h23 : p ≠ 23) (h31 : p ≠ 31) (h61 : p ≠ 61) (h9 : ¬9 ∣ p + 1) (h7 : 7 ∣ p + 1 → p=13)
    (h5 : 5 ∣ p + 1 → p = 19) (hmin : ∀ q ∈ ({5,7,11,13,19} : Finset ℕ), q ∣ p+1 → c≤q) (hd : c ∣ p + 1) (hn : beta c ≠ default c) :
    ((1+1/(c:ℚ))/(201/200:ℚ)^padicValNat 3 (c+1)) * beta p ≤ beta c := by
  have hs : c ∈ special := by
    by_contra hn'
    exact hn (by simp [beta, default, ordinary hn'])
  have local_bound (check : finiteCheck c p) : (1+1/(c:ℚ)) * beta p ≤ price c := by
    have hpre := check ⟨hd, hp2, h17, h23, h31, h61, h9, or_iff_not_imp_left.mpr (by simpa using h7), or_iff_not_imp_left.mpr (by simpa using h5), hmin, hp⟩
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hpre
    have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 201/200) (units_le (p+1) (by omega))
    have hprice : 0 ≤ price p := by
      by_cases h : p ∈ special
      · simp [special] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [price]
      · have hh : (1:ℚ) < p := by exact_mod_cast hp.one_lt
        rw [ordinary h]
        exact div_nonneg (by positivity) (by linarith)
    exact div_le_div_of_nonneg_left hprice (by positivity) hpow
  have tail_bound (N : ℕ) (hN : 1 < N) (hsmall : N ≤ p)
      (hcap : (1+1/(c:ℚ))*(((N:ℚ)+1)/(N-1)) ≤ price c) : (1+1/(c:ℚ)) * beta p ≤ price c := by
    have hNq : (1:ℚ) < N := by exact_mod_cast hN
    have hNp : (N:ℚ) ≤ p := by exact_mod_cast hsmall
    have hpos : 0 ≤ ((p:ℚ)+1)/((p:ℚ)-1) := div_nonneg (by positivity) (by linarith)
    refine (mul_le_mul_of_nonneg_left ((beta_bounds hp hp2).2.trans
      ((div_le_self hpos (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 201/200))).trans ?_)) (by positivity)).trans hcap
    apply (div_le_div_iff₀ (by linarith : (0:ℚ)<p-1) (by linarith : (0:ℚ)<N-1)).2
    nlinarith
  have hcp : (1+1/(c:ℚ))*beta p ≤ price c := by
    simp [special] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · by_cases hsmall : p < 22
      · apply local_bound
        obtain ⟨j,hj⟩ := hd
        have hjlt : j < 5 := by omega
        have hr : p = 5*j-1 := by omega
        exact hr ▸ finite_5 ⟨j,hjlt⟩
      · exact tail_bound 22 (by decide) (by omega) (by norm_num [price])
    · by_cases hsmall : p < 24
      · apply local_bound
        obtain ⟨j,hj⟩ := hd
        have hjlt : j < 4 := by omega
        have hr : p = 7*j-1 := by omega
        exact hr ▸ finite_7 ⟨j,hjlt⟩
      · exact tail_bound 24 (by decide) (by omega) (by norm_num [price])
    · by_cases hsmall : p < 85
      · apply local_bound
        obtain ⟨j,hj⟩ := hd
        have hjlt : j < 8 := by omega
        have hr : p = 11*j-1 := by omega
        exact hr ▸ finite_11 ⟨j,hjlt⟩
      · exact tail_bound 85 (by decide) (by omega) (by norm_num [price])
    · by_cases hsmall : p < 180
      · apply local_bound
        obtain ⟨j,hj⟩ := hd
        have hjlt : j < 14 := by omega
        have hr : p = 13*j-1 := by omega
        exact hr ▸ finite_13 ⟨j,hjlt⟩
      · exact tail_bound 180 (by decide) (by omega) (by norm_num [price])
    · by_cases hsmall : p < 50
      · apply local_bound
        obtain ⟨j,hj⟩ := hd
        have hjlt : j < 3 := by omega
        have hr : p = 19*j-1 := by omega
        exact hr ▸ finite_19 ⟨j,hjlt⟩
      · exact tail_bound 50 (by decide) (by omega) (by norm_num [price])
    · by_cases hsmall : p < 144
      · apply local_bound
        obtain ⟨j,hj⟩ := hd
        have hjlt : j < 4 := by omega
        have hr : p = 37*j-1 := by omega
        exact hr ▸ finite_37 ⟨j,hjlt⟩
      · exact tail_bound 144 (by decide) (by omega) (by norm_num [price])
    · by_cases hsmall : p < 3178
      · apply local_bound
        obtain ⟨j,hj⟩ := hd
        have hjlt : j < 74 := by omega
        have hr : p = 43*j-1 := by omega
        exact hr ▸ finite_43 ⟨j,hjlt⟩
      · exact tail_bound 3178 (by decide) (by omega) (by norm_num [price])
    · by_cases hsmall : p < 1201
      · apply local_bound
        obtain ⟨j,hj⟩ := hd
        have hjlt : j < 26 := by omega
        have hr : p = 47*j-1 := by omega
        exact hr ▸ finite_47 ⟨j,hjlt⟩
      · exact tail_bound 1201 (by decide) (by omega) (by norm_num [price])
    · by_cases hsmall : p < 6271
      · apply local_bound
        obtain ⟨j,hj⟩ := hd
        have hjlt : j < 86 := by omega
        have hr : p = 73*j-1 := by omega
        exact hr ▸ finite_73 ⟨j,hjlt⟩
      · exact tail_bound 6271 (by decide) (by omega) (by norm_num [price])
    · by_cases hsmall : p < 1366
      · apply local_bound
        obtain ⟨j,hj⟩ := hd
        have hjlt : j < 14 := by omega
        have hr : p = 103*j-1 := by omega
        exact hr ▸ finite_103 ⟨j,hjlt⟩
      · exact tail_bound 1366 (by decide) (by omega) (by norm_num [price])
    · by_cases hsmall : p < 7845
      · apply local_bound
        obtain ⟨j,hj⟩ := hd
        have hjlt : j < 62 := by omega
        have hr : p = 127*j-1 := by omega
        exact hr ▸ finite_127 ⟨j,hjlt⟩
      · exact tail_bound 7845 (by decide) (by omega) (by norm_num [price])
    · by_cases hsmall : p < 7999
      · apply local_bound
        obtain ⟨j,hj⟩ := hd
        have hjlt : j < 42 := by omega
        have hr : p = 191*j-1 := by omega
        exact hr ▸ finite_191 ⟨j,hjlt⟩
      · exact tail_bound 7999 (by decide) (by omega) (by norm_num [price])
    · by_cases hsmall : p < 4108
      · apply local_bound
        obtain ⟨j,hj⟩ := hd
        have hjlt : j < 16 := by omega
        have hr : p = 257*j-1 := by omega
        exact hr ▸ finite_257 ⟨j,hjlt⟩
      · exact tail_bound 4108 (by decide) (by omega) (by norm_num [price])
    · by_cases hsmall : p < 1123
      · apply local_bound
        obtain ⟨j,hj⟩ := hd
        have hjlt : j < 4 := by omega
        have hr : p = 281*j-1 := by omega
        exact hr ▸ finite_281 ⟨j,hjlt⟩
      · exact tail_bound 1123 (by decide) (by omega) (by norm_num [price])
    · by_cases hsmall : p < 5990
      · apply local_bound
        obtain ⟨j,hj⟩ := hd
        have hjlt : j < 8 := by omega
        have hr : p = 751*j-1 := by omega
        exact hr ▸ finite_751 ⟨j,hjlt⟩
      · exact tail_bound 5990 (by decide) (by omega) (by norm_num [price])
    · by_cases hsmall : p < 7981
      · apply local_bound
        obtain ⟨j,hj⟩ := hd
        have hjlt : j < 10 := by omega
        have hr : p = 823*j-1 := by omega
        exact hr ▸ finite_823 ⟨j,hjlt⟩
      · exact tail_bound 7981 (by decide) (by omega) (by norm_num [price])
  dsimp [beta]
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hcp (by positivity)

theorem caps :
    beta 5 ≤ 54812/41875 ∧ beta 7 ≤ 1244541/1000000 ∧
    beta 11 ≤ 558491/502500 ∧ beta 47 ≤ 340993/335000 ∧
    beta 127 ≤ 1008131/1000000 ∧ beta 191 ≤ 1005487/1005000 ∧ beta 383 ≤ 12800/12797 := by
  have v (x m r : ℕ) (h : x=3^m*r) (hr : ¬3 ∣ r) : padicValNat 3 x = m := by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    subst x
    have hr0 : r ≠ 0 := fun e => hr (e ▸ dvd_zero _)
    rw [padicValNat.mul (pow_ne_zero _ (by decide)) hr0, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd hr, add_zero]
  norm_num [beta, price, v 6 1 2 (by decide) (by decide), v 8 0 8 (by decide) (by decide),
    v 12 1 4 (by decide) (by decide), v 48 1 16 (by decide) (by decide),
    v 128 0 128 (by decide) (by decide), v 192 1 64 (by decide) (by decide), v 384 1 128 (by decide) (by decide), cost]

end H1No47


namespace H1No47

theorem short_leaf {q : ℕ} (hp : q.Prime) (hne : q ≠ 2) (h3 : 3 ∣ q + 1) (h9 : ¬9 ∣ q+1)
    (hf : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3) (hsmall : q < 401) :
    q ∈ ({5,11,23,47,191,383} : Finset ℕ) := by
  have check : ∀ i : Fin 401, (i.val.Prime ∧ i.val ≠ 2 ∧ 3 ∣ i.val+1 ∧ ¬9 ∣ i.val+1 ∧
        ∀ x ∈ (i.val+1).primeFactors, x=2 ∨ x=3) →
      i.val ∈ ({5,11,23,47,191,383} : Finset ℕ) := by decide +kernel
  apply check ⟨q,hsmall⟩
  refine ⟨hp, hne, h3, h9, fun c hc => ?_⟩
  by_cases h2 : c=2
  · exact Or.inl h2
  · exact Or.inr (hf c (Nat.prime_of_mem_primeFactors hc) h2 (Nat.dvd_of_mem_primeFactors hc))

end H1No47

namespace LastSource
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (mersenne_bound two_pow_of_no_odd_prime)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R3

/-- Bound the two sorts of terminal primes using their individual certified weights. -/
theorem leaf_product {L : Finset ℕ} {β : ℕ → ℚ}
    (hprime : ∀ q ∈ L, q.Prime ∧ q ≠ 2)
    (hleaf : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=3)
    (hex : ∀ q ∈ L, q ≠ 3 ∧ q ≠ 31)
    (hpos : ∀ q ∈ L, 0 < β q)
    (hB : ∀ q ∈ L, β q ≤ (((q:ℚ)+1)/((q:ℚ)-1))/(201/200)^padicValNat 3 (q+1))
    (h9L : ∀ q ∈ L, ¬9 ∣ q+1)
    (hn23 : 23 ∉ L)
    (h5 : β 5 ≤ 54812/41875)
    (h7 : β 7 ≤ 1244541/1000000)
    (h11 : β 11 ≤ 558491/502500)
    (h47 : β 47 ≤ 340993/335000)
    (h127 : β 127 ≤ 1008131/1000000)
    (h191 : β 191 ≤ 1005487/1005000)
    (h383 : β 383 ≤ 12800/12797)
    : (∏ q ∈ L, β q) ≤ ((1244541/1000000) * (1008131/1000000) * (2048/2047)) * ((54812/41875) * ((558491/502500) * ((340993/335000) * ((1005487/1005000) * ((12800/12797)))))) := by
  classical
  let M := L.filter (fun q => ¬3 ∣ q+1)
  let Z := L.filter (fun q => 3 ∣ q+1)
  let W : ℕ → ℚ := fun q => if q=3 ∨ q=31 then 1 else max 1 (β q)
  have hm : (∏ q ∈ M, β q) ≤ 1244541/1000000 * (1008131/1000000) * (2048/2047) := by
    have h := mersenne_bound W M
      (fun q hq => (hprime q (mem_filter.mp hq).1).1)
      (fun q hq => two_pow_of_no_odd_prime (fun c hc hc2 hd =>
        (mem_filter.mp hq).2 (hleaf q (mem_filter.mp hq).1 c hc hc2 hd ▸ hd)))
      (by
        intro q hq
        obtain ⟨hqL,hn3⟩ := mem_filter.mp hq
        have hne := not_or.mpr (hex q hqL)
        have hq2 : (2:ℚ) ≤ q := by exact_mod_cast (hprime q hqL).1.two_le
        simp only [W,if_neg hne]
        refine ⟨lt_of_lt_of_le (by norm_num : (0:ℚ)<1) (le_max_left ..),max_le ?_ ?_⟩
        · apply (le_div_iff₀ (by linarith : (0:ℚ)<q-1)).mpr
          linarith
        · simpa [padicValNat.eq_zero_of_not_dvd hn3] using hB q hqL)
      (by simp [W])
    have hle : (∏ q ∈ M, β q) ≤ ∏ q ∈ M, W q := by
      apply Finset.prod_le_prod
      · exact fun q hq => (hpos q (mem_filter.mp hq).1).le
      · intro q hq
        simpa only [W,if_neg (not_or.mpr (hex q (mem_filter.mp hq).1))] using le_max_right 1 (β q)
    have h7' : max 1 (β 7) ≤ 1244541/1000000 := max_le (by norm_num) h7
    have h127' : max 1 (β 127) ≤ 1008131/1000000 := max_le (by norm_num) h127
    have hp127 : (0:ℚ) ≤ max 1 (β 127) := le_trans (by norm_num) (le_max_left ..)
    norm_num [W] at h
    exact hle.trans (h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul h7' h127' hp127 (by norm_num)) (by norm_num)))
  let A : Finset ℕ := {5,11,47,191,383}
  let V : ℕ → ℚ := fun q => max 1 (β q)
  have hz : (∏ q ∈ Z, β q) ≤ (54812/41875) * ((558491/502500) * ((340993/335000) * ((1005487/1005000) * ((12800/12797))))) := by
    have hl : (∏ q ∈ Z, β q) ≤ ∏ q ∈ Z, V q :=
      Finset.prod_le_prod (fun q hq => (hpos q (mem_filter.mp hq).1).le) (fun q _ => le_max_right ..)
    have ha : (∏ q ∈ Z, V q) ≤ ∏ q ∈ A, V q := by
      apply prod_le_active
      · exact fun q _ => le_trans (by norm_num : (0:ℚ) ≤ 1) (le_max_left ..)
      · intro q hq hnot
        obtain ⟨hqL,hqd⟩ := mem_filter.mp hq
        have hqlo : 401 ≤ q := by
          by_contra! hh
          have hx := H1No47.short_leaf (hprime q hqL).1 (hprime q hqL).2 hqd (h9L q hqL) (hleaf q hqL) (by omega)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hnot (by simp [A])
          · exact hnot (by simp [A])
          · exact hn23 hqL
          · exact hnot (by simp [A])
          · exact hnot (by simp [A])
          · exact hnot (by simp [A])
        apply max_le le_rfl
        exact (hB q hqL).trans (by
          simpa [show ((200:ℚ)+1)/200=201/200 by norm_num] using
            leaf3_tail_le_one (d:=200) (by decide) hqlo hqd)
      · exact fun q _ => le_max_left ..
    have h5' : V 5 ≤ 54812/41875 := max_le (by norm_num) h5
    have h11' : V 11 ≤ 558491/502500 := max_le (by norm_num) h11
    have h47' : V 47 ≤ 340993/335000 := max_le (by norm_num) h47
    have h191' : V 191 ≤ 1005487/1005000 := max_le (by norm_num) h191
    have h383' : V 383 ≤ 12800/12797 := max_le (by norm_num) h383
    have hv (q : ℕ) : 0 ≤ V q := le_trans (by norm_num) (le_max_left ..)
    apply (hl.trans ha).trans
    simp [A]
    calc V 5 * (V 11 * (V 47 * (V 191 * (V 383)))) ≤ (54812/41875) * ((558491/502500) * ((340993/335000) * ((1005487/1005000) * ((12800/12797))))) := by
          gcongr
      _ = _ := by ring
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => 3 ∣ q+1) β, mul_comm]
  exact mul_le_mul hm hz (Finset.prod_nonneg (fun q hq => (hpos q (mem_filter.mp hq).1).le)) (by norm_num)

end LastSource

namespace LastSource
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R3
open H1No47 (beta beta_bounds beta_step caps)

theorem close {m : ℕ} {P F : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2^m+1)*(1+3^5)*(∏ p ∈ P, (p+1)) = 2^(m+1)*3^5*(∏ p ∈ P, p))
    (hm : 2^20 ≤ m) (hFP : F ⊆ P) (h31 : 31 ∈ F)
    (hFcl : ∀ q ∈ P \ F, ∀ c ∈ F, ¬c ∣ q+1)
    (hrem : (∑ p ∈ P \ F, padicValNat 3 (p+1)) ≤ 4)
    (hKK : ((((1+3^5)*(∏ p ∈ F, (p+1)) : ℕ) : ℚ) / ((3^5*(∏ p ∈ F, p) : ℕ) : ℚ)) ≤
      (244*32*62:ℚ)/(243*31*61)*(2097154/2097153))
    (hn17 : 17 ∉ P) (hn23 : 23 ∉ P) (h61 : 61 ∈ F)
    (h9 : ∀ p ∈ P \ F, ¬9 ∣ p+1)
    (h7 : ∀ p ∈ P, 7 ∣ p+1 → p=13) (h5 : ∀ p ∈ P, 5 ∣ p+1 → p=19) : False := by
  classical
  have hp' (p : ℕ) (hp : p ∈ P \ F) := hP p (mem_sdiff.mp hp).1
  have hf (p : ℕ) (hp : p ∈ F) := (hP p (hFP hp)).1
  have hk : 0 < 3^5 * ∏ p ∈ F, p := mul_pos (by positivity) (prod_pos fun p hp => (hf p hp).pos)
  obtain ⟨L, hLP, hterm, hmain⟩ := master_gen_t hp' (hK_strip3 hf) hk (strip_subset hFP E)
    (t := 201/200) (by norm_num) hrem beta (fun p hp => beta_bounds (hp' p hp).1 (hp' p hp).2)
    (by
      intro p hp c _ hd hmin hdiff
      obtain ⟨hpP,hpF⟩ := mem_sdiff.mp hp
      apply beta_step (hP p hpP).1 (hP p hpP).2 (fun he => hn17 (he ▸ hpP))
        (fun he => hn23 (he ▸ hpP)) (fun he => hpF (he ▸ h31)) (fun he => hpF (he ▸ h61))
        (h9 p hp) (h7 p hpP) (h5 p hpP) _ hd hdiff
      intro r hr hrd
      have hs : r.Prime ∧ r≠2 ∧ r≠3 := by
        simp only [Finset.mem_insert,Finset.mem_singleton] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide
      apply hmin r hs.1 hs.2.1 _ hrd
      have hnF : r ∉ F := fun hh => hFcl p hp r hh hrd
      simpa only [Finset.mem_insert, not_or] using And.intro hs.2.2 hnF)
  have hL (q : ℕ) (hq : q ∈ L) := hp' q (hLP hq)
  have hleaf (q : ℕ) (hq : q ∈ L) (c : ℕ) (hc : c.Prime) (h2 : c ≠ 2) (hd : c ∣ q+1) : c=3 := by
    rcases mem_insert.mp (hterm q hq c hc h2 hd) with he | hcF
    · exact he
    · exact (hFcl q (hLP hq) c hcF hd).elim
  have hpos (q : ℕ) (hq : q ∈ L) : 0 < beta q :=
    lt_of_lt_of_le (div_pos (by positivity) (pow_pos (by norm_num) _))
      (beta_bounds (hL q hq).1 (hL q hq).2).1
  obtain ⟨c5,c7,c11,c47,c127,c191,c383⟩ := caps
  have hprod := leaf_product hL hleaf (fun q hq =>
    ⟨fun he => h3P (he ▸ (mem_sdiff.mp (hLP hq)).1),
     fun he => (mem_sdiff.mp (hLP hq)).2 (he ▸ h31)⟩) hpos
    (fun q hq => (beta_bounds (hL q hq).1 (hL q hq).2).2)
    (fun q hq => h9 q (hLP hq)) (fun h => hn23 ((Finset.mem_sdiff.mp (hLP h)).1)) c5 c7 c11 c47 c127 c191 c383
  let K : ℚ := (244*32*62)/(243*31*61)*(2097154/2097153)*(201/200)^4
  let R : ℚ := ((1244541/1000000) * (1008131/1000000) * (2048/2047)) * ((54812/41875) * ((558491/502500) * ((340993/335000) * ((1005487/1005000) * ((12800/12797))))))
  apply close_20 (KK:=K) (R:=R) hm _ (by norm_num [K]) (by norm_num [R]) (by norm_num [K,R])
  apply hmain.trans
  dsimp only [K,R]
  apply mul_le_mul _ hprod (Finset.prod_nonneg fun q hq => (hpos q hq).le) (by positivity)
  rw [← mul_assoc (1+1/(2:ℚ)^m) _ ((201/200)^4)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKK (by positivity)) (by positivity)

end LastSource

namespace E5SmallSources
open Finset

private theorem no_nine {T : Finset ℕ} (h5 : 5 ∈ T) (h11 : 11 ∈ T) (h47 : 47 ∈ T)
    (hrem : ∑ p ∈ T, padicValNat 3 (p+1) ≤ 4) : ∀ p ∈ T, ¬9 ∣ p+1 := by
  intro p hp h9
  have diff (a : ℕ) (ha : ¬9 ∣ a+1) : a ≠ p := fun h => ha (h ▸ h9)
  have a5 := diff 5 (by decide)
  have a11 := diff 11 (by decide)
  have a47 := diff 47 (by decide)
  have sub : ({5,11,47,p} : Finset ℕ) ⊆ T := by
    intro q hq
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> assumption
  have H : ∑ q ∈ ({5,11,47,p} : Finset ℕ), padicValNat 3 (q+1) ≤ 4 :=
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans hrem
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have v5 := one_le_padicValNat_of_dvd (by decide : (5+1 : ℕ)≠0) (by decide : 3 ∣ 5+1)
  have v11 := one_le_padicValNat_of_dvd (by decide : (11+1 : ℕ)≠0) (by decide : 3 ∣ 11+1)
  have v47 := one_le_padicValNat_of_dvd (by decide : (47+1 : ℕ)≠0) (by decide : 3 ∣ 47+1)
  change 1 ≤ padicValNat 3 6 at v5
  change 1 ≤ padicValNat 3 12 at v11
  change 1 ≤ padicValNat 3 48 at v47
  have v : 2 ≤ padicValNat 3 (p+1) := (padicValNat_dvd_iff_le (Nat.succ_ne_zero p)).mp h9
  simp [a5,a11,a47] at H
  omega

/-- The only possibilities left by the two bounds on abundancy. -/
theorem either_seventeen_or_twentythree {m : ℕ} {P F : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2^m+1)*(1+3^5)*(∏ p ∈ P, (p+1)) = 2^(m+1)*3^5*(∏ p ∈ P, p))
    (hm : 2^20 ≤ m) (hFP : F ⊆ P) (h31 : 31 ∈ F) (h61 : 61 ∈ F)
    (hFcl : ∀ q ∈ P \ F, ∀ c ∈ F, ¬c ∣ q+1)
    (hrem : ∑ p ∈ P \ F, padicValNat 3 (p+1) ≤ 4)
    (hKK : ((((1+3^5)*(∏ p ∈ F, (p+1)) : ℕ) : ℚ) / ((3^5*(∏ p ∈ F, p) : ℕ) : ℚ)) ≤
      (244*32*62:ℚ)/(243*31*61)*(2097154/2097153))
    (h5 : 5 ∈ P \ F) (h11 : 11 ∈ P \ F) (h47F : 47 ∉ F)
    (h7par : ∀ p ∈ P, 7 ∣ p+1 → p=13) (h5par : ∀ p ∈ P, 5 ∣ p+1 → p=19) :
    17 ∈ P ∨ 23 ∈ P := by
  by_contra! hx
  obtain ⟨h17,h23⟩ := hx
  by_cases h47 : 47 ∈ P
  · have h9 := no_nine h5 h11 (mem_sdiff.mpr ⟨h47,h47F⟩) hrem
    exact LastSource.close hP h3P E hm hFP h31 hFcl hrem hKK h17 h23 h61 h9 h7par h5par
  · exact SmallSource.close hP h3P E hm hFP h31 hFcl hrem hKK h17 h23 h47 h61 h7par h5par

end E5SmallSources

namespace H1Force19

def cost (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

def price (p : ℕ) : ℚ :=
  if p = 5 then (123077 / 100000 : ℚ) else
  if p = 7 then (4983 / 4000 : ℚ) else
  if p = 11 then (11189 / 10000 : ℚ) else
  if p = 13 then (109003 / 100000 : ℚ) else
  if p = 17 then (107679 / 100000 : ℚ) else
  if p = 23 then (6579 / 6250 : ℚ) else
  if p = 29 then (103897 / 100000 : ℚ) else
  if p = 43 then (20513 / 20000 : ℚ) else
  if p = 47 then (128 / 125 : ℚ) else
  if p = 67 then (3178 / 3125 : ℚ) else
  if p = 103 then (101217 / 100000 : ℚ) else
  if p = 127 then (10099 / 10000 : ℚ) else
  cost p

def beta (p : ℕ) : ℚ := price p / (27 / 26 : ℚ) ^ padicValNat 3 (p + 1)

def default (p : ℕ) : ℚ := cost p / (27 / 26 : ℚ) ^ padicValNat 3 (p + 1)

private def special : Finset ℕ := {5, 7, 11, 13, 17, 23, 29, 43, 47, 67, 103, 127}

private lemma ordinary {c : ℕ} (h : c ∉ special) : price c = cost c := by
  simp [special, not_or] at h
  simp [price, h]

theorem beta_bounds {p : ℕ} (hp : p.Prime) (_hp2 : p ≠ 2) :
    (1 + 1 / (p : ℚ)) / (27 / 26 : ℚ)^padicValNat 3 (p + 1) ≤ beta p ∧
      beta p ≤ (((p : ℚ) + 1) / ((p : ℚ) - 1)) / (27 / 26 : ℚ)^padicValNat 3 (p + 1) := by
  have H : 1 + 1/(p : ℚ) ≤ price p ∧ price p ≤ cost p := by
    by_cases h : p ∈ special
    · simp [special] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [price, cost]
    · rw [ordinary h]
      refine ⟨?_, le_rfl⟩
      have h0 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
      dsimp [cost]
      apply (le_div_iff₀ (by linarith : (0:ℚ) < p - 1)).2
      field_simp
      linarith
  exact ⟨div_le_div_of_nonneg_right H.1 (by positivity), div_le_div_of_nonneg_right H.2 (by positivity)⟩

private def units (x : ℕ) : ℕ :=
  if 9 ∣ x then 2 else if 3 ∣ x then 1 else 0

private lemma units_le (x : ℕ) (hx : 0 < x) : units x ≤ padicValNat 3 x := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  unfold units
  split_ifs with h9 h3
  · exact (padicValNat_dvd_iff_le hx.ne').mp h9
  · exact (padicValNat_dvd_iff_le hx.ne').mp (show 3^1 ∣ x by simpa using h3)
  · exact Nat.zero_le _

private def finiteCheck (c p : ℕ) : Prop :=
  (c ∣ p+1 ∧ p ≠ 2 ∧ p ≠ 19 ∧ p ≠ 31 ∧ p ≠ 61 ∧
    (¬7 ∣ p+1 ∨ p=13) ∧ p.Prime) →
    (1+1/(c:ℚ)) * (price p / (27/26:ℚ)^units (p+1)) ≤ price c

private instance (c p : ℕ) : Decidable (finiteCheck c p) := by
  unfold finiteCheck
  infer_instance

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_5 : ∀ i : Fin 16, finiteCheck 5 (5*i.val-1) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_7 : ∀ i : Fin 4, finiteCheck 7 (7*i.val-1) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_11 : ∀ i : Fin 8, finiteCheck 11 (11*i.val-1) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_13 : ∀ i : Fin 13, finiteCheck 13 (13*i.val-1) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_17 : ∀ i : Fin 8, finiteCheck 17 (17*i.val-1) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_23 : ∀ i : Fin 10, finiteCheck 23 (23*i.val-1) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_29 : ∀ i : Fin 16, finiteCheck 29 (29*i.val-1) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_43 : ∀ i : Fin 20, finiteCheck 43 (43*i.val-1) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_47 : ∀ i : Fin 16, finiteCheck 47 (47*i.val-1) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_67 : ∀ i : Fin 15, finiteCheck 67 (67*i.val-1) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_103 : ∀ i : Fin 8, finiteCheck 103 (103*i.val-1) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_127 : ∀ i : Fin 8, finiteCheck 127 (127*i.val-1) := by decide +kernel

theorem beta_step {p c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h19 : p ≠ 19) (h31 : p ≠ 31) (h61 : p ≠ 61)
    (h7 : 7 ∣ p + 1 → p = 13) (hd : c ∣ p + 1) (hn : beta c ≠ default c) :
    ((1+1/(c:ℚ))/(27/26:ℚ)^padicValNat 3 (c+1)) * beta p ≤ beta c := by
  have hs : c ∈ special := by
    by_contra hn'
    exact hn (by simp [beta, default, ordinary hn'])
  have local_bound (check : finiteCheck c p) : (1+1/(c:ℚ)) * beta p ≤ price c := by
    have hpre := check ⟨hd, hp2, h19, h31, h61, or_iff_not_imp_left.mpr (by simpa using h7), hp⟩
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hpre
    have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 27/26) (units_le (p+1) (by omega))
    have hprice : 0 ≤ price p := by
      by_cases h : p ∈ special
      · simp [special] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [price]
      · have hh : (1:ℚ) < p := by exact_mod_cast hp.one_lt
        rw [ordinary h]
        exact div_nonneg (by positivity) (by linarith)
    exact div_le_div_of_nonneg_left hprice (by positivity) hpow
  have tail_bound (N : ℕ) (hN : 1 < N) (hsmall : N ≤ p)
      (hcap : (1+1/(c:ℚ))*(((N:ℚ)+1)/(N-1)) ≤ price c) : (1+1/(c:ℚ)) * beta p ≤ price c := by
    have hNq : (1:ℚ) < N := by exact_mod_cast hN
    have hNp : (N:ℚ) ≤ p := by exact_mod_cast hsmall
    have hpos : 0 ≤ ((p:ℚ)+1)/((p:ℚ)-1) := div_nonneg (by positivity) (by linarith)
    refine (mul_le_mul_of_nonneg_left ((beta_bounds hp hp2).2.trans
      ((div_le_self hpos (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 27/26))).trans ?_)) (by positivity)).trans hcap
    apply (div_le_div_iff₀ (by linarith : (0:ℚ)<p-1) (by linarith : (0:ℚ)<N-1)).2
    nlinarith
  have hcp : (1+1/(c:ℚ))*beta p ≤ price c := by
    simp [special] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · by_cases hsmall : p < 79
      · apply local_bound
        obtain ⟨j,hj⟩ := hd
        have hjlt : j < 16 := by omega
        have hr : p = 5*j-1 := by omega
        exact hr ▸ finite_5 ⟨j,hjlt⟩
      · exact tail_bound 79 (by decide) (by omega) (by norm_num [price])
    · by_cases hsmall : p < 24
      · apply local_bound
        obtain ⟨j,hj⟩ := hd
        have hjlt : j < 4 := by omega
        have hr : p = 7*j-1 := by omega
        exact hr ▸ finite_7 ⟨j,hjlt⟩
      · exact tail_bound 24 (by decide) (by omega) (by norm_num [price])
    · by_cases hsmall : p < 79
      · apply local_bound
        obtain ⟨j,hj⟩ := hd
        have hjlt : j < 8 := by omega
        have hr : p = 11*j-1 := by omega
        exact hr ▸ finite_11 ⟨j,hjlt⟩
      · exact tail_bound 79 (by decide) (by omega) (by norm_num [price])
    · by_cases hsmall : p < 166
      · apply local_bound
        obtain ⟨j,hj⟩ := hd
        have hjlt : j < 13 := by omega
        have hr : p = 13*j-1 := by omega
        exact hr ▸ finite_13 ⟨j,hjlt⟩
      · exact tail_bound 166 (by decide) (by omega) (by norm_num [price])
    · by_cases hsmall : p < 119
      · apply local_bound
        obtain ⟨j,hj⟩ := hd
        have hjlt : j < 8 := by omega
        have hr : p = 17*j-1 := by omega
        exact hr ▸ finite_17 ⟨j,hjlt⟩
      · exact tail_bound 119 (by decide) (by omega) (by norm_num [price])
    · by_cases hsmall : p < 229
      · apply local_bound
        obtain ⟨j,hj⟩ := hd
        have hjlt : j < 10 := by omega
        have hr : p = 23*j-1 := by omega
        exact hr ▸ finite_23 ⟨j,hjlt⟩
      · exact tail_bound 229 (by decide) (by omega) (by norm_num [price])
    · by_cases hsmall : p < 463
      · apply local_bound
        obtain ⟨j,hj⟩ := hd
        have hjlt : j < 16 := by omega
        have hr : p = 29*j-1 := by omega
        exact hr ▸ finite_29 ⟨j,hjlt⟩
      · exact tail_bound 463 (by decide) (by omega) (by norm_num [price])
    · by_cases hsmall : p < 856
      · apply local_bound
        obtain ⟨j,hj⟩ := hd
        have hjlt : j < 20 := by omega
        have hr : p = 43*j-1 := by omega
        exact hr ▸ finite_43 ⟨j,hjlt⟩
      · exact tail_bound 856 (by decide) (by omega) (by norm_num [price])
    · by_cases hsmall : p < 751
      · apply local_bound
        obtain ⟨j,hj⟩ := hd
        have hjlt : j < 16 := by omega
        have hr : p = 47*j-1 := by omega
        exact hr ▸ finite_47 ⟨j,hjlt⟩
      · exact tail_bound 751 (by decide) (by omega) (by norm_num [price])
    · by_cases hsmall : p < 999
      · apply local_bound
        obtain ⟨j,hj⟩ := hd
        have hjlt : j < 15 := by omega
        have hr : p = 67*j-1 := by omega
        exact hr ▸ finite_67 ⟨j,hjlt⟩
      · exact tail_bound 999 (by decide) (by omega) (by norm_num [price])
    · by_cases hsmall : p < 822
      · apply local_bound
        obtain ⟨j,hj⟩ := hd
        have hjlt : j < 8 := by omega
        have hr : p = 103*j-1 := by omega
        exact hr ▸ finite_103 ⟨j,hjlt⟩
      · exact tail_bound 822 (by decide) (by omega) (by norm_num [price])
    · by_cases hsmall : p < 996
      · apply local_bound
        obtain ⟨j,hj⟩ := hd
        have hjlt : j < 8 := by omega
        have hr : p = 127*j-1 := by omega
        exact hr ▸ finite_127 ⟨j,hjlt⟩
      · exact tail_bound 996 (by decide) (by omega) (by norm_num [price])
  dsimp [beta]
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hcp (by positivity)

theorem caps :
    beta 5 ≤ 1600001/1350000 ∧ beta 7 ≤ 4983/4000 ∧
    beta 11 ≤ 145457/135000 ∧ beta 17 ≤ 1 ∧
    beta 23 ≤ 9503/9375 ∧ beta 47 ≤ 1 ∧ beta 127 ≤ 10099/10000 := by
  have v (x m r : ℕ) (h : x=3^m*r) (hr : ¬3 ∣ r) : padicValNat 3 x = m := by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    subst x
    have hr0 : r ≠ 0 := fun e => hr (e ▸ dvd_zero _)
    rw [padicValNat.mul (pow_ne_zero _ (by decide)) hr0, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd hr, add_zero]
  norm_num [beta, price, v 6 1 2 (by decide) (by decide), v 8 0 8 (by decide) (by decide),
    v 12 1 4 (by decide) (by decide), v 18 2 2 (by decide) (by decide),
    v 24 1 8 (by decide) (by decide), v 48 1 16 (by decide) (by decide), v 128 0 128 (by decide) (by decide)]

end H1Force19

namespace E5Leaf19
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (mersenne_bound two_pow_of_no_odd_prime)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R3

/-- Bound the two sorts of terminal primes using their individual certified weights. -/
theorem leaf_product {L : Finset ℕ} {β : ℕ → ℚ}
    (hprime : ∀ q ∈ L, q.Prime ∧ q ≠ 2)
    (hleaf : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=3)
    (hex : ∀ q ∈ L, q ≠ 3 ∧ q ≠ 31)
    (hpos : ∀ q ∈ L, 0 < β q)
    (hB : ∀ q ∈ L, β q ≤ (((q:ℚ)+1)/((q:ℚ)-1))/(27/26)^padicValNat 3 (q+1))
    (h5 : β 5 ≤ 1600001/1350000) (h7 : β 7 ≤ 4983/4000)
    (h11 : β 11 ≤ 145457/135000) (h17 : β 17 ≤ 1)
    (h23 : β 23 ≤ 9503/9375) (h47 : β 47 ≤ 1) (h127 : β 127 ≤ 10099/10000) :
    (∏ q ∈ L, β q) ≤
      (4983/4000 * (10099/10000) * (2048/2047)) *
      (1600001/1350000 * (145457/135000) * (9503/9375)) := by
  classical
  let M := L.filter (fun q => ¬3 ∣ q+1)
  let Z := L.filter (fun q => 3 ∣ q+1)
  let W : ℕ → ℚ := fun q => if q=3 ∨ q=31 then 1 else max 1 (β q)
  have hm : (∏ q ∈ M, β q) ≤ 4983/4000 * (10099/10000) * (2048/2047) := by
    have h := mersenne_bound W M
      (fun q hq => (hprime q (mem_filter.mp hq).1).1)
      (fun q hq => two_pow_of_no_odd_prime (fun c hc hc2 hd =>
        (mem_filter.mp hq).2 (hleaf q (mem_filter.mp hq).1 c hc hc2 hd ▸ hd)))
      (by
        intro q hq
        obtain ⟨hqL,hn3⟩ := mem_filter.mp hq
        have hne := not_or.mpr (hex q hqL)
        have hq2 : (2:ℚ) ≤ q := by exact_mod_cast (hprime q hqL).1.two_le
        simp only [W,if_neg hne]
        refine ⟨lt_of_lt_of_le (by norm_num : (0:ℚ)<1) (le_max_left ..),max_le ?_ ?_⟩
        · apply (le_div_iff₀ (by linarith : (0:ℚ)<q-1)).mpr
          linarith
        · simpa [padicValNat.eq_zero_of_not_dvd hn3] using hB q hqL)
      (by simp [W])
    have hle : (∏ q ∈ M, β q) ≤ ∏ q ∈ M, W q := by
      apply Finset.prod_le_prod
      · exact fun q hq => (hpos q (mem_filter.mp hq).1).le
      · intro q hq
        simpa only [W,if_neg (not_or.mpr (hex q (mem_filter.mp hq).1))] using le_max_right 1 (β q)
    have h7' : max 1 (β 7) ≤ 4983/4000 := max_le (by norm_num) h7
    have h127' : max 1 (β 127) ≤ 10099/10000 := max_le (by norm_num) h127
    have hp127 : (0:ℚ) ≤ max 1 (β 127) := le_trans (by norm_num) (le_max_left ..)
    norm_num [W] at h
    exact hle.trans (h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul h7' h127' hp127 (by norm_num)) (by norm_num)))
  let A : Finset ℕ := {5,11,17,23,47}
  let V : ℕ → ℚ := fun q => max 1 (β q)
  have hz : (∏ q ∈ Z, β q) ≤ 1600001/1350000 * (145457/135000) * (9503/9375) := by
    have hl : (∏ q ∈ Z, β q) ≤ ∏ q ∈ Z, V q :=
      Finset.prod_le_prod (fun q hq => (hpos q (mem_filter.mp hq).1).le) (fun q _ => le_max_right ..)
    have ha : (∏ q ∈ Z, V q) ≤ ∏ q ∈ A, V q := by
      apply prod_le_active
      · exact fun q _ => le_trans (by norm_num : (0:ℚ) ≤ 1) (le_max_left ..)
      · intro q hq hnot
        obtain ⟨hqL,hqd⟩ := mem_filter.mp hq
        have hq53 : 53 ≤ q := by
          by_contra! hh
          exact hnot (leaf3_lt_53 (hprime q hqL).1 (hprime q hqL).2 hqd (hleaf q hqL) (by omega))
        apply max_le le_rfl
        exact (hB q hqL).trans (by
          simpa [show ((26:ℚ)+1)/26=27/26 by norm_num] using
            leaf3_tail_le_one (d:=26) (by decide) hq53 hqd)
      · exact fun q _ => le_max_left ..
    have h5' : V 5 ≤ 1600001/1350000 := max_le (by norm_num) h5
    have h11' : V 11 ≤ 145457/135000 := max_le (by norm_num) h11
    have h17' : V 17 ≤ 1 := max_le le_rfl h17
    have h23' : V 23 ≤ 9503/9375 := max_le (by norm_num) h23
    have h47' : V 47 ≤ 1 := max_le le_rfl h47
    have hv (q : ℕ) : 0 ≤ V q := le_trans (by norm_num : (0:ℚ) ≤ 1) (le_max_left ..)
    apply (hl.trans ha).trans
    simp [A]
    calc V 5 * (V 11 * (V 17 * (V 23 * V 47))) ≤
        1600001/1350000 * (145457/135000 * (1 * (9503/9375 * 1))) := by
          gcongr
      _ = _ := by ring
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => 3 ∣ q+1) β, mul_comm]
  exact mul_le_mul hm hz (Finset.prod_nonneg (fun q hq => (hpos q (mem_filter.mp hq).1).le)) (by norm_num)

end E5Leaf19

namespace E5Leaf19
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R3
open H1Force19 (beta beta_bounds beta_step caps)

theorem close {m : ℕ} {P F : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2^m+1)*(1+3^5)*(∏ p ∈ P, (p+1)) = 2^(m+1)*3^5*(∏ p ∈ P, p))
    (hm : 2^20 ≤ m) (hFP : F ⊆ P) (h31 : 31 ∈ F)
    (hFcl : ∀ q ∈ P \ F, ∀ c ∈ F, ¬c ∣ q+1)
    (hrem : (∑ p ∈ P \ F, padicValNat 3 (p+1)) ≤ 4)
    (hKK : ((((1+3^5)*(∏ p ∈ F, (p+1)) : ℕ) : ℚ) / ((3^5*(∏ p ∈ F, p) : ℕ) : ℚ)) ≤
      (244*32*62:ℚ)/(243*31*61)*(2097154/2097153))
    (h19 : 19 ∉ P) (h61 : 61 ∈ F)
    (h7 : ∀ p ∈ P, 7 ∣ p+1 → p=13) : False := by
  classical
  have hp' (p : ℕ) (hp : p ∈ P \ F) := hP p (mem_sdiff.mp hp).1
  have hf (p : ℕ) (hp : p ∈ F) := (hP p (hFP hp)).1
  have hk : 0 < 3^5 * ∏ p ∈ F, p := mul_pos (by positivity) (prod_pos fun p hp => (hf p hp).pos)
  obtain ⟨L, hLP, hterm, hmain⟩ := master_gen_t hp' (hK_strip3 hf) hk (strip_subset hFP E)
    (t := 27/26) (by norm_num) hrem beta (fun p hp => beta_bounds (hp' p hp).1 (hp' p hp).2)
    (by
      intro p hp c _ hd _ hdiff
      obtain ⟨hpP,hpF⟩ := mem_sdiff.mp hp
      exact beta_step (hP p hpP).1 (hP p hpP).2 (fun he => h19 (he ▸ hpP))
        (fun he => hpF (he ▸ h31)) (fun he => hpF (he ▸ h61)) (h7 p hpP) hd hdiff)
  have hL (q : ℕ) (hq : q ∈ L) := hp' q (hLP hq)
  have hleaf (q : ℕ) (hq : q ∈ L) (c : ℕ) (hc : c.Prime) (h2 : c ≠ 2) (hd : c ∣ q+1) : c=3 := by
    rcases mem_insert.mp (hterm q hq c hc h2 hd) with he | hcF
    · exact he
    · exact (hFcl q (hLP hq) c hcF hd).elim
  have hpos (q : ℕ) (hq : q ∈ L) : 0 < beta q :=
    lt_of_lt_of_le (div_pos (by positivity) (pow_pos (by norm_num) _))
      (beta_bounds (hL q hq).1 (hL q hq).2).1
  obtain ⟨c5,c7,c11,c17,c23,c47,c127⟩ := caps
  have hprod := leaf_product hL hleaf (fun q hq =>
    ⟨fun he => h3P (he ▸ (mem_sdiff.mp (hLP hq)).1),
     fun he => (mem_sdiff.mp (hLP hq)).2 (he ▸ h31)⟩) hpos
    (fun q hq => (beta_bounds (hL q hq).1 (hL q hq).2).2)
    c5 c7 c11 c17 c23 c47 c127
  let K : ℚ := (244*32*62)/(243*31*61)*(2097154/2097153)*(27/26)^4
  let R : ℚ := (4983/4000*(10099/10000)*(2048/2047)) *
    (1600001/1350000*(145457/135000)*(9503/9375))
  apply close_20 (KK:=K) (R:=R) hm _ (by norm_num [K]) (by norm_num [R]) (by norm_num [K,R])
  apply hmain.trans
  dsimp only [K,R]
  apply mul_le_mul _ hprod (Finset.prod_nonneg fun q hq => (hpos q hq).le) (by positivity)
  rw [← mul_assoc (1+1/(2:ℚ)^m) _ ((27/26)^4)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKK (by positivity)) (by positivity)

end E5Leaf19

/- Force 19 in the simple odd support when the dyadic exponent is divisible by 2^20. -/
namespace E5Support19

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R3

/-- With 13 present, it uses the unique copy of 7 available to a simple-prime successor. -/
theorem seven_supplier {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*(1+3^5)*(∏ p ∈ P, (p+1)) = 2^(m+1)*3^5*(∏ p ∈ P, p))
    (h13 : 13 ∈ P) : ∀ p ∈ P, 7 ∣ p+1 → p=13 := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^5 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  obtain ⟨_,_,hu,_,_,_,_,_⟩ := facts hP hK E
  exact fun p hp hd => hu 7 (by decide) (by decide) (by decide) p hp 13 h13 hd (by decide)

/-- The numerical contradiction needed after extracting a distinguished Fermat prime. -/
abbrev LeafBound : Prop := ∀ {m : ℕ} {P F : Finset ℕ},
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 3 ∉ P →
    (2^m+1)*(1+3^5)*(∏ p ∈ P, (p+1)) = 2^(m+1)*3^5*(∏ p ∈ P, p) →
    2^20 ≤ m → F ⊆ P → 31 ∈ F →
    (∀ q ∈ P \ F, ∀ c ∈ F, ¬c ∣ q+1) →
    (∑ p ∈ P \ F, padicValNat 3 (p+1)) ≤ 4 →
    ((((1+3^5)*(∏ p ∈ F, (p+1)) : ℕ) : ℚ) / ((3^5*(∏ p ∈ F, p) : ℕ) : ℚ)) ≤
      (244*32*62:ℚ)/(243*31*61)*(2097154/2097153) →
    19 ∉ P → 61 ∈ F → (∀ p ∈ P, 7 ∣ p+1 → p=13) → False

/-- At every Fermat level at least 20 the merged support dichotomy forces 13 if 19 is absent. -/
theorem family_from_contradiction (close : LeafBound) {n k : ℕ} (hk : 20 ≤ k)
    (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (he : n.factorization 3 = 5)
    (hmod : padicValNat 2 n % 2^(k+1) = 2^k) : 19 ∣ n := by
  by_contra h19
  have hn0 : n ≠ 0 := h.2.ne'
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hs : ¬2 ≤ n.factorization r := fun ht =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr ht⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  obtain ⟨hP,E⟩ := kernel_balance_one h h3pf (by decide) simple
  set P := (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({3} : Finset ℕ))
  have h3P : 3 ∉ P := by simp [P]
  have hfa : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  rw [he, hfa] at E
  have hm20 : 2^20 ≤ padicValNat 2 n := by
    calc 2^20 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
         _ = padicValNat 2 n % 2^(k+1) := hmod.symm
         _ ≤ padicValNat 2 n := Nat.mod_le _ _
  obtain ⟨qF, _, hqbig, _, _, hFP, hFcl, hrem, hKK⟩ :=
    forced_e5 hP h3P E hk hmod
  have h19P : 19 ∉ P := fun hm =>
    h19 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hm).1))
  have hlevel : 2^20 ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hqgt : 11 < qF := by omega
  let F : Finset ℕ := {31,61,qF}
  have h5F : 5 ∉ F := by simp [F]; omega
  have h7F : 7 ∉ F := by simp [F]; omega
  have h11F : 11 ∉ F := by simp [F]; omega
  obtain ⟨_,_,hpair⟩ := e5_forced_primes hP h3P E hm20 hFP (by simp) h5F h7F h11F
    hFcl hrem hKK
  have h13 : 13 ∈ P := by
    rcases hpair with ⟨_,h13'⟩ | ⟨_,h19'⟩ | ⟨h13',_⟩
    · exact h13'
    · exact (h19P h19').elim
    · exact h13'
  exact close hP h3P E hm20 hFP (by simp) hFcl hrem hKK h19P (by simp)
    (seven_supplier hP E h13)

theorem binary_level {m : ℕ} (hm : 0 < m) (hd : 2^20 ∣ m) :
    ∃ k : ℕ, 20 ≤ k ∧ m % 2^(k+1) = 2^k := by
  let k := m.factorization 2
  refine ⟨k, (Nat.prime_two.pow_dvd_iff_le_factorization hm.ne').mp hd, ?_⟩
  have hnd := Nat.not_dvd_ordCompl Nat.prime_two hm.ne'
  have ho : (ordCompl[2] m) % 2 = 1 := by omega
  calc m % 2^(k+1) = (2^k * ordCompl[2] m) % (2^k*2) :=
         congrArg₂ Nat.mod (Nat.ordProj_mul_ordCompl_eq_self m 2).symm (pow_succ _ _)
       _ = 2^k * ((ordCompl[2] m) % 2) := by rw [Nat.mul_mod_mul_left]
       _ = 2^k := by rw [ho, mul_one]

theorem divisibility_from_contradiction (close : LeafBound) {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (he : n.factorization 3 = 5)
    (hd : 2^20 ∣ padicValNat 2 n) : 19 ∣ n := by
  have hm : 0 < padicValNat 2 n := one_le_padicValNat_of_dvd h.2.ne' (two_dvd_of_isUnitaryPerfect h)
  obtain ⟨k,hk,hmod⟩ := binary_level hm hd
  exact family_from_contradiction close hk h hiff he hmod

end E5Support19

theorem E5Support19.forced_nineteen {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (he : n.factorization 3=5)
    (hd : 2^20 ∣ padicValNat 2 n) : 19 ∣ n :=
  E5Support19.divisibility_from_contradiction E5Leaf19.close h hiff he hd

namespace E5SmallSources
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R3

/-- If the dyadic exponent is a multiple of 2^20, and 11 and 13 both divide
a unitary perfect number whose only repeated odd prime is 3 at exponent five,
then either 17 or 23 divides that number. -/
theorem forced_seventeen_or_twentythree {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (he : n.factorization 3 = 5)
    (hd : 2^20 ∣ padicValNat 2 n) (h11 : 11 ∣ n) (h13 : 13 ∣ n) : 17 ∣ n ∨ 23 ∣ n := by
  have hm : 0 < padicValNat 2 n := one_le_padicValNat_of_dvd h.2.ne' (two_dvd_of_isUnitaryPerfect h)
  obtain ⟨k,hk,hmod⟩ := E5Support19.binary_level hm hd
  have hn0 := h.2.ne'
  have simple (r : ℕ) (hr : r ∈ n.primeFactors) (hr2 : r ≠ 2) (hr3 : r ≠ 3) :
      n.factorization r = 1 := by
    have hp := Nat.prime_of_mem_primeFactors hr
    have hlo := hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬2 ≤ n.factorization r := fun ht =>
      hr3 ((hiff r).mp ⟨hp,hr2,(hp.pow_dvd_iff_le_factorization hn0).mpr ht⟩)
    omega
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three,Nat.dvd_of_factorization_pos (by omega),hn0⟩
  obtain ⟨hP,E⟩ := kernel_balance_one h h3 (by decide) simple
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({3} : Finset ℕ))
  change ∀ p ∈ P, p.Prime ∧ p≠2 at hP
  rw [he,Nat.factorization_def n Nat.prime_two] at E
  have h3P : 3 ∉ P := by simp [P]
  have hm20 : 2^20 ≤ padicValNat 2 n := Nat.le_of_dvd hm hd
  obtain ⟨q,_,hq,_,_,hFP,hcl,hrem,hKK⟩ := forced_e5 hP h3P E hk hmod
  let F : Finset ℕ := {31,61,q}
  have hpow : 2^20 ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have n5 : 5 ∉ F := by simp [F]; omega
  have n7 : 7 ∉ F := by simp [F]; omega
  have n11 : 11 ∉ F := by simp [F]; omega
  have n47 : 47 ∉ F := by simp [F]; omega
  obtain ⟨h5P,_,_⟩ := e5_forced_primes hP h3P E hm20 hFP (by simp) n5 n7 n11 hcl hrem hKK
  have inP (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hpn : p ∣ n) : p ∈ P :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨hp2,Nat.mem_primeFactors.mpr ⟨hp,hpn,hn0⟩⟩,
      notMem_singleton.mpr hp3⟩
  have divN {p : ℕ} (hp : p ∈ P) : p ∣ n :=
    Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp hp).1)
  have h19 := inP 19 (by decide) (by decide) (by decide) (E5Support19.forced_nineteen h hiff he hd)
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^5 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨_,_,hu,_,_,_,_,_⟩ := facts hP hK E
  have supp5 (p : ℕ) (hp : p ∈ P) (hd5 : 5 ∣ p+1) : p=19 :=
    hu 5 (by decide) (by decide) (by decide) p hp 19 h19 hd5 (by decide)
  apply Or.imp divN divN
  exact either_seventeen_or_twentythree hP h3P E hm20 hFP (by simp) (by simp) hcl hrem hKK
    (mem_sdiff.mpr ⟨h5P,n5⟩) (mem_sdiff.mpr ⟨inP 11 (by decide) (by decide) (by decide) h11,n11⟩)
    n47 (E5Support19.seven_supplier hP E (inP 13 (by decide) (by decide) (by decide) h13)) supp5

end E5SmallSources

namespace E5Certificate

def cost (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

def price (p : ℕ) : ℚ :=
  if p = 5 then (32943 / 25000 : ℚ) else
  if p = 7 then (28889 / 25000 : ℚ) else
  if p = 11 then (112001 / 100000 : ℚ) else
  if p = 17 then (107693 / 100000 : ℚ) else
  if p = 19 then (10981 / 10000 : ℚ) else
  if p = 23 then (104919 / 100000 : ℚ) else
  if p = 37 then (104319 / 100000 : ℚ) else
  if p = 43 then (102667 / 100000 : ℚ) else
  if p = 47 then (128 / 125 : ℚ) else
  if p = 67 then (10171 / 10000 : ℚ) else
  if p = 73 then (101573 / 100000 : ℚ) else
  cost p

def beta (p : ℕ) : ℚ := price p / (27 / 26 : ℚ) ^ padicValNat 3 (p + 1)

def default (p : ℕ) : ℚ := cost p / (27 / 26 : ℚ) ^ padicValNat 3 (p + 1)

private def special : Finset ℕ := {5, 7, 11, 17, 19, 23, 37, 43, 47, 67, 73}

private lemma ordinary {c : ℕ} (h : c ∉ special) : price c = cost c := by
  simp [special, not_or] at h
  simp [price, h]

theorem beta_bounds {p : ℕ} (hp : p.Prime) (_hp2 : p ≠ 2) :
    (1 + 1 / (p : ℚ)) / (27 / 26 : ℚ)^padicValNat 3 (p + 1) ≤ beta p ∧
      beta p ≤ (((p : ℚ) + 1) / ((p : ℚ) - 1)) / (27 / 26 : ℚ)^padicValNat 3 (p + 1) := by
  have H : 1 + 1/(p : ℚ) ≤ price p ∧ price p ≤ cost p := by
    by_cases h : p ∈ special
    · simp [special] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [price, cost]
    · rw [ordinary h]
      refine ⟨?_, le_rfl⟩
      have h0 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
      dsimp [cost]
      apply (le_div_iff₀ (by linarith : (0:ℚ) < p - 1)).2
      field_simp
      linarith
  exact ⟨div_le_div_of_nonneg_right H.1 (by positivity), div_le_div_of_nonneg_right H.2 (by positivity)⟩

private def units (x : ℕ) : ℕ :=
  if 9 ∣ x then 2 else if 3 ∣ x then 1 else 0

private lemma units_le (x : ℕ) (hx : 0 < x) : units x ≤ padicValNat 3 x := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  unfold units
  split_ifs with h9 h3
  · exact (padicValNat_dvd_iff_le hx.ne').mp h9
  · exact (padicValNat_dvd_iff_le hx.ne').mp (show 3^1 ∣ x by simpa using h3)
  · exact Nat.zero_le _

private def finiteCheck (c p : ℕ) : Prop :=
  (c ∣ p+1 ∧ p ≠ 2 ∧ p ≠ 13 ∧ p ≠ 31 ∧ p ≠ 61 ∧ ¬49 ∣ p+1 ∧
    (¬5 ∣ p+1 ∨ p=19) ∧ p.Prime) →
    (1+1/(c:ℚ)) * (price p / (27/26:ℚ)^units (p+1)) ≤ price c

private instance (c p : ℕ) : Decidable (finiteCheck c p) := by
  unfold finiteCheck
  infer_instance

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_5 : ∀ i : Fin 5, finiteCheck 5 (5*i.val-1) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_7 : ∀ i : Fin 26, finiteCheck 7 (7*i.val-1) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_11 : ∀ i : Fin 7, finiteCheck 11 (11*i.val-1) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_17 : ∀ i : Fin 7, finiteCheck 17 (17*i.val-1) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_19 : ∀ i : Fin 3, finiteCheck 19 (19*i.val-1) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_23 : ∀ i : Fin 16, finiteCheck 23 (23*i.val-1) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_37 : ∀ i : Fin 4, finiteCheck 37 (37*i.val-1) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_43 : ∀ i : Fin 14, finiteCheck 43 (43*i.val-1) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_47 : ∀ i : Fin 16, finiteCheck 47 (47*i.val-1) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_67 : ∀ i : Fin 14, finiteCheck 67 (67*i.val-1) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_73 : ∀ i : Fin 14, finiteCheck 73 (73*i.val-1) := by decide +kernel

theorem beta_step {p c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h13 : p ≠ 13) (h31 : p ≠ 31) (h61 : p ≠ 61) (h49 : ¬49 ∣ p + 1)
    (h5 : 5 ∣ p + 1 → p = 19) (hd : c ∣ p + 1) (hn : beta c ≠ default c) :
    ((1+1/(c:ℚ))/(27/26:ℚ)^padicValNat 3 (c+1)) * beta p ≤ beta c := by
  have hs : c ∈ special := by
    by_contra hn'
    exact hn (by simp [beta, default, ordinary hn'])
  have local_bound (check : finiteCheck c p) : (1+1/(c:ℚ)) * beta p ≤ price c := by
    have hpre := check ⟨hd, hp2, h13, h31, h61, h49, or_iff_not_imp_left.mpr (by simpa using h5), hp⟩
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hpre
    have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 27/26) (units_le (p+1) (by omega))
    have hprice : 0 ≤ price p := by
      by_cases h : p ∈ special
      · simp [special] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [price]
      · have hh : (1:ℚ) < p := by exact_mod_cast hp.one_lt
        rw [ordinary h]
        exact div_nonneg (by positivity) (by linarith)
    exact div_le_div_of_nonneg_left hprice (by positivity) hpow
  have tail_bound (N : ℕ) (hN : 1 < N) (hsmall : N ≤ p)
      (hcap : (1+1/(c:ℚ))*(((N:ℚ)+1)/(N-1)) ≤ price c) : (1+1/(c:ℚ)) * beta p ≤ price c := by
    have hNq : (1:ℚ) < N := by exact_mod_cast hN
    have hNp : (N:ℚ) ≤ p := by exact_mod_cast hsmall
    have hpos : 0 ≤ ((p:ℚ)+1)/((p:ℚ)-1) := div_nonneg (by positivity) (by linarith)
    refine (mul_le_mul_of_nonneg_left ((beta_bounds hp hp2).2.trans
      ((div_le_self hpos (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 27/26))).trans ?_)) (by positivity)).trans hcap
    apply (div_le_div_iff₀ (by linarith : (0:ℚ)<p-1) (by linarith : (0:ℚ)<N-1)).2
    nlinarith
  have hcp : (1+1/(c:ℚ))*beta p ≤ price c := by
    simp [special] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · by_cases hsmall : p < 22
      · apply local_bound
        obtain ⟨j,hj⟩ := hd
        have hjlt : j < 5 := by omega
        have hr : p = 5*j-1 := by omega
        exact hr ▸ finite_5 ⟨j,hjlt⟩
      · exact tail_bound 22 (by decide) (by omega) (by norm_num [price])
    · by_cases hsmall : p < 181
      · apply local_bound
        obtain ⟨j,hj⟩ := hd
        have hjlt : j < 26 := by omega
        have hr : p = 7*j-1 := by omega
        exact hr ▸ finite_7 ⟨j,hjlt⟩
      · exact tail_bound 181 (by decide) (by omega) (by norm_num [price])
    · by_cases hsmall : p < 76
      · apply local_bound
        obtain ⟨j,hj⟩ := hd
        have hjlt : j < 7 := by omega
        have hr : p = 11*j-1 := by omega
        exact hr ▸ finite_11 ⟨j,hjlt⟩
      · exact tail_bound 76 (by decide) (by omega) (by norm_num [price])
    · by_cases hsmall : p < 118
      · apply local_bound
        obtain ⟨j,hj⟩ := hd
        have hjlt : j < 7 := by omega
        have hr : p = 17*j-1 := by omega
        exact hr ▸ finite_17 ⟨j,hjlt⟩
      · exact tail_bound 118 (by decide) (by omega) (by norm_num [price])
    · by_cases hsmall : p < 48
      · apply local_bound
        obtain ⟨j,hj⟩ := hd
        have hjlt : j < 3 := by omega
        have hr : p = 19*j-1 := by omega
        exact hr ▸ finite_19 ⟨j,hjlt⟩
      · exact tail_bound 48 (by decide) (by omega) (by norm_num [price])
    · by_cases hsmall : p < 367
      · apply local_bound
        obtain ⟨j,hj⟩ := hd
        have hjlt : j < 16 := by omega
        have hr : p = 23*j-1 := by omega
        exact hr ▸ finite_23 ⟨j,hjlt⟩
      · exact tail_bound 367 (by decide) (by omega) (by norm_num [price])
    · by_cases hsmall : p < 129
      · apply local_bound
        obtain ⟨j,hj⟩ := hd
        have hjlt : j < 4 := by omega
        have hr : p = 37*j-1 := by omega
        exact hr ▸ finite_37 ⟨j,hjlt⟩
      · exact tail_bound 129 (by decide) (by omega) (by norm_num [price])
    · by_cases hsmall : p < 601
      · apply local_bound
        obtain ⟨j,hj⟩ := hd
        have hjlt : j < 14 := by omega
        have hr : p = 43*j-1 := by omega
        exact hr ▸ finite_43 ⟨j,hjlt⟩
      · exact tail_bound 601 (by decide) (by omega) (by norm_num [price])
    · by_cases hsmall : p < 751
      · apply local_bound
        obtain ⟨j,hj⟩ := hd
        have hjlt : j < 16 := by omega
        have hr : p = 47*j-1 := by omega
        exact hr ▸ finite_47 ⟨j,hjlt⟩
      · exact tail_bound 751 (by decide) (by omega) (by norm_num [price])
    · by_cases hsmall : p < 935
      · apply local_bound
        obtain ⟨j,hj⟩ := hd
        have hjlt : j < 14 := by omega
        have hr : p = 67*j-1 := by omega
        exact hr ▸ finite_67 ⟨j,hjlt⟩
      · exact tail_bound 935 (by decide) (by omega) (by norm_num [price])
    · by_cases hsmall : p < 1000
      · apply local_bound
        obtain ⟨j,hj⟩ := hd
        have hjlt : j < 14 := by omega
        have hr : p = 73*j-1 := by omega
        exact hr ▸ finite_73 ⟨j,hjlt⟩
      · exact tail_bound 1000 (by decide) (by omega) (by norm_num [price])
  dsimp [beta]
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hcp (by positivity)

theorem caps :
    beta 5 ≤ 142753/112500 ∧ beta 7 ≤ 28889/25000 ∧
    beta 11 ≤ 1456013/1350000 ∧ beta 17 ≤ 1 ∧
    beta 23 ≤ 454649/450000 ∧ beta 47 ≤ 1 := by
  have v (x m r : ℕ) (h : x=3^m*r) (hr : ¬3 ∣ r) : padicValNat 3 x = m := by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    subst x
    have hr0 : r ≠ 0 := fun e => hr (e ▸ dvd_zero _)
    rw [padicValNat.mul (pow_ne_zero _ (by decide)) hr0, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd hr, add_zero]
  norm_num [beta, price, v 6 1 2 (by decide) (by decide), v 8 0 8 (by decide) (by decide),
    v 12 1 4 (by decide) (by decide), v 18 2 2 (by decide) (by decide),
    v 24 1 8 (by decide) (by decide), v 48 1 16 (by decide) (by decide)]

end E5Certificate

namespace E5Leaf
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (mersenne_bound two_pow_of_no_odd_prime)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R3

/-- Bound the two sorts of terminal primes using their individual certified weights. -/
theorem leaf_product {L : Finset ℕ} {β : ℕ → ℚ}
    (hprime : ∀ q ∈ L, q.Prime ∧ q ≠ 2)
    (hleaf : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=3)
    (hex : ∀ q ∈ L, q ≠ 3 ∧ q ≠ 31)
    (hpos : ∀ q ∈ L, 0 < β q)
    (hB : ∀ q ∈ L, β q ≤ (((q:ℚ)+1)/((q:ℚ)-1))/(27/26)^padicValNat 3 (q+1))
    (h5 : β 5 ≤ 142753/112500) (h7 : β 7 ≤ 28889/25000)
    (h11 : β 11 ≤ 1456013/1350000) (h17 : β 17 ≤ 1)
    (h23 : β 23 ≤ 454649/450000) (h47 : β 47 ≤ 1) (h127 : β 127 ≤ 64/63) :
    (∏ q ∈ L, β q) ≤
      (28889/25000 * (64/63) * (2048/2047)) *
      (142753/112500 * (1456013/1350000) * (454649/450000)) := by
  classical
  let M := L.filter (fun q => ¬3 ∣ q+1)
  let Z := L.filter (fun q => 3 ∣ q+1)
  let W : ℕ → ℚ := fun q => if q=3 ∨ q=31 then 1 else max 1 (β q)
  have hm : (∏ q ∈ M, β q) ≤ 28889/25000 * (64/63) * (2048/2047) := by
    have h := mersenne_bound W M
      (fun q hq => (hprime q (mem_filter.mp hq).1).1)
      (fun q hq => two_pow_of_no_odd_prime (fun c hc hc2 hd =>
        (mem_filter.mp hq).2 (hleaf q (mem_filter.mp hq).1 c hc hc2 hd ▸ hd)))
      (by
        intro q hq
        obtain ⟨hqL,hn3⟩ := mem_filter.mp hq
        have hne := not_or.mpr (hex q hqL)
        have hq2 : (2:ℚ) ≤ q := by exact_mod_cast (hprime q hqL).1.two_le
        simp only [W,if_neg hne]
        refine ⟨lt_of_lt_of_le (by norm_num : (0:ℚ)<1) (le_max_left ..),max_le ?_ ?_⟩
        · apply (le_div_iff₀ (by linarith : (0:ℚ)<q-1)).mpr
          linarith
        · simpa [padicValNat.eq_zero_of_not_dvd hn3] using hB q hqL)
      (by simp [W])
    have hle : (∏ q ∈ M, β q) ≤ ∏ q ∈ M, W q := by
      apply Finset.prod_le_prod
      · exact fun q hq => (hpos q (mem_filter.mp hq).1).le
      · intro q hq
        simpa only [W,if_neg (not_or.mpr (hex q (mem_filter.mp hq).1))] using le_max_right 1 (β q)
    have h7' : max 1 (β 7) ≤ 28889/25000 := max_le (by norm_num) h7
    have h127' : max 1 (β 127) ≤ 64/63 := max_le (by norm_num) h127
    have hp127 : (0:ℚ) ≤ max 1 (β 127) := le_trans (by norm_num) (le_max_left ..)
    norm_num [W] at h
    exact hle.trans (h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul h7' h127' hp127 (by norm_num)) (by norm_num)))
  let A : Finset ℕ := {5,11,17,23,47}
  let V : ℕ → ℚ := fun q => max 1 (β q)
  have hz : (∏ q ∈ Z, β q) ≤ 142753/112500 * (1456013/1350000) * (454649/450000) := by
    have hl : (∏ q ∈ Z, β q) ≤ ∏ q ∈ Z, V q :=
      Finset.prod_le_prod (fun q hq => (hpos q (mem_filter.mp hq).1).le) (fun q _ => le_max_right ..)
    have ha : (∏ q ∈ Z, V q) ≤ ∏ q ∈ A, V q := by
      apply prod_le_active
      · exact fun q _ => le_trans (by norm_num : (0:ℚ) ≤ 1) (le_max_left ..)
      · intro q hq hnot
        obtain ⟨hqL,hqd⟩ := mem_filter.mp hq
        have hq53 : 53 ≤ q := by
          by_contra! hh
          exact hnot (leaf3_lt_53 (hprime q hqL).1 (hprime q hqL).2 hqd (hleaf q hqL) (by omega))
        apply max_le le_rfl
        exact (hB q hqL).trans (by
          simpa [show ((26:ℚ)+1)/26=27/26 by norm_num] using
            leaf3_tail_le_one (d:=26) (by decide) hq53 hqd)
      · exact fun q _ => le_max_left ..
    have h5' : V 5 ≤ 142753/112500 := max_le (by norm_num) h5
    have h11' : V 11 ≤ 1456013/1350000 := max_le (by norm_num) h11
    have h17' : V 17 ≤ 1 := max_le le_rfl h17
    have h23' : V 23 ≤ 454649/450000 := max_le (by norm_num) h23
    have h47' : V 47 ≤ 1 := max_le le_rfl h47
    have hv (q : ℕ) : 0 ≤ V q := le_trans (by norm_num : (0:ℚ) ≤ 1) (le_max_left ..)
    apply (hl.trans ha).trans
    simp [A]
    calc V 5 * (V 11 * (V 17 * (V 23 * V 47))) ≤
        142753/112500 * (1456013/1350000 * (1 * (454649/450000 * 1))) := by
          gcongr
      _ = _ := by ring
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => 3 ∣ q+1) β, mul_comm]
  exact mul_le_mul hm hz (Finset.prod_nonneg (fun q hq => (hpos q (mem_filter.mp hq).1).le)) (by norm_num)

end E5Leaf

namespace E5Leaf
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R3
open E5Certificate (beta beta_bounds beta_step caps)

theorem close {m : ℕ} {P F : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2^m+1)*(1+3^5)*(∏ p ∈ P, (p+1)) = 2^(m+1)*3^5*(∏ p ∈ P, p))
    (hm : 2^20 ≤ m) (hFP : F ⊆ P) (h31 : 31 ∈ F)
    (hFcl : ∀ q ∈ P \ F, ∀ c ∈ F, ¬c ∣ q+1)
    (hrem : (∑ p ∈ P \ F, padicValNat 3 (p+1)) ≤ 4)
    (hKK : ((((1+3^5)*(∏ p ∈ F, (p+1)) : ℕ) : ℚ) / ((3^5*(∏ p ∈ F, p) : ℕ) : ℚ)) ≤
      (244*32*62:ℚ)/(243*31*61)*(2097154/2097153))
    (h13 : 13 ∉ P) (h61 : 61 ∈ F) (h49 : ∀ p ∈ P, ¬49 ∣ p+1)
    (h5 : ∀ p ∈ P, 5 ∣ p+1 → p=19) : False := by
  classical
  have hp' (p : ℕ) (hp : p ∈ P \ F) := hP p (mem_sdiff.mp hp).1
  have hf (p : ℕ) (hp : p ∈ F) := (hP p (hFP hp)).1
  have hk : 0 < 3^5 * ∏ p ∈ F, p := mul_pos (by positivity) (prod_pos fun p hp => (hf p hp).pos)
  obtain ⟨L, hLP, hterm, hmain⟩ := master_gen_t hp' (hK_strip3 hf) hk (strip_subset hFP E)
    (t := 27/26) (by norm_num) hrem beta (fun p hp => beta_bounds (hp' p hp).1 (hp' p hp).2)
    (by
      intro p hp c _ hd _ hdiff
      obtain ⟨hpP,hpF⟩ := mem_sdiff.mp hp
      exact beta_step (hP p hpP).1 (hP p hpP).2 (fun he => h13 (he ▸ hpP))
        (fun he => hpF (he ▸ h31)) (fun he => hpF (he ▸ h61)) (h49 p hpP) (h5 p hpP) hd hdiff)
  have hL (q : ℕ) (hq : q ∈ L) := hp' q (hLP hq)
  have hleaf (q : ℕ) (hq : q ∈ L) (c : ℕ) (hc : c.Prime) (h2 : c ≠ 2) (hd : c ∣ q+1) : c=3 := by
    rcases mem_insert.mp (hterm q hq c hc h2 hd) with he | hcF
    · exact he
    · exact (hFcl q (hLP hq) c hcF hd).elim
  have hpos (q : ℕ) (hq : q ∈ L) : 0 < beta q :=
    lt_of_lt_of_le (div_pos (by positivity) (pow_pos (by norm_num) _))
      (beta_bounds (hL q hq).1 (hL q hq).2).1
  obtain ⟨c5,c7,c11,c17,c23,c47⟩ := caps
  have c127 : beta 127 ≤ 64/63 := by
    have hh := (beta_bounds (p:=127) (by decide) (by decide)).2
    have hv : padicValNat 3 128 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
    norm_num [hv] at hh ⊢
    exact hh
  have hprod := leaf_product hL hleaf (fun q hq =>
    ⟨fun he => h3P (he ▸ (mem_sdiff.mp (hLP hq)).1),
     fun he => (mem_sdiff.mp (hLP hq)).2 (he ▸ h31)⟩) hpos
    (fun q hq => (beta_bounds (hL q hq).1 (hL q hq).2).2)
    c5 c7 c11 c17 c23 c47 c127
  let K : ℚ := (244*32*62)/(243*31*61)*(2097154/2097153)*(27/26)^4
  let R : ℚ := (28889/25000*(64/63)*(2048/2047)) *
    (142753/112500*(1456013/1350000)*(454649/450000))
  apply close_20 (KK:=K) (R:=R) hm _ (by norm_num [K]) (by norm_num [R]) (by norm_num [K,R])
  apply hmain.trans
  dsimp only [K,R]
  apply mul_le_mul _ hprod (Finset.prod_nonneg fun q hq => (hpos q hq).le) (by positivity)
  rw [← mul_assoc (1+1/(2:ℚ)^m) _ ((27/26)^4)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKK (by positivity)) (by positivity)

end E5Leaf

/- Force 13 in the simple odd support when the dyadic exponent is divisible by 2^20. -/
namespace E5Support

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R3

/-- The exponent-one facts from the merged ancestor, specialized to 7 and to the supplier of 5. -/
theorem shift_restrictions {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*(1+3^5)*(∏ p ∈ P, (p+1)) = 2^(m+1)*3^5*(∏ p ∈ P, p))
    (h19 : 19 ∈ P) :
    (∀ p ∈ P, ¬49 ∣ p+1) ∧ (∀ p ∈ P, 5 ∣ p+1 → p=19) := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^5 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  obtain ⟨_,_,hu,_,_,hsq,_,_⟩ := facts hP hK E
  exact ⟨hsq 7 (by decide) (by decide) (by decide), fun p hp hd =>
    hu 5 (by decide) (by decide) (by decide) p hp 19 h19 hd (by decide)⟩

/-- The numerical contradiction needed after extracting a distinguished Fermat prime. -/
abbrev LeafBound : Prop := ∀ {m : ℕ} {P F : Finset ℕ},
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 3 ∉ P →
    (2^m+1)*(1+3^5)*(∏ p ∈ P, (p+1)) = 2^(m+1)*3^5*(∏ p ∈ P, p) →
    2^20 ≤ m → F ⊆ P → 31 ∈ F →
    (∀ q ∈ P \ F, ∀ c ∈ F, ¬c ∣ q+1) →
    (∑ p ∈ P \ F, padicValNat 3 (p+1)) ≤ 4 →
    ((((1+3^5)*(∏ p ∈ F, (p+1)) : ℕ) : ℚ) / ((3^5*(∏ p ∈ F, p) : ℕ) : ℚ)) ≤
      (244*32*62:ℚ)/(243*31*61)*(2097154/2097153) →
    13 ∉ P → 61 ∈ F → (∀ p ∈ P, ¬49 ∣ p+1) → (∀ p ∈ P, 5 ∣ p+1 → p=19) → False

/-- At every Fermat level at least 20 the merged support dichotomy forces 19 if 13 is absent. -/
theorem family_from_contradiction (close : LeafBound) {n k : ℕ} (hk : 20 ≤ k)
    (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (he : n.factorization 3 = 5)
    (hmod : padicValNat 2 n % 2^(k+1) = 2^k) : 13 ∣ n := by
  by_contra h13
  have hn0 : n ≠ 0 := h.2.ne'
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hs : ¬2 ≤ n.factorization r := fun ht =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr ht⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  obtain ⟨hP,E⟩ := kernel_balance_one h h3pf (by decide) simple
  set P := (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({3} : Finset ℕ))
  have h3P : 3 ∉ P := by simp [P]
  have hfa : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  rw [he, hfa] at E
  have hm20 : 2^20 ≤ padicValNat 2 n := by
    calc 2^20 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
         _ = padicValNat 2 n % 2^(k+1) := hmod.symm
         _ ≤ padicValNat 2 n := Nat.mod_le _ _
  obtain ⟨qF, _, hqbig, _, _, hFP, hFcl, hrem, hKK⟩ :=
    forced_e5 hP h3P E hk hmod
  have h13P : 13 ∉ P := fun h13mem =>
    h13 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp h13mem).1))
  have hlevel : 2^20 ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hqgt : 11 < qF := by omega
  let F : Finset ℕ := {31,61,qF}
  have h5F : 5 ∉ F := by simp [F]; omega
  have h7F : 7 ∉ F := by simp [F]; omega
  have h11F : 11 ∉ F := by simp [F]; omega
  obtain ⟨_,_,hpair⟩ := e5_forced_primes hP h3P E hm20 hFP (by simp) h5F h7F h11F
    hFcl hrem hKK
  have h19 : 19 ∈ P := by
    rcases hpair with ⟨_,h13'⟩ | ⟨_,h19'⟩ | ⟨h13',_⟩
    · exact (h13P h13').elim
    · exact h19'
    · exact (h13P h13').elim
  obtain ⟨h49,h5⟩ := shift_restrictions hP E h19
  exact close hP h3P E hm20 hFP (by simp) hFcl hrem hKK h13P (by simp) h49 h5

theorem binary_level {m : ℕ} (hm : 0 < m) (hd : 2^20 ∣ m) :
    ∃ k : ℕ, 20 ≤ k ∧ m % 2^(k+1) = 2^k := by
  let k := m.factorization 2
  refine ⟨k, (Nat.prime_two.pow_dvd_iff_le_factorization hm.ne').mp hd, ?_⟩
  have hnd := Nat.not_dvd_ordCompl Nat.prime_two hm.ne'
  have ho : (ordCompl[2] m) % 2 = 1 := by omega
  calc m % 2^(k+1) = (2^k * ordCompl[2] m) % (2^k*2) :=
         congrArg₂ Nat.mod (Nat.ordProj_mul_ordCompl_eq_self m 2).symm (pow_succ _ _)
       _ = 2^k * ((ordCompl[2] m) % 2) := by rw [Nat.mul_mod_mul_left]
       _ = 2^k := by rw [ho, mul_one]

theorem divisibility_from_contradiction (close : LeafBound) {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (he : n.factorization 3 = 5)
    (hd : 2^20 ∣ padicValNat 2 n) : 13 ∣ n := by
  have hm : 0 < padicValNat 2 n := one_le_padicValNat_of_dvd h.2.ne' (two_dvd_of_isUnitaryPerfect h)
  obtain ⟨k,hk,hmod⟩ := binary_level hm hd
  exact family_from_contradiction close hk h hiff he hmod

theorem h2_from_contradiction (close : LeafBound) : H2 := by
  exact ⟨0, fun n h hiff he hmod h13 _ _ =>
    (h13 (family_from_contradiction close (k := 24) (by decide) h hiff he hmod)).elim⟩

end E5Support

theorem E5Support.forced_thirteen {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (he : n.factorization 3 = 5) (hd : 2^20 ∣ padicValNat 2 n) : 13 ∣ n := E5Support.divisibility_from_contradiction E5Leaf.close h hiff he hd

namespace OMA.FermatSupport

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (budget_kernel3)

def abund (P : Finset ℕ) : ℚ := ∏ p ∈ P, (1 + 1 / (p : ℚ))

structure Bounds (Q : Finset ℕ) : Prop where
  prime : ∀ p ∈ Q, p.Prime ∧ p ≠ 2
  closed : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ Q, c ∣ p + 1 → c ∈ Q
  unique : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ Q, ∀ p' ∈ Q, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  square : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ Q, ¬ c * c ∣ p + 1
  no61 : ∀ p ∈ Q, ¬ 61 ∣ p + 1
  budget : ¬ 3 ^ 5 ∣ ∏ p ∈ Q, (p + 1)
  upper : (244 / 243) * abund Q < 2
  lower : 2 ≤ (1 + 1 / (2 : ℚ) ^ 20) * (244 / 243) * abund Q

private lemma balance_abund {P : Finset ℕ} {m : ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * 244 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 243 * ∏ p ∈ P, p) :
    (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) * abund P = 2 := by
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := prod_pos fun p hp => by exact_mod_cast (hP p hp).1.pos
  have hpos : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  have hE := congrArg (Nat.cast : ℕ → ℚ) E
  push_cast at hE
  have hf : abund P = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    unfold abund
    rw [← prod_div_distrib]
    refine prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast (hP p hp).1.pos
    field_simp
  rw [hf]
  field_simp
  rw [pow_succ] at hE
  linarith

lemma erase_seed {m r : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 5) * (∏ p ∈ P, (p + 1)) =
      2 ^ (m + 1) * 3 ^ 5 * ∏ p ∈ P, p)
    (hr : r.Prime) (hroot : r ∣ 2 ^ m + 1) (hr3 : 3 ∣ r + 1)
    (hrbig : 2 ^ 21 + 1 ≤ r) (hm : 21 ≤ m) : Bounds (P.erase r) := by
  classical
  have hr2 : r ≠ 2 := by omega
  have hrnot3 : r ≠ 3 := by omega
  have outside3 {c : ℕ} (hc : c ≠ 3) : c ∉ ({3} : Finset ℕ) := by simpa
  obtain ⟨step, seed, un, root_unique, _, sq, _, core_unique⟩ :=
    facts (m := m) (K := 3 ^ 5) (K' := 1 + 3 ^ 5) (N := {3})
      hP (prime_dvd_prime_pow (e := 5) Nat.prime_three) E
  have hrP := seed r hr hr2 (outside3 hrnot3) hroot
  have hnot : ∀ p ∈ P, ¬ r ∣ p + 1 := root_unique r hr hr2 (outside3 hrnot3) hroot
  have hQp : ∀ p ∈ P.erase r, p.Prime ∧ p ≠ 2 := fun p hp => hP p (mem_of_mem_erase hp)
  have hclosed (c : ℕ) (hc : c.Prime) (hc2 : c ≠ 2) (hc3 : c ≠ 3)
      (p : ℕ) (hp : p ∈ P.erase r) (hd : c ∣ p + 1) : c ∈ P.erase r := by
    have hpP := mem_of_mem_erase hp
    exact mem_erase.mpr ⟨fun e => hnot p hpP (e ▸ hd), step c hc hc2 (outside3 hc3) p hpP hd⟩
  have hled : ¬ 3 ^ 5 ∣ ∏ p ∈ P.erase r, (p + 1) := by
    intro hd
    have hfull : 3 ^ (5 + 1) ∣ ∏ p ∈ P, (p + 1) := by
      rw [← mul_prod_erase P (fun p => p + 1) hrP, show 3 ^ (5 + 1) = 3 * 3 ^ 5 by decide]
      exact mul_dvd_mul hr3 hd
    exact budget_kernel3 (m := m) (e := 5) (S := P) hP h3 E (Subset.rfl) (hfull.mul_left _)
  have hab := balance_abund (m := m) hP E
  have hsplit : abund P = (1 + 1 / (r : ℚ)) * abund (P.erase r) := by
    unfold abund
    exact (mul_prod_erase _ _ hrP).symm
  rw [hsplit] at hab
  let correction := (1 + 1 / (2 : ℚ) ^ m) * (1 + 1 / (r : ℚ))
  have hrpos : (0 : ℚ) < r := by exact_mod_cast hr.pos
  have heq : correction * ((244 / 243) * abund (P.erase r)) = 2 := by
    calc
      _ = (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) * ((1 + 1 / (r : ℚ)) * abund (P.erase r)) := by
        dsimp [correction]
        ring
      _ = 2 := hab
  have hcor : (1 : ℚ) < correction := by
    have hpow : (0 : ℚ) < 1 / (2 : ℚ) ^ m := by positivity
    have hrecip : (0 : ℚ) < 1 / (r : ℚ) := by positivity
    exact one_lt_mul_of_lt_of_le (by linarith) (by linarith)
  have hs : (0 : ℚ) < (244 / 243) * abund (P.erase r) := by
    apply mul_pos (by norm_num)
    exact prod_pos fun p _ => by positivity
  have hu : (244 / 243) * abund (P.erase r) < 2 := by
    rw [← heq]
    simpa only [one_mul] using mul_lt_mul_of_pos_right hcor hs
  have hrQ : (2 : ℚ) ^ 21 + 1 ≤ r := by exact_mod_cast hrbig
  have hmQ : (2 : ℚ) ^ 21 ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm
  have hcor' : correction ≤ 1 + 1 / (2 : ℚ) ^ 20 := calc
    _ ≤ (1 + 1 / (2 : ℚ) ^ 21) * (1 + 1 / ((2 : ℚ) ^ 21 + 1)) := by
      dsimp [correction]
      have h1 := one_div_le_one_div_of_le (by positivity) hmQ
      have h2 := one_div_le_one_div_of_le (by positivity) hrQ
      exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    _ = _ := by norm_num
  refine ⟨hQp, hclosed,
    fun c hc hc2 hc3 p hp p' hp' => un c hc hc2 (outside3 hc3) p (mem_of_mem_erase hp) p' (mem_of_mem_erase hp'),
    fun c hc hc2 hc3 p hp => sq c hc hc2 (outside3 hc3) p (mem_of_mem_erase hp),
    fun p hp => core_unique 61 (by decide) (by decide) (by decide) (by decide) p (mem_of_mem_erase hp),
    hled, hu, ?_⟩
  calc
    2 = correction * ((244 / 243) * abund (P.erase r)) := heq.symm
    _ ≤ (1 + 1 / (2 : ℚ) ^ 20) * ((244 / 243) * abund (P.erase r)) :=
      mul_le_mul_of_nonneg_right hcor' hs.le
    _ = _ := (mul_assoc _ _ _).symm


end OMA.FermatSupport

/- The prime-support search for Fermat-level branches without 11.

The frontier soundness argument is from @aroth01 (PR #42246), using the arithmetic
and Graham path bounds of @adammcarter. This branch uses a new finite certificate.
The verifier uses early modular reduction and tests the lower bound at the next
live candidate as in @stubbi's optimization. Every certificate is kernel checked.
-/

namespace OMA.FermatSupport.Support

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime three_dvd_two_pow_add_one prime_dvd_prime_pow)

-- Section 1. The checks, as computable functions on lists of numbers.

/-- The products of the sublists of a list that are at most `N`. -/
def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t =>
    let products := subProdsLe N t
    products ++ (products.map (fun d => c * d)).filter (fun d => decide (d ≤ N))

/-- `powMod v f b e` is `b ^ e % v` when `e < 4 ^ f` (two bits of the exponent at a time, so that the kernel
does the arithmetic on numerals). -/
def powMod (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % v
  | f + 1, b, e =>
    if e = 0 then 1 % v else (powMod v f b (e / 4)) ^ 4 * b ^ (e % 4) % v

/-- A certificate that the number `v` is not prime: a small proper factor, or the failure of Fermat's test to the
base 2 or 3. -/
def compOriginal (v : ℕ) : Bool :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q => v % q == 0 && Nat.blt q v) ||
    (Nat.blt v (2 ^ 64) &&
      (powMod v 32 2 (v - 1) != 1 % v || (Nat.blt 3 v && powMod v 32 3 (v - 1) != 1 % v)))

/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => c != 61 && X.all (fun x => (x + 1) % c != 0))

/-- The open members of `y :: X` from those of `X`. -/
def opensCons (y : ℕ) (X O : List ℕ) : List ℕ :=
  (if y != 61 && (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++
    O.filter (fun c => (y + 1) % c != 0)

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- The candidates of the window `[N, 2 * N - 1)`: for `3 ^ j` allowed by the ledger and `d` a product of
distinct open members of `X` with `3 ^ j * d ≤ N`, the only number `2 ^ i * 3 ^ j * d - 1` in `[N, 2 * N)`. -/
def candsA (O : List ℕ) (S N : ℕ) : List ℕ :=
  (((List.range 5).filter (fun j => (3 ^ j * S) % 3 ^ 5 != 0)).flatMap (fun j =>
    (subProdsLe (N / 3 ^ j) O).map (fun d =>
      2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))

/-- The candidates of the state `X`. -/
def cands (X : List ℕ) (N : ℕ) : List ℕ := candsA (opens X) (succProd X) N

/-- The weight of `X` alone is already too large. -/
def upOkA (Pi S : ℕ) : Bool := Nat.ble (2 * 243 * Pi) (244 * S)

/-- The weight of `X` alone is already too large. -/
def upOk (X : List ℕ) : Bool := upOkA X.prod (succProd X)

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeftA (S : ℕ) : ℕ :=
  if (3 ^ 1 * S) % 3 ^ 5 == 0 then 0 else if (3 ^ 2 * S) % 3 ^ 5 == 0 then 1 else if (3 ^ 3 * S) % 3 ^ 5 == 0 then 2 else if (3 ^ 4 * S) % 3 ^ 5 == 0 then 3 else 4

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeft (X : List ℕ) : ℕ := ledgerLeftA (succProd X)

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOkA (O : List ℕ) (S Pi N : ℕ) : Bool :=
  Nat.ble 5 N &&
    Nat.blt ((2 ^ 20 + 1) * 244 * S * (N + 1) ^ (O.length + ledgerLeftA S + 1))
      (2 * 2 ^ 20 * 243 * Pi * (N - 1) ^ (O.length + ledgerLeftA S) * (N - 3))

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOk (X : List ℕ) (N : ℕ) : Bool := lowOkA (opens X) (succProd X) X.prod N

-- Section 2. The setting and the state of the search.

/-- What is known about the set `P` of simple odd primes. -/
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  upper : (244 / 243 : ℚ) * (∏ p ∈ P, (1 + 1 / (p : ℚ))) < 2
  lower : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ)^20) * (244 / 243) * (∏ p ∈ P, (1 + 1 / (p : ℚ)))
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc61 : ∀ p ∈ P, ¬ 61 ∣ p + 1
  led : ¬ 3 ^ 5 ∣ ∏ p ∈ P, (p + 1)

/-- The state: the members of `X` are simple primes, those of `Y` are not, and every simple prime below `N` is
in `X`. -/
def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

theorem excl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∉ P) : St P X (y :: Y) N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, fun x hx => ?_, hcl⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

-- Section 3. Elementary lemmas.

theorem mem_subProdsLe (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ≤ N →
    d ∈ subProdsLe N l
  | [], _, d, hd, _ => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd, hdN => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProdsLe
    rw [List.mem_append, List.mem_filter, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd'N : d' ≤ N := (Nat.le_mul_of_pos_left d' hc.pos).trans hdN
      exact Or.inr ⟨⟨d', mem_subProdsLe N t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd) hd'N, rfl⟩,
        decide_eq_true hdN⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProdsLe N t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd) hdN)

theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 4 ^ f → powMod v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero]
    rfl
  | f + 1, b, e, h => by
    have hlt : e / 4 < 4 ^ f := by
      rw [pow_succ] at h
      omega
    by_cases he : e = 0
    · subst e
      simp [powMod]
    · rw [powMod, if_neg he, powMod_eq v f b (e / 4) hlt]
      conv_rhs => rw [← Nat.div_add_mod e 4, pow_add, pow_mul']
      rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem not_compOriginal {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : compOriginal p = false := by
  have hfermat : ∀ b : ℕ, b.Prime → b ≠ p → b ^ (p - 1) % p = 1 % p := fun b hb hbp => by
    have hcop : Nat.Coprime b p := (Nat.coprime_primes hb hp).mpr hbp
    have h := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hp] at h
    exact h
  have hsm : ∀ q ∈ [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47], 1 < q := by decide
  unfold compOriginal
  rw [Bool.or_eq_false_iff]
  refine ⟨?_, ?_⟩
  · rw [List.any_eq_false]
    intro q hq hc
    rw [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hc
    have hq1 : 1 < q := hsm q hq
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hc.1) with h | h <;> omega
  · rw [Bool.and_eq_false_iff]
    by_cases hlt : p < 2 ^ 64
    · right
      have hfuel : p - 1 < 4 ^ 32 := by
        norm_num at hlt ⊢
        omega
      rw [Bool.or_eq_false_iff, powMod_eq p 32 2 (p - 1) hfuel, hfermat 2 Nat.prime_two (Ne.symm hp2)]
      refine ⟨bne_self_eq_false' .., ?_⟩
      rw [Bool.and_eq_false_iff]
      by_cases h3 : 3 < p
      · right
        rw [powMod_eq p 32 3 (p - 1) hfuel, hfermat 3 Nat.prime_three (by omega)]
        exact bne_self_eq_false' ..
      · left
        by_contra hb
        rw [Bool.not_eq_false, Nat.blt_eq] at hb
        exact h3 hb
    · left
      by_contra hb
      rw [Bool.not_eq_false, Nat.blt_eq] at hb
      exact hlt hb


inductive Rejections where
  | nil
  | node (v : ℕ) (l r : Rejections)

def Rejections.valid : Rejections → Bool
  | .nil => true
  | .node v l r => compOriginal v && l.valid && r.valid

def Rejections.rejects (v : ℕ) : Rejections → Bool
  | .nil => false
  | .node q l r => if v == q then true else if Nat.blt v q then rejects v l else rejects v r

lemma Rejections.sound (v : ℕ) : ∀ t : Rejections,
    t.valid = true → t.rejects v = true → compOriginal v = true
  | .nil, _, h => by simp [Rejections.rejects] at h
  | .node q l r, hvalid, hreject => by
    simp only [Rejections.valid, Bool.and_eq_true] at hvalid
    simp only [Rejections.rejects] at hreject
    split at hreject
    · rename_i heq
      have : v = q := beq_iff_eq.mp heq
      subst q
      exact hvalid.1.1
    · split at hreject
      · exact sound v l hvalid.1.2 hreject
      · exact sound v r hvalid.2 hreject

def rejected8 : Rejections := Rejections.node 8 (Rejections.nil) (Rejections.nil)

def compCache := rejected8

set_option maxHeartbeats 0 in
lemma compCache_valid : compCache.valid = true := by decide +kernel

def comp (v : ℕ) : Bool :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q => v % q == 0 && Nat.blt q v) ||
    compCache.rejects v

lemma not_comp {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : comp p = false := by
  have h := not_compOriginal hp hp2
  have hsmall := h
  unfold compOriginal at hsmall
  refine Bool.or_eq_false_iff.mpr ⟨(Bool.or_eq_false_iff.mp hsmall).1, ?_⟩
  by_contra hn
  rw [Bool.not_eq_false] at hn
  have ht := Rejections.sound p compCache compCache_valid hn
  simp [h] at ht

/-- Membership in a list, as a computation on numerals. -/
def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => Nat.beq v x || memB v t

/-- A candidate that needs no attention: zero, certainly not prime, known, or excluded. -/
def dead (X Y : List ℕ) (v : ℕ) : Bool :=
  v == 0 || comp v || memB v X || memB v Y

/-- The least member of a list, if any. -/
def minOpt : List ℕ → Option ℕ
  | [] => none
  | v :: t => match minOpt t with
    | none => some v
    | some u => some (min v u)

/-- The least member of `l` that is not dead, with the members of `l` above it (the candidates are looked at in
increasing order, so that the expensive test `comp` is run on few of them). -/
def firstLive (X Y : List ℕ) : ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, _ => none
  | f + 1, l => match minOpt l with
    | none => none
    | some v => if dead X Y v then firstLive X Y f (l.filter (fun u => u != v))
      else some (v, l.filter (fun u => u != v))

theorem minOpt_none : ∀ l : List ℕ, minOpt l = none → l = []
  | [], _ => rfl
  | v :: t, h => by
    unfold minOpt at h
    split at h <;> exact absurd h (by simp)

theorem minOpt_some : ∀ (l : List ℕ) (y : ℕ), minOpt l = some y → y ∈ l ∧ ∀ v ∈ l, y ≤ v
  | [], y, h => by simp [minOpt] at h
  | v :: t, y, h => by
    unfold minOpt at h
    split at h
    · rename_i hn
      have ht := minOpt_none t hn
      rw [Option.some.injEq] at h
      subst h
      subst ht
      exact ⟨List.mem_cons_self, fun w hw => by rw [List.mem_singleton.mp hw]⟩
    · rename_i u hu
      obtain ⟨hut, hmin⟩ := minOpt_some t u hu
      rw [Option.some.injEq] at h
      subst h
      refine ⟨?_, fun w hw => ?_⟩
      · rcases Nat.le_total v u with hvu | huv
        · rw [Nat.min_eq_left hvu]
          exact List.mem_cons_self
        · rw [Nat.min_eq_right huv]
          exact List.mem_cons_of_mem _ hut
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact Nat.min_le_left _ _
        · exact (Nat.min_le_right _ _).trans (hmin w hw)

theorem memB_iff (v : ℕ) : ∀ l : List ℕ, memB v l = true ↔ v ∈ l
  | [] => by simp [memB]
  | x :: t => by
    unfold memB
    rw [Bool.or_eq_true, memB_iff v t, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ Nat.beq_refl v)
      · exact Or.inr h

theorem dead_cons {X Y : List ℕ} {y v : ℕ} (h : dead X (y :: Y) v = false) : dead X Y v = false ∧ v ≠ y := by
  unfold dead at h ⊢
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at h ⊢
  have h2 : ¬ v ∈ y :: Y := fun hm => by
    rw [(memB_iff v (y :: Y)).mpr hm] at h
    exact absurd h.2 (by simp)
  refine ⟨⟨h.1, ?_⟩, fun hvy => h2 (hvy ▸ List.mem_cons_self)⟩
  by_contra hc
  rw [Bool.not_eq_false, memB_iff] at hc
  exact h2 (List.mem_cons_of_mem _ hc)

theorem firstLive_some (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ) (y : ℕ) (r : List ℕ),
    firstLive X Y f l = some (y, r) →
    y ∈ l ∧ dead X Y y = false ∧ (∀ v ∈ l, dead X Y v = false → y ≤ v) ∧
      (∀ v ∈ l, dead X Y v = false → v ≠ y → v ∈ r) ∧ ∀ v ∈ r, v ∈ l
  | 0, _, _, _, h => by simp [firstLive] at h
  | f + 1, l, y, r, h => by
    unfold firstLive at h
    split at h
    · exact absurd h (by simp)
    · rename_i v hv
      obtain ⟨hvl, hvmin⟩ := minOpt_some l v hv
      split_ifs at h with hd
      · obtain ⟨hy, hyd, hymin, hrest, hsub⟩ := firstLive_some X Y f _ y r h
        have hne : ∀ w ∈ l, dead X Y w = false → (w != v) = true := fun w _ hwd => by
          rw [bne_iff_ne]
          rintro rfl
          rw [hd] at hwd
          exact absurd hwd (by simp)
        exact ⟨(List.mem_filter.mp hy).1, hyd,
          fun w hw hwd => hymin w (List.mem_filter.mpr ⟨hw, hne w hw hwd⟩) hwd,
          fun w hw hwd hwy => hrest w (List.mem_filter.mpr ⟨hw, hne w hw hwd⟩) hwd hwy,
          fun w hw => (List.mem_filter.mp (hsub w hw)).1⟩
      · rw [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hvl, by simpa using hd, fun w hw _ => hvmin w hw,
          fun w hw _ hwy => List.mem_filter.mpr ⟨hw, by rw [bne_iff_ne]; exact hwy⟩,
          fun w hw => (List.mem_filter.mp hw).1⟩

theorem firstLive_none (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ), l.length < f → firstLive X Y f l = none →
    ∀ v ∈ l, dead X Y v = true
  | 0, _, hf, _ => absurd hf (Nat.not_lt_zero _)
  | f + 1, l, hf, h => by
    unfold firstLive at h
    split at h
    · rename_i hn
      rw [minOpt_none l hn]
      intro v hv
      exact absurd hv List.not_mem_nil
    · rename_i v hv
      obtain ⟨hvl, -⟩ := minOpt_some l v hv
      split_ifs at h with hd
      · have hlen : (l.filter (fun u => u != v)).length < l.length :=
          List.length_filter_lt_length_iff_exists.mpr ⟨v, hvl, by simp⟩
        have ih := firstLive_none X Y f _ (by omega) h
        intro w hw
        by_cases hwv : w = v
        · rw [hwv]
          exact hd
        · exact ih w (List.mem_filter.mpr ⟨hw, by rw [bne_iff_ne]; exact hwv⟩)

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h61 : c ≠ 61)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨h61, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

theorem opens_cons (y : ℕ) (X : List ℕ) : opens (y :: X) = opensCons y X (opens X) := by
  unfold opens opensCons
  rw [List.filter_cons, List.filter_filter]
  have hrest : List.filter (fun c => c != 61 && (y :: X).all (fun x => (x + 1) % c != 0)) X =
      List.filter (fun c => ((y + 1) % c != 0) && (c != 61 && X.all (fun x => (x + 1) % c != 0))) X := by
    refine List.filter_congr fun c _ => ?_
    rw [List.all_cons]
    cases ((y + 1) % c != 0) <;> simp
  rw [hrest]
  split_ifs <;> rfl

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/-- The ledger: a set `T` of simple primes outside `X` contributes its `q + 1` next to those of `X`. -/
theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 5 ∣ 3 ^ a * s) : 3 ^ 5 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

/-- The only `2 ^ i * w` in `(N, 2 * N)` is the one given by the binary logarithm of `N / w`. -/
theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
    2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

-- Section 4. The window lemma: a simple prime of the window `[N, 2 * N - 1)` outside `X` is a candidate.

theorem cand_mem {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ} (h : St P X Y N)
    {p : ℕ} (hp : p ∈ P) (hpN : ¬ p < N) (hpN' : p + 1 < 2 * N) (hpX : p ∉ X) : p ∈ cands X N ∧ dead X Y p = false := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX (fun e => C.hc61 p hp (e ▸ hcp)) fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 5 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 5 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 3 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (3 ^ j * d) := by rw [hiu, hjd]
  have hwN : 3 ^ j * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ j * d) ≤ 2 ^ i * (3 ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hzj : 0 < 3 ^ j := Nat.pos_of_ne_zero (by positivity)
  have hmem : d ∈ subProdsLe (N / 3 ^ j) (opens X) := mem_subProdsLe _ _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
    ((Nat.le_div_iff_mul_le hzj).mpr (by rw [mul_comm]; exact hwN))
  have hled : ¬ 3 ^ 5 ∣ 3 ^ j * succProd X := fun h2 => by
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  have hv : 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1 = p := by
    rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
  refine ⟨?_, ?_⟩
  · unfold cands candsA
    rw [List.mem_filter, List.mem_flatMap, Nat.blt_eq]
    refine ⟨⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hjL, ?_⟩, List.mem_map.mpr ⟨d, hmem, hv⟩⟩, hpN'⟩
    rw [bne_iff_ne]
    exact fun h0 => hled (Nat.dvd_of_mod_eq_zero h0)
  · unfold dead
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨⟨hpp.ne_zero, not_comp hpp hp2⟩, ?_⟩, ?_⟩
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hpX hc
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hY p hc hp

theorem extend {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N N' : ℕ}
    (h : St P X Y N) (hN' : N' < 2 * N) (hchk : ∀ v ∈ cands X N, dead X Y v = false → N' ≤ v) :
    St P X Y N' := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact h.2.2.2 p hp hpN
  by_contra hpX
  obtain ⟨hc, hd⟩ := cand_mem C h hp hpN (by omega) hpX
  have := hchk p hc hd
  omega

-- Section 5. The two contradictions.

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : upOk X = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOk, upOkA, Nat.ble_eq] at hchk
  have hF : X.toFinset ⊆ P := fun p hp => hXP p (List.mem_toFinset.mp hp)
  have hpos (p : ℕ) (hp : p ∈ X) : 0 < p := (C.hP p (hXP p hp)).1.pos
  have hPi : (0 : ℚ) < X.prod := by exact_mod_cast List.prod_pos hpos
  have hweight : (∏ p ∈ X.toFinset, (1 + 1 / (p : ℚ))) = (succProd X : ℚ) / X.prod := by
    rw [List.prod_toFinset _ hXn, weight_list X hpos]
  have hnum : (2 : ℚ) ≤ (244 / 243) * ((succProd X : ℚ) / X.prod) := by
    have hq : (2 * 243 : ℚ) * (X.prod : ℚ) ≤ 244 * (succProd X : ℚ) := by exact_mod_cast hchk
    rw [← mul_div_assoc, le_div_iff₀ hPi]
    linarith only [hq]
  have hmono : (∏ p ∈ X.toFinset, (1 + 1 / (p : ℚ))) ≤ ∏ p ∈ P, (1 + 1 / (p : ℚ)) :=
    Finset.prod_le_prod_of_subset_of_one_le hF (fun p _ => by positivity)
      (fun p _ _ => le_add_of_nonneg_right (by positivity))
  rw [hweight] at hmono
  exact (not_lt_of_ge (hnum.trans (mul_le_mul_of_nonneg_left hmono (by norm_num)))) C.upper

theorem final_ineq {S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 20 + 1) * 244 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 20 * 243 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 20) * (244 / 243) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) < 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have e : (1 + 1 / (2 : ℚ) ^ 20) * (244 / 243) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 20 + 1) * 244 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 20 * 243 * Pi * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : lowOk X N = true) : False := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  simp only [lowOk, lowOkA, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  change (2 ^ 20 + 1) * 244 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X + 1) <
    2 * 2 ^ 20 * 243 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (N - 3) at hnum
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX (fun e => C.hc61 q hqP (e ▸ (hg q).1))
      fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (opens X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 3 ^ 5 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ ledgerLeft X := by
    unfold ledgerLeft ledgerLeftA
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2 h3 h4
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4))
    · exact pow_mul_dvd (by omega : 5 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    have : (5 : ℚ) ≤ N := by exact_mod_cast hN5
    exact div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := C.lower
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq hN5 hPipos hnum
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have h2 := mul_le_mul_of_nonneg_left hQle hSq
  apply (not_lt_of_ge hbal)
  calc
    _ ≤ (1 + 1 / (2 : ℚ) ^ 20) * (244 / 243) * ((succProd X : ℚ) / (X.prod : ℚ) *
        ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3)))) := by
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (1 + 1 / (2 : ℚ) ^ 20) * (244 / 243) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by ring
    _ < 2 := hfin

lemma advance_one {P : Finset ℕ} {X Y : List ℕ} {N : ℕ} (h : St P X Y N)
    (hN : N ∈ P → N ∈ X) : St P X Y (N + 1) := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  intro p hp hlt
  by_cases he : p = N
  · subst p
    exact hN hp
  · exact h.2.2.2 p hp (by omega)

/-- Any additional prime below this floor would push the known product above the target. -/
def jumpFloor (S Pi : ℕ) : ℕ := 244 * S / (486 * Pi - 244 * S) + 1

lemma jump_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (hs : St P X Y N) : St P X Y (jumpFloor (succProd X) X.prod) := by
  refine ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩
  intro p hp hpJ
  by_contra hx
  by_cases hu : upOk X = true
  · exact up_kill C hs hu
  have hb : 244 * succProd X < 486 * X.prod := by
    simp only [upOk, upOkA, Nat.ble_eq] at hu
    omega
  have hp' : p ≤ 244 * succProd X / (486 * X.prod - 244 * succProd X) := by
    unfold jumpFloor at hpJ
    omega
  have hm := (Nat.le_div_iff_mul_le (by omega : 0 < 486 * X.prod - 244 * succProd X)).mp hp'
  apply up_kill C (incl hs hp hx)
  simp only [upOk, upOkA, Nat.ble_eq, List.prod_cons, succProd, List.map_cons]
  calc
    2 * 243 * (p * X.prod) = p * (486 * X.prod) := by ring
    _ = p * (486 * X.prod - 244 * succProd X) + p * (244 * succProd X) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hb.le]
    _ ≤ 244 * succProd X + p * (244 * succProd X) := Nat.add_le_add_right hm _
    _ = 244 * ((p + 1) * succProd X) := by ring

-- Section 6. The search, run by the kernel.

/-- The search with fuel `f` from the state `X`, `Y`, `N`. `O`, `S`, `Pi` are the open members of `X`, the product of
the `x + 1` and the product of `X`, kept up to date; `l` holds the candidates of the window `[N, 2 * N - 1)` that
are still to be looked at. A step is a contradiction of one of the two kinds, a hole (a state proved in another
evaluation), the next window when `l` has no live member, or a split on the least live member `y` of `l`: with `y` the
closure moves to `y`, without `y` the search goes on in the same window. -/
def search (holes : List (List ℕ × List ℕ × ℕ)) :
    ℕ → List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _, _ => false
  | f + 1, X, Y, N, O, S, Pi, l =>
    upOkA Pi S || lowOkA O S Pi N || holes.any (fun h => h.1 == X && h.2.1 == Y && h.2.2 == N) ||
      if Nat.blt N (jumpFloor S Pi) then
        search holes f X Y (jumpFloor S Pi) O S Pi (candsA O S (jumpFloor S Pi))
      else
        match firstLive X Y (l.length + 1) l with
        | none => search holes f X Y (2 * N - 1) O S Pi (candsA O S (2 * N - 1))
        | some (y, _) =>
          lowOkA O S Pi y || (search holes f (y :: X) Y (y + 1) (opensCons y X O) ((y + 1) * S) (y * Pi)
              (candsA (opensCons y X O) ((y + 1) * S) (y + 1)) &&
            search holes f X Y (y + 1) O S Pi (candsA O S (y + 1)))

theorem sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) :
    ∀ (f : ℕ) (X Y : List ℕ) (N : ℕ) (O : List ℕ) (S Pi : ℕ) (l : List ℕ),
      O = opens X → S = succProd X → Pi = X.prod → 1 ≤ N →
      (∀ v ∈ cands X N, dead X Y v = false → v ∈ l) → (∀ v ∈ l, v ∈ cands X N) →
      search holes f X Y N O S Pi l = true → St P X Y N → False
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => by simp [search] at h
  | f + 1, X, Y, N, O, S, Pi, l, hO, hS, hPi, hN1, hI, hII, h, hs => by
    subst hO hS hPi
    unfold search at h
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with ((h | h) | h) | h
    · exact up_kill C hs h
    · exact low_kill C hs h
    · rw [List.any_eq_true] at h
      obtain ⟨⟨hx, hy, hn⟩, hmem, heq⟩ := h
      rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq] at heq
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
      exact hh _ _ _ hmem hs
    · split at h
      · rename_i hjump
        have hlt : N < jumpFloor (succProd X) X.prod := Nat.blt_eq.mp hjump
        exact sound C holes hh f X Y _ _ _ _ _ rfl rfl rfl (by omega)
          (fun _ hv _ => hv) (fun _ hv => hv) h (jump_sound C hs)
      · split at h
        · rename_i hnone
          have hall := firstLive_none X Y _ _ (Nat.lt_succ_self _) hnone
          refine sound C holes hh f X Y (2 * N - 1) _ _ _ _ rfl rfl rfl (by omega) (fun v hv _ => hv)
            (fun v hv => hv) h (extend C hs (by omega) fun v hv hd => ?_)
          rw [hall v (hI v hv hd)] at hd
          exact absurd hd (by simp)
        · rename_i y r hsome
          obtain ⟨hymem, hyd, hymin, _, _⟩ := firstLive_some X Y _ _ y r hsome
          have hylt : y + 1 < 2 * N := by
            have hyc := hII y hymem
            unfold cands candsA at hyc
            have := (List.mem_filter.mp hyc).2
            rwa [Nat.blt_eq] at this
          have hyd' := hyd
          unfold dead at hyd'
          rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hyd'
          have hyX : y ∉ X := fun hm => by
            rw [(memB_iff y X).mpr hm] at hyd'
            exact absurd hyd'.1.2 (by simp)
          have hs' : St P X Y y := extend C hs (by omega) fun v hv hd => hymin v (hI v hv hd) hd
          rw [Bool.or_eq_true] at h
          rcases h with h | h
          · exact low_kill C hs' h
          rw [Bool.and_eq_true] at h
          by_cases hy : y ∈ P
          · have hl : candsA (opensCons y X (opens X)) ((y + 1) * succProd X) (y + 1) = cands (y :: X) (y + 1) := by
              unfold cands
              rw [opens_cons]
              rfl
            exact sound C holes hh f (y :: X) Y (y + 1) _ _ _ _ (opens_cons y X).symm rfl rfl (by omega)
              (fun v hv _ => hl ▸ hv) (fun v hv => hl ▸ hv) h.1
              (advance_one (incl hs' hy hyX) (fun _ => by simp))
          · exact sound C holes hh f X Y (y + 1) _ _ _ _ rfl rfl rfl (by omega)
              (fun _ hv _ => hv) (fun _ hv => hv) h.2
              (advance_one hs' (fun ht => (hy ht).elim))

/-- One evaluation of the search, started at a state with the candidates of its window. -/
theorem chunk_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) (f : ℕ) (X Y : List ℕ) (N : ℕ) (hN : 1 ≤ N)
    (h : search holes f X Y N (opens X) (succProd X) X.prod (cands X N) = true) : St P X Y N → False :=
  sound C holes hh f X Y N _ _ _ _ rfl rfl rfl hN (fun _ hv _ => hv) (fun _ hv => hv) h

def x0 : List ℕ := [5, 7, 13, 19, 31, 61]
def y0 : List ℕ := [3, 11]

set_option maxHeartbeats 0 in
theorem c0 : search []
    19 x0 y0 3 (opens x0) (succProd x0) x0.prod (cands x0 3) = true := by
  decide +kernel

theorem d0 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x0 y0 3 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c0


theorem support_impossible {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hX : ∀ p ∈ x0, p ∈ P) (hY : ∀ p ∈ y0, p ∉ P) : False := by
  refine d0 C ⟨hX, by decide +kernel, hY, ?_⟩
  intro p hp hp3
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end OMA.FermatSupport.Support

namespace E5SmallSources
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R3

private theorem exclude_both {T : Finset ℕ} (h5 : 5 ∈ T) (h11 : 11 ∈ T)
    (h17 : 17 ∈ T) (h23 : 23 ∈ T) (H : ∑ p ∈ T, padicValNat 3 (p+1) ≤ 4) : False := by
  have hs : ({5,11,17,23} : Finset ℕ) ⊆ T := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption
  have ub : ∑ p ∈ ({5,11,17,23} : Finset ℕ), padicValNat 3 (p+1) ≤ 4 :=
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)).trans H
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have v5 : 1 ≤ padicValNat 3 6 := one_le_padicValNat_of_dvd (by decide) (by decide)
  have v11 : 1 ≤ padicValNat 3 12 := one_le_padicValNat_of_dvd (by decide) (by decide)
  have v17 : 2 ≤ padicValNat 3 18 := (padicValNat_dvd_iff_le (by decide)).mp (by decide)
  have v23 : 1 ≤ padicValNat 3 24 := one_le_padicValNat_of_dvd (by decide) (by decide)
  simp at ub
  omega

/-- The 3-adic budget and the large-seed support bounds force 11 and exactly
one of the two possible small suppliers 17 and 23. -/
theorem forced_eleven_and_exactly_one {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (he : n.factorization 3 = 5)
    (hd : 2^20 ∣ padicValNat 2 n) :
    11 ∣ n ∧ ((17 ∣ n ∧ ¬23 ∣ n) ∨ (23 ∣ n ∧ ¬17 ∣ n)) := by
  have hm : 0 < padicValNat 2 n := one_le_padicValNat_of_dvd h.2.ne' (two_dvd_of_isUnitaryPerfect h)
  obtain ⟨k,hk,hmod⟩ := E5Support19.binary_level hm hd
  have hn0 := h.2.ne'
  have simple (r : ℕ) (hr : r ∈ n.primeFactors) (hr2 : r ≠ 2) (hr3 : r ≠ 3) :
      n.factorization r = 1 := by
    have hp := Nat.prime_of_mem_primeFactors hr
    have hlo := hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬2 ≤ n.factorization r := fun ht =>
      hr3 ((hiff r).mp ⟨hp,hr2,(hp.pow_dvd_iff_le_factorization hn0).mpr ht⟩)
    omega
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three,Nat.dvd_of_factorization_pos (by omega),hn0⟩
  obtain ⟨hP,E⟩ := kernel_balance_one h h3 (by decide) simple
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({3} : Finset ℕ))
  change ∀ p ∈ P, p.Prime ∧ p≠2 at hP
  rw [he,Nat.factorization_def n Nat.prime_two] at E
  have h3P : 3 ∉ P := by simp [P]
  have hm20 : 2^20 ≤ padicValNat 2 n := Nat.le_of_dvd hm hd
  obtain ⟨q,hqp,hq,hq3,hqseed,hFP,hcl,hrem,hKK⟩ := forced_e5 hP h3P E hk hmod
  let F : Finset ℕ := {31,61,q}
  have hpow : 2^20 ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have n5 : 5 ∉ F := by simp [F]; omega
  have n7 : 7 ∉ F := by simp [F]; omega
  have n11 : 11 ∉ F := by simp [F]; omega
  obtain ⟨h5P,h7P,_⟩ := e5_forced_primes hP h3P E hm20 hFP (by simp) n5 n7 n11 hcl hrem hKK
  have inP (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hpn : p ∣ n) : p ∈ P :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨hp2,Nat.mem_primeFactors.mpr ⟨hp,hpn,hn0⟩⟩,
      notMem_singleton.mpr hp3⟩
  have divN {p : ℕ} (hp : p ∈ P) : p ∣ n :=
    Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp hp).1)
  have h19 := inP 19 (by decide) (by decide) (by decide) (E5Support19.forced_nineteen h hiff he hd)
  have h13 := E5Support.forced_thirteen h hiff he hd
  have h13P := inP 13 (by decide) (by decide) (by decide) h13
  have h31P : 31 ∈ P := hFP (by simp)
  have h61P : 61 ∈ P := hFP (by simp)
  have hqLarge : 2^21+1 ≤ q := by
    have : 2^21 ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h11P : 11 ∈ P := by
    by_contra h11
    let Q := P.erase q
    have B := OMA.FermatSupport.erase_seed hP h3P E hqp hqseed hq3 hqLarge (by omega)
    let C : OMA.FermatSupport.Support.Ctx Q (padicValNat 2 n) :=
      ⟨B.prime, B.upper, B.lower, B.closed, B.unique, B.square, B.no61, B.budget⟩
    apply OMA.FermatSupport.Support.support_impossible C
    · intro p hp
      have hs : p ≤ 61 := by
        simp only [OMA.FermatSupport.Support.x0, List.mem_cons, List.not_mem_nil, or_false] at hp
        omega
      refine mem_erase.mpr ⟨by omega, ?_⟩
      simp only [OMA.FermatSupport.Support.x0, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro p hp hpq
      simp only [OMA.FermatSupport.Support.y0, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact h3P (mem_of_mem_erase hpq)
      · exact h11 (mem_of_mem_erase hpq)
  have h11n := divN h11P
  refine ⟨h11n, ?_⟩
  have hnBoth (hn17 : 17 ∣ n) (hn23 : 23 ∣ n) : False := by
    have n17 : 17 ∉ F := by simp [F]; omega
    have n23 : 23 ∉ F := by simp [F]; omega
    exact exclude_both (mem_sdiff.mpr ⟨h5P,n5⟩) (mem_sdiff.mpr ⟨h11P,n11⟩)
      (mem_sdiff.mpr ⟨inP 17 (by decide) (by decide) (by decide) hn17,n17⟩)
      (mem_sdiff.mpr ⟨inP 23 (by decide) (by decide) (by decide) hn23,n23⟩) hrem
  rcases forced_seventeen_or_twentythree h hiff he hd h11n h13 with h17 | h23
  · exact Or.inl ⟨h17, hnBoth h17⟩
  · exact Or.inr ⟨h23, fun h17 => hnBoth h17 h23⟩

end E5SmallSources
