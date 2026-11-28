import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R3

/-! If three is the sole repeated odd prime of a unitary perfect number and has
exponent five, divisibility of the binary exponent by 2^20 forces thirteen to
divide the number.

Eleven rational weights sharpen the established bound along prime-divisor
paths. The kernel checks the possible successors below 1000 individually.
Larger successors are controlled by the decreasing ratio (p+1)/(p-1). -/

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
private theorem finite_5 : ∀ i : Fin 1000, finiteCheck 5 i.val := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_7 : ∀ i : Fin 1000, finiteCheck 7 i.val := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_11 : ∀ i : Fin 1000, finiteCheck 11 i.val := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_17 : ∀ i : Fin 1000, finiteCheck 17 i.val := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_19 : ∀ i : Fin 1000, finiteCheck 19 i.val := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_23 : ∀ i : Fin 1000, finiteCheck 23 i.val := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_37 : ∀ i : Fin 1000, finiteCheck 37 i.val := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_43 : ∀ i : Fin 1000, finiteCheck 43 i.val := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_47 : ∀ i : Fin 1000, finiteCheck 47 i.val := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_67 : ∀ i : Fin 1000, finiteCheck 67 i.val := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem finite_73 : ∀ i : Fin 1000, finiteCheck 73 i.val := by decide +kernel

theorem beta_step {p c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h13 : p ≠ 13) (h31 : p ≠ 31) (h61 : p ≠ 61) (h49 : ¬49 ∣ p + 1)
    (h5 : 5 ∣ p + 1 → p = 19) (hd : c ∣ p + 1) (hn : beta c ≠ default c) :
    ((1+1/(c:ℚ))/(27/26:ℚ)^padicValNat 3 (c+1)) * beta p ≤ beta c := by
  have hs : c ∈ special := by
    by_contra hn'
    exact hn (by simp [beta, default, ordinary hn'])
  have hcp : (1+1/(c:ℚ)) * beta p ≤ price c := by
    by_cases hsmall : p < 1000
    · let i : Fin 1000 := ⟨p,hsmall⟩
      have check : finiteCheck c p := by
        simp [special] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl 

        · exact finite_5 i
        · exact finite_7 i
        · exact finite_11 i
        · exact finite_17 i
        · exact finite_19 i
        · exact finite_23 i
        · exact finite_37 i
        · exact finite_43 i
        · exact finite_47 i
        · exact finite_67 i
        · exact finite_73 i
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
    · have hpge : (1000:ℚ) ≤ p := by exact_mod_cast (show 1000 ≤ p by omega)
      have hB := (beta_bounds hp hp2).2
      have hprice : beta p ≤ 1001/999 := by
        have hpos : 0 ≤ ((p:ℚ)+1)/((p:ℚ)-1) := div_nonneg (by positivity) (by linarith)
        refine hB.trans ((div_le_self hpos (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 27/26))).trans ?_)
        apply (div_le_iff₀ (by linarith : (0:ℚ) < p-1)).2
        linarith
      refine (mul_le_mul_of_nonneg_left hprice (by positivity)).trans ?_
      simp [special] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [price]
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

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R3.H2 := E5Support.h2_from_contradiction E5Leaf.close
