import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1
import Mathlib

/-! Unitary-product identity by @adammcarter, from the imported project reduction. -/

namespace Erdos1052Parity

open Finset Nat

theorem unique_supplier {n t b p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ht : ¬ t ^ 2 ∣ 2 * n) (hb : b ∈ n.primeFactors)
    (hd : t ∣ 1 + b ^ n.factorization b) (hp : p ∈ n.primeFactors)
    (hd' : t ∣ 1 + p ^ n.factorization p) : p = b := by
  by_contra hne
  have hsub : ({p, b} : Finset ℕ) ⊆ n.primeFactors := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hp
    · exact hb
  have hpair := Finset.prod_dvd_prod_of_subset _ _ (fun j : ℕ => 1 + j ^ n.factorization j) hsub
  rw [Finset.prod_pair hne, OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn] at hpair
  apply ht
  rw [pow_two]
  exact (Nat.mul_dvd_mul hd' hd).trans hpair

theorem even_of_other_two_mod_three {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hthree : n.factorization 3 = 1) (hfive : n.factorization 5 = 1)
    (hp : p.Prime) (hne : p ≠ 5) (hres : p % 3 = 2) : Even (n.factorization p) := by
  by_contra he
  have ho := Nat.not_even_iff_odd.mp he
  have hpd : p ∣ n := by
    by_contra hnd
    exact he (by simp [Nat.factorization_eq_zero_of_not_dvd hnd])
  have h5d : 5 ∣ n := by
    by_contra hnd
    rw [Nat.factorization_eq_zero_of_not_dvd hnd] at hfive
    contradiction
  have hb : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h5d, hn.2.ne'⟩
  have hpm := Nat.mem_primeFactors.mpr ⟨hp, hpd, hn.2.ne'⟩
  have hbudget : ¬ 3 ^ 2 ∣ 2 * n := by
    intro h
    have hd : 3 ^ 2 ∣ n := by omega
    have := (Nat.prime_three.pow_dvd_iff_le_factorization hn.2.ne').mp hd
    omega
  have hm : (p : ZMod 3) = -1 := by
    rw [← ZMod.natCast_mod p 3, hres]
    decide
  apply hne
  apply unique_supplier hn hbudget hb (by norm_num [hfive]) hpm
  apply (ZMod.natCast_eq_zero_iff _ 3).mp
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, hm, ho.neg_one_pow, add_neg_cancel]

theorem universal_clause_iff {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hthree : n.factorization 3 = 1) (hfive : n.factorization 5 = 1)
    {S : Finset ℕ} (hS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z)
    (hu : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) ↔
    ∃ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2 := by
  constructor
  · intro hall
    exact (hall S (Subset.rfl) hS hu).1
  · rintro ⟨z, hz, hd⟩ N hsub hN _
    refine ⟨⟨z, hsub hz, hd⟩, ?_⟩
    intro p hp hmod
    obtain ⟨hp', hlo, _⟩ := hN p hp
    exact even_of_other_two_mod_three hn hthree hfive hp' (by omega) hmod

end Erdos1052Parity


namespace Erdos1052Parity

open Finset Nat
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3 prod_eq_two_mul)

theorem direct_repeated_prime {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hthree : n.factorization 3 = 1) (hfive : n.factorization 5 = 1)
    (ha : 0 < padicValNat 2 n) (hfour : 4 ∣ padicValNat 2 n)
    {S : Finset ℕ} (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) :
    ∃ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2 := by
  obtain ⟨k, hk⟩ := hfour
  have modfour (m : ℕ) (hh : (2^4 : ℕ) ≡ 1 [MOD m]) :
      (2 ^ padicValNat 2 n + 1) % m = 2 % m := by
    have u := (hh.pow k).add_right 1
    simpa only [Nat.ModEq, hk, pow_mul, one_pow, Nat.reduceAdd] using u
  have h3 : (2 ^ padicValNat 2 n + 1) % 3 = 2 := modfour 3 (by decide)
  have h5 : (2 ^ padicValNat 2 n + 1) % 5 = 2 := modfour 5 (by decide)
  obtain ⟨z, hz, hd, hm⟩ := exists_prime_mod3 _ h3
  have hne5 : z ≠ 5 := by rintro rfl; omega
  have ht : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 ha.ne'
  have hne2 : z ≠ 2 := by rintro rfl; omega
  have hpos : 0 < n.factorization 2 := by rwa [Nat.factorization_def n Nat.prime_two]
  have htwo : 2 ∈ n.primeFactors := by
    apply Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, hn.2.ne'⟩
    by_contra hnd
    rw [Nat.factorization_eq_zero_of_not_dvd hnd] at hpos
    omega
  have hs := Finset.dvd_prod_of_mem (fun p : ℕ => 1 + p ^ n.factorization p) htwo
  rw [prod_eq_two_mul hn, Nat.factorization_def n Nat.prime_two, Nat.add_comm 1] at hs
  have hnz : z ∣ n := (hz.dvd_mul.mp (hd.trans hs)).resolve_left
    (fun h => hne2 ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hz.ne_one))
  have hv := hz.factorization_pos_of_dvd hn.2.ne' hnz
  obtain ⟨j, hj⟩ := even_of_other_two_mod_three hn hthree hfive hz hne5 hm
  exact ⟨z, (hS z).mpr ⟨hz, hne2, (hz.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩, hd, hm⟩

theorem all_supersets_witness {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hthree : n.factorization 3 = 1) (hfive : n.factorization 5 = 1)
    (ha : 0 < padicValNat 2 n) (hfour : 4 ∣ padicValNat 2 n)
    {S : Finset ℕ} (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (N : Finset ℕ) (hsub : S ⊆ N) (hN : ∀ p ∈ N, p.Prime ∧ p ≠ 5) :
    (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z) := by
  obtain ⟨z, hz, hd⟩ := direct_repeated_prime hn hthree hfive ha hfour hS
  exact ⟨⟨z, hsub hz, hd⟩, fun p hp =>
    even_of_other_two_mod_three hn hthree hfive (hN p hp).1 (hN p hp).2⟩

end Erdos1052Parity


namespace Erdos1052RepeatedPrime

/-- Each individual factor is bounded by the product, since all factors are at least one. -/
theorem repeated_prime_lower {S : Finset ℕ}
    (hadm : ∀ z ∈ S, S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    {z : ℕ} (hz : z ∈ S) : 2101 * S.card + 6299 ≤ 4 * z := by
  let f (p : ℕ) : ℚ := (p + 1) / ((p : ℚ) - 2 - S.card)
  have hden (p : ℕ) (hp : p ∈ S) : 0 < (p : ℚ) - 2 - S.card := by
    have h : (S.card : ℚ) + 3 ≤ p := by exact_mod_cast hadm p hp
    linarith
  have hone (p : ℕ) (hp : p ∈ S) : 1 ≤ f p := by
    apply (le_div_iff₀ (hden p hp)).2
    have : 0 ≤ (S.card : ℚ) := Nat.cast_nonneg _
    linarith
  have part : f z ≤ ∏ p ∈ S, f p := by
    have hsub : {z} ⊆ S := Finset.singleton_subset_iff.mpr hz
    simpa using Finset.prod_le_prod_of_subset_of_one_le (f := f) hsub
      (fun p hp => zero_le_one.trans (hone p (hsub hp))) (fun p hp _ => hone p hp)
  have hbound : f z ≤ (2101 / 2097 : ℚ) := part.trans hprod
  have hcross := (div_le_iff₀ (hden z hz)).1 hbound
  have hrat : 2101 * (S.card : ℚ) + 6299 ≤ 4 * (z : ℚ) := by linarith
  exact_mod_cast hrat

/-- This covers every mandatory odd prime in the branch: 3, 5, 7, 19, 31, 223, 991, 1783. -/
theorem small_divisor_has_exponent_one {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ}
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm : ∀ z ∈ S, S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    {p : ℕ} (hp : p.Prime) (hod : p ≠ 2) (hsmall : p < 2100) (hdvd : p ∣ n) :
    n.factorization p = 1 := by
  have hpos := hp.factorization_pos_of_dvd hn hdvd
  by_contra hne
  have hmem : p ∈ S := (hs p).2 ⟨hp, hod, (hp.pow_dvd_iff_le_factorization hn).2 (by omega)⟩
  have hcard := Finset.card_pos.mpr ⟨p, hmem⟩
  have h := repeated_prime_lower hadm hprod hmem
  omega

end Erdos1052RepeatedPrime


namespace Erdos1052Window
open Finset

def weight (z : ℕ) : ℚ := 1 + 5 / (z : ℚ)

theorem weight_mono {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) : weight y ≤ weight x := by
  unfold weight
  have h : (5 : ℚ) / (y : ℚ) ≤ 5 / (x : ℚ) :=
    div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hx) (by exact_mod_cast hxy)
  linarith

theorem replace_smaller_factors {S R : Finset ℕ} (hc : S.card ≤ R.card) {b : ℕ}
    (hb : 0 < b) (hlo : ∀ z ∈ R, 0 < z ∧ z ≤ b)
    (hhi : ∀ z ∈ S, z ∉ R → b ≤ z) :
    (∏ z ∈ S, weight z) ≤ ∏ z ∈ R, weight z := by
  let I := S ∩ R
  have hIS : I ⊆ S := inter_subset_left
  have hIR : I ⊆ R := inter_subset_right
  have hcard : (S \ I).card ≤ (R \ I).card := by
    rw [card_sdiff_of_subset hIS, card_sdiff_of_subset hIR]
    omega
  have hpos (z : ℕ) : 0 ≤ weight z := by unfold weight; positivity
  have hbase : 1 ≤ weight b := by
    unfold weight
    have h : (0 : ℚ) ≤ 5 / b := by positivity
    linarith
  have h : (∏ z ∈ S \ I, weight z) ≤ ∏ z ∈ R \ I, weight z := calc
    _ ≤ ∏ _z ∈ S \ I, weight b := by
      apply prod_le_prod (fun z _ => hpos z)
      intro z hz
      obtain ⟨hzS, hzI⟩ := mem_sdiff.mp hz
      exact weight_mono hb (hhi z hzS fun hzR => hzI (mem_inter.mpr ⟨hzS, hzR⟩))
    _ ≤ ∏ _z ∈ R \ I, weight b := by
      simpa only [prod_const] using pow_le_pow_right₀ hbase hcard
    _ ≤ _ := by
      apply prod_le_prod (fun _ _ => hpos b)
      intro z hz
      obtain ⟨hp, hle⟩ := hlo z (mem_sdiff.mp hz).1
      exact weight_mono hp hle
  simpa only [prod_sdiff hIS, prod_sdiff hIR] using
    mul_le_mul_of_nonneg_right h (prod_nonneg (s := I) fun z _ => hpos z)

def firstTwenty : Finset ℕ :=
  {249967, 249971, 249973, 249989, 250007, 250013, 250027, 250031, 250037, 250043,
   250049, 250051, 250057, 250073, 250091, 250109, 250123, 250147, 250153, 250169}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem small_member {S : Finset ℕ} (hc : S.card ≤ 20) (hp : ∀ z ∈ S, Nat.Prime z)
    (hl : 2501 / 2500 < ∏ z ∈ S, weight z) : ∃ z ∈ S, z ≤ 249947 := by
  by_contra! hall
  have hcover (z : ℕ) (hmin : 249948 ≤ z) (hmax : z ≤ 250169) (hprime : z.Prime) :
      z ∈ firstTwenty := by
    interval_cases z <;> first | decide +kernel | norm_num1 at hprime
  have hcap : ∏ z ∈ S, weight z ≤ ∏ z ∈ firstTwenty, weight z := by
    apply replace_smaller_factors (b := 250169) (hc.trans (by decide +kernel)) (by decide)
    · decide +kernel
    · intro z hz hnot
      by_contra! hsmall
      apply hnot
      exact hcover z (hall z hz) hsmall.le (hp z hz)
  exact (not_lt_of_ge (hcap.trans (by decide +kernel))) hl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem threshold_attained :
    let S := insert 249947 (firstTwenty.erase 250169)
    S.card = 20 ∧ (∀ z ∈ S, Nat.Prime z ∧ 249947 ≤ z) ∧
      2501 / 2500 < ∏ z ∈ S, weight z := by
  dsimp only
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  intro z hz
  simp only [firstTwenty, mem_insert, mem_erase, mem_singleton] at hz
  rcases hz with rfl | ⟨hn, h⟩
  · constructor <;> norm_num1
  · rcases h with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> constructor <;> norm_num1

end Erdos1052Window
