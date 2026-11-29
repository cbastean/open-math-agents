import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-!
For a unitary perfect number with exactly four simple odd primes, those primes are
3, 5, 7 and 13. Unless the number is 87360, eleven has exponent exactly two,
sixty-one is repeated, and 61 times the binary seed divides the number. If all
repeated odd primes have even exponent the number is 87360. A pointwise bound M
on repeated seed powers forces the full binary seed to divide 65 times M factorial.

This file includes the four-prime cutoff, finite certificate, and square-product
envelope from cbastean's earlier Left to Solve work on Erdős 1052. It uses the
previously merged OMA reductions named in the imports.
-/

/-
An absolute bound for the four-simple-prime slice of Erdős 1052.
The number of repeated primes is unrestricted. We use the proved three-simple-prime
abundancy bound of OMA.R_Erdos1052_erdos_1052_R2 after removing one prime.
-/

namespace UnitaryFourSimple

open OMA.R_Erdos1052_erdos_1052_R2

theorem simple_prime_le_132 {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hfour : (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card = 4)
    (hp : p ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)) :
    p ≤ 132 := by
  obtain ⟨hpMem, hp2, hep⟩ := Finset.mem_filter.mp hp
  by_cases ha : n.factorization 2 < 5
  · have hpn := Nat.le_of_dvd hn.2 (Nat.dvd_of_mem_primeFactors hpMem)
    rcases small_two_exponent hn ha with h | h | h <;> omega
  have ha5 : 5 ≤ n.factorization 2 := by omega
  let oddPrimes := n.primeFactors.erase 2
  let rest := oddPrimes.erase p
  let term := fun q : ℕ => 1 + ((q : ℚ) ^ n.factorization q)⁻¹
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hpOdd : p ∈ oddPrimes := Finset.mem_erase.mpr ⟨hp2, hpMem⟩
  have hrest : ∀ q ∈ rest, q.Prime ∧ q ≠ 2 ∧ 0 < n.factorization q := by
    intro q hq
    obtain ⟨h2q, hqm⟩ := Finset.mem_erase.mp (Finset.mem_of_mem_erase hq : q ∈ oddPrimes)
    have hqpr := Nat.prime_of_mem_primeFactors hqm
    exact ⟨hqpr, h2q, hqpr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hqm)⟩
  have hremSet : rest.filter (fun q => n.factorization q = 1) =
      (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).erase p := by
    ext q
    simp [rest, oddPrimes]
    tauto
  have hcard := Finset.card_erase_add_one hp
  have hfew : (rest.filter (fun q => n.factorization q = 1)).card ≤ 3 := by
    rw [hremSet]
    omega
  have hrestProd : (∏ q ∈ rest, term q) ≤ 256 / 133 := few_simple_odd_product hrest hfew
  have hsum := (sum_udiv_of_isUnitaryPerfect hn).2
  rw [sum_udiv_eq_prod hn.2.ne'] at hsum
  have hnum : (∏ q ∈ n.primeFactors, (1 + (q : ℚ) ^ n.factorization q)) = 2*n := by
    exact_mod_cast hsum
  have hden : (∏ q ∈ n.primeFactors, (q : ℚ) ^ n.factorization q) = n := by
    exact_mod_cast prod_primeFactors_pow_self hn.2.ne'
  have hquot : ∀ q ∈ n.primeFactors, term q =
      (1 + (q : ℚ) ^ n.factorization q) / ((q : ℚ) ^ n.factorization q) := by
    intro q hq
    have hq0 : 0 < (q : ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).pos
    dsimp [term]
    field_simp
    ring
  have hratio : (∏ q ∈ n.primeFactors, term q) = 2 := by
    rw [Finset.prod_congr rfl hquot, Finset.prod_div_distrib, hnum, hden]
    have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.2.ne'
    field_simp
  rw [← Finset.mul_prod_erase n.primeFactors term h2] at hratio
  change term 2 * (∏ q ∈ oddPrimes, term q) = 2 at hratio
  rw [← Finset.mul_prod_erase oddPrimes term hpOdd] at hratio
  have heven : term 2 ≤ 33/32 := by
    have h := inv_anti₀ (by norm_num : (0 : ℚ) < 2^5)
      (pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℚ)) ha5)
    norm_num at h
    dsimp [term]
    norm_num
    linarith
  have htp : term p = 1 + (p : ℚ)⁻¹ := by simp [term, hep]
  have hterm : ∀ q, 0 ≤ term q := fun q => by dsimp [term]; positivity
  have hother : 0 ≤ ∏ q ∈ rest, term q := Finset.prod_nonneg fun q _ => hterm q
  have hprod := mul_le_mul heven
    (mul_le_mul_of_nonneg_left hrestProd (hterm p))
    (mul_nonneg (hterm p) hother) (by norm_num : 0 ≤ (33/32 : ℚ))
  change term 2 * (term p * (∏ q ∈ rest, term q)) = 2 at hratio
  rw [hratio, htp] at hprod
  have hp0 : (0 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hpMem).pos
  have hbound : (p : ℚ) ≤ 132 := by
    field_simp at hprod
    linarith
  exact_mod_cast hbound

end UnitaryFourSimple

/- Divisibility and support facts for the four-simple-prime certificate. -/

namespace UnitaryFourAdapter

open OMA.R_Erdos1052_erdos_1052_R2

def simple (n : ℕ) := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)

theorem shift_dvd_double {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ simple n, (p+1)) ∣ 2*n := by
  have hprod := (sum_udiv_of_isUnitaryPerfect hn).2
  rw [sum_udiv_eq_prod hn.2.ne'] at hprod
  have hEq : (∏ p ∈ simple n, (p+1)) =
      ∏ p ∈ simple n, (1 + p ^ n.factorization p) := by
    apply Finset.prod_congr rfl
    intro p hp
    simp [(Finset.mem_filter.mp hp).2.2, Nat.add_comm]
  rw [hEq, ← hprod]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)

theorem no_simple_square {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ simple n) : ¬ p*p ∣ ∏ q ∈ simple n, (q+1) := by
  rintro hd
  obtain ⟨hmem, hne, hexp⟩ := Finset.mem_filter.mp hp
  have hprime := Nat.prime_of_mem_primeFactors hmem
  have hpos : 2*n ≠ 0 := Nat.mul_ne_zero (by decide) hn.2.ne'
  have hv := ((Nat.factorization_le_iff_dvd
    (Nat.mul_ne_zero hprime.ne_zero hprime.ne_zero) hpos).mpr
      (hd.trans (shift_dvd_double hn))) p
  have htwo : (2 : ℕ).factorization p = 0 := by
    by_contra h
    exact hne (Nat.prime_two.eq_of_factorization_pos h).symm
  rw [Nat.factorization_mul hprime.ne_zero hprime.ne_zero,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
    Finsupp.add_apply, hprime.factorization_self, htwo, hexp] at hv
  omega

theorem two_exponent_ge_five {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hfour : (simple n).card = 4) : 5 ≤ n.factorization 2 := by
  by_contra! ha
  rcases small_two_exponent hn ha with h | h | h <;> subst n
  all_goals
    revert hfour
    decide +kernel

theorem two_exponent_ge_six {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hd : 128 ∣ ∏ q ∈ simple n, (q+1)) : 6 ≤ n.factorization 2 := by
  have hpos : 2*n ≠ 0 := Nat.mul_ne_zero (by decide) hn.2.ne'
  have hv := ((Nat.factorization_le_iff_dvd (by decide : (128 : ℕ) ≠ 0) hpos).mpr
    (hd.trans (shift_dvd_double hn))) 2
  rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self, show (128 : ℕ).factorization 2 = 7 by decide +kernel] at hv
  omega

end UnitaryFourAdapter

/- A four-prime interval certificate for Erdős problem 1052. -/
namespace FourPrimeCertificate

private def candidates := (Finset.range 133).filter fun p => p.Prime ∧ p ≠ 2

private def P (S : Finset ℕ) := ∏ q ∈ S, (q+1)

private def budget (S : Finset ℕ) : Prop :=
  let A := if 128 ∣ P S then 65 else 33
  let D := if 128 ∣ P S then 64 else 32
  2*100*D*(∏ q ∈ S, (q^2+1)) ≤ 123*A*(∏ q ∈ S, (q^2+q))

private instance (S : Finset ℕ) : Decidable (budget S) := by unfold budget; infer_instance

-- powersetCard directly generates four-element combinations; it does not build the
-- full powerset of the 31 odd primes below 133.
set_option maxRecDepth 150000 in
set_option maxHeartbeats 8000000 in
private theorem certificate :
    ∀ S ∈ candidates.powersetCard 4, budget S → (∀ q ∈ S, ¬ q*q ∣ P S) →
      S = {3,5,7,13} ∨ S = {3,5,7,19} := by decide +kernel

theorem classify (S : Finset ℕ) (hcard : S.card = 4)
    (hprime : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≤ 132)
    (hsquare : ∀ p ∈ S, ¬ p*p ∣ ∏ q ∈ S, (q+1))
    (hbudget : let P := ∏ q ∈ S, (q+1)
               let A := if 128 ∣ P then 65 else 33
               let D := if 128 ∣ P then 64 else 32
               2*100*D*(∏ q ∈ S, (q^2+1)) ≤ 123*A*(∏ q ∈ S, (q^2+q))) :
    S = {3,5,7,13} ∨ S = {3,5,7,19} := by
  apply certificate S (Finset.mem_powersetCard.mpr ⟨?_, hcard⟩) hbudget hsquare
  intro q hq
  obtain ⟨hp, h2, hle⟩ := hprime q hq
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, h2⟩

end FourPrimeCertificate

/- A rational upper bound for the contribution of odd prime powers to unitary abundancy. -/

namespace UnitaryEnvelope

open OMA.R_Erdos1052_erdos_1052_R2

private theorem square_bound (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2) :
    (∏ p ∈ T, (1 + ((p : ℚ)^2)⁻¹)) ≤ 123/100 := by
  let low : Finset ℕ := {3,5,7,11,13,17,19,23}
  have hsmall : ∀ j : Fin 29, j.val.Prime → j.val ≠ 2 → j.val ∈ low := by
    decide +kernel
  have hlo : (∏ p ∈ T ∩ low, (1 + ((p : ℚ)^2)⁻¹)) ≤ ∏ p ∈ low, (1 + ((p : ℚ)^2)⁻¹) :=
    Finset.prod_le_prod_of_subset_of_one_le Finset.inter_subset_right
      (fun _ _ => by positivity) (fun _ _ _ => le_add_of_nonneg_right (by positivity))
  have hhi := odd_square_tail (T \ low) 29 (by decide) (by
    intro p hp
    obtain ⟨hpT, hnot⟩ := Finset.mem_sdiff.mp hp
    refine ⟨?_, (hT p hpT).1.odd_of_ne_two (hT p hpT).2⟩
    by_contra! h
    exact hnot (hsmall ⟨p,h⟩ (hT p hpT).1 (hT p hpT).2))
  have htail : (∏ p ∈ T \ low, (1 + ((p : ℚ)^2)⁻¹)) ≤ 56/55 := by
    norm_num at hhi ⊢
    exact hhi
  rw [← Finset.prod_inter_mul_prod_sdiff T low]
  refine (mul_le_mul hlo htail (Finset.prod_nonneg (fun _ _ => by positivity))
    (Finset.prod_nonneg (fun _ _ => by positivity))).trans ?_
  norm_num [low]

theorem abundance_test {n A D : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2 : 2 ∈ n.primeFactors) (hD : 0 < D)
    (hseed : 1 + ((2:ℚ)^n.factorization 2)⁻¹ ≤ (A:ℚ)/D) :
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    2*100*D*(∏ p ∈ S, (p^2+1)) ≤ 123*A*(∏ p ∈ S, (p^2+p)) := by
  let T := n.primeFactors.erase 2
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let e := n.factorization
  let N : ℚ := ∏ p ∈ S, ((p:ℚ)^2+p)
  let B : ℚ := ∏ p ∈ S, ((p:ℚ)^2+1)
  have hprim : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ 0 < e p := by
    intro p hp
    obtain ⟨hneq, hmem⟩ := Finset.mem_erase.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hmem
    exact ⟨hprime, hneq, hprime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hmem)⟩
  let extra := fun p : ℕ => if e p = 1 then ((p:ℚ)^2+p)/((p:ℚ)^2+1) else 1
  have hfilt : T.filter (fun p => e p = 1) = S := by
    ext p
    simp [T,S,e]
    tauto
  have hextra : (∏ p ∈ T, extra p) = N/B := by
    simp only [extra, Finset.prod_ite, Finset.prod_const_one, mul_one, hfilt,
      Finset.prod_div_distrib, N, B]
  have hpoint : ∀ p ∈ T, (1 + ((p:ℚ)^e p)⁻¹) ≤ extra p * (1 + ((p:ℚ)^2)⁻¹) := by
    intro p hp
    have hp0 : 0 < (p:ℚ) := by exact_mod_cast (hprim p hp).1.pos
    by_cases he : e p = 1
    · apply le_of_eq
      simp only [extra, he, if_true, pow_one]
      field_simp
    · have he2 : 2 ≤ e p := by have := (hprim p hp).2.2; omega
      have hp1 : 1 ≤ (p:ℚ) := by exact_mod_cast (hprim p hp).1.one_le
      simpa [extra, he] using add_le_add_left (inv_anti₀ (sq_pos_of_pos hp0)
        (pow_le_pow_right₀ hp1 he2)) (1:ℚ)
  have hodd : (∏ p ∈ T, (1 + ((p:ℚ)^e p)⁻¹)) ≤ (N/B)*(123/100) := by
    calc
      _ ≤ ∏ p ∈ T, extra p * (1 + ((p:ℚ)^2)⁻¹) :=
        Finset.prod_le_prod (fun _ _ => by positivity) hpoint
      _ = _ := Finset.prod_mul_distrib
      _ ≤ _ := by
        rw [hextra]
        exact mul_le_mul_of_nonneg_left (square_bound T (fun p hp => ⟨(hprim p hp).1,(hprim p hp).2.1⟩))
          (by dsimp [N,B]; positivity)
  have hsum := (sum_udiv_of_isUnitaryPerfect hn).2
  rw [sum_udiv_eq_prod hn.2.ne'] at hsum
  have hnum : (∏ p ∈ n.primeFactors, (1 + (p:ℚ)^e p)) = 2*n := by exact_mod_cast hsum
  have hden : (∏ p ∈ n.primeFactors, (p:ℚ)^e p) = n := by
    exact_mod_cast prod_primeFactors_pow_self hn.2.ne'
  have hquot : ∀ p ∈ n.primeFactors, 1 + ((p:ℚ)^e p)⁻¹ =
      (1 + (p:ℚ)^e p) / ((p:ℚ)^e p) := by
    intro p hp
    have hp0 : 0 < (p:ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    field_simp
    ring
  have hratio : (∏ p ∈ n.primeFactors, (1 + ((p:ℚ)^e p)⁻¹)) = 2 := by
    rw [Finset.prod_congr rfl hquot, Finset.prod_div_distrib, hnum, hden]
    have hn0 : (n:ℚ) ≠ 0 := by exact_mod_cast hn.2.ne'
    field_simp
  rw [← Finset.mul_prod_erase n.primeFactors (fun p => 1 + ((p:ℚ)^e p)⁻¹) h2] at hratio
  have hcompare := mul_le_mul hseed hodd
    (Finset.prod_nonneg (fun _ _ => by positivity)) (show 0 ≤ (A:ℚ)/D by positivity)
  change (1 + ((2:ℚ)^e 2)⁻¹) * (∏ p ∈ T, (1 + ((p:ℚ)^e p)⁻¹)) = 2 at hratio
  rw [hratio] at hcompare
  have hB : 0 < B := Finset.prod_pos fun _ _ => by positivity
  have hDq : 0 < (D:ℚ) := by exact_mod_cast hD
  have hfinal : 2*100*(D:ℚ)*B ≤ 123*(A:ℚ)*N := by
    field_simp at hcompare
    linarith only [hcompare]
  dsimp [B,N] at hfinal
  exact_mod_cast hfinal

end UnitaryEnvelope

/- The four simple odd primes are uniquely determined, using a sharper repeated-factor bound. -/

namespace FourSeed

open OMA.R_Erdos1052_erdos_1052_R2
open UnitaryFourAdapter

def repeated (n : ℕ) := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)

def quad (p : ℕ) : ℚ := 1 + ((p:ℚ)^2)⁻¹

def term (n p : ℕ) : ℚ := 1 + ((p : ℚ)^n.factorization p)⁻¹

def unit (p : ℕ) : ℚ := 1 + (p:ℚ)⁻¹

theorem repeated_data {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p ∈ repeated n) :
    p.Prime ∧ p ≠ 2 ∧ 2 ≤ n.factorization p ∧ p ∉ simple n := by
  obtain ⟨hm,h2,he⟩ := Finset.mem_filter.mp hp
  have hpr := Nat.prime_of_mem_primeFactors hm
  have hpos := hpr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hm)
  exact ⟨hpr,h2,by omega,fun h => he (Finset.mem_filter.mp h).2.2⟩

theorem balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∈ n.primeFactors) :
    term n 2 * ((∏ p ∈ simple n, unit p)*(∏ p ∈ repeated n, term n p)) = 2 := by
  let O := n.primeFactors.erase 2
  have hs : simple n ⊆ O := by
    intro p hp
    obtain ⟨hm,hp2,_⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_erase.mpr ⟨hp2,hm⟩
  have hr : O \ simple n = repeated n := by
    ext p
    simp [O,repeated,simple]
    tauto
  have hsum := (sum_udiv_of_isUnitaryPerfect hn).2
  rw [sum_udiv_eq_prod hn.2.ne'] at hsum
  have hnum : (∏ q ∈ n.primeFactors, (1 + (q : ℚ) ^ n.factorization q)) = 2*n := by exact_mod_cast hsum
  have hden : (∏ q ∈ n.primeFactors, (q : ℚ) ^ n.factorization q) = n := by
    exact_mod_cast prod_primeFactors_pow_self hn.2.ne'
  have hquot : ∀ q ∈ n.primeFactors, term n q = (1 + (q : ℚ)^n.factorization q) / ((q : ℚ)^n.factorization q) := by
    intro q hq
    have hq0 : 0 < (q : ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).pos
    dsimp [term]
    field_simp
    ring
  have hratio : (∏ q ∈ n.primeFactors, term n q) = 2 := by
    rw [Finset.prod_congr rfl hquot, Finset.prod_div_distrib, hnum, hden]
    have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.2.ne'
    field_simp
  rw [← Finset.mul_prod_erase n.primeFactors (term n) h2] at hratio
  change term n 2 * (∏ p ∈ O, term n p) = 2 at hratio
  rw [← Finset.prod_sdiff hs, hr, mul_comm (∏ p ∈ repeated n, term n p)] at hratio
  have heq := Finset.prod_congr (s₁ := simple n) rfl (fun p (hp : p ∈ simple n) =>
    show term n p = unit p by simp [term,unit,(Finset.mem_filter.mp hp).2.2])
  rwa [heq] at hratio

theorem seed_bound {n k : ℕ} (ha : k ≤ n.factorization 2) :
    term n 2 ≤ 1 + ((2:ℚ)^k)⁻¹ := by
  exact add_le_add_right (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num : 1≤(2:ℚ)) ha)) 1

theorem repeat_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (low : Finset ℕ)
    (hsmall : ∀ p ∈ repeated n, p < 151 → p ∈ low) :
    (∏ p ∈ repeated n, term n p) ≤ (∏ p ∈ low, quad p)*(300/299) := by
  let R := repeated n
  have hquad : (∏ p ∈ R, term n p) ≤ ∏ p ∈ R, quad p := by
    refine Finset.prod_le_prod (fun p _ => by unfold term; positivity) ?_
    intro p hp
    have hd := repeated_data hn hp
    have hp0 : 0 < (p:ℚ) := by exact_mod_cast hd.1.pos
    apply add_le_add_right
    exact inv_anti₀ (sq_pos_of_pos hp0) (pow_le_pow_right₀ (by exact_mod_cast hd.1.one_le) hd.2.2.1)
  have hlo : (∏ p ∈ R ∩ low, quad p) ≤ ∏ p ∈ low, quad p :=
    Finset.prod_le_prod_of_subset_of_one_le Finset.inter_subset_right
      (fun p _ => by unfold quad; positivity) (fun p _ _ => le_add_of_nonneg_right (by positivity))
  have hhi := odd_square_tail (R \ low) 151 (by decide) (by
    intro p hp
    obtain ⟨hr,hnot⟩ := Finset.mem_sdiff.mp hp
    exact ⟨by by_contra! h; exact hnot (hsmall p hr h),
      (repeated_data hn hr).1.odd_of_ne_two (repeated_data hn hr).2.1⟩)
  have htail : (∏ p ∈ R \ low, quad p) ≤ 300/299 := by norm_num at hhi ⊢; exact hhi
  apply hquad.trans
  rw [← Finset.prod_inter_mul_prod_sdiff R low]
  exact mul_le_mul hlo htail (Finset.prod_nonneg (fun p _ => by unfold quad; positivity))
    (Finset.prod_nonneg (fun p _ => by unfold quad; positivity))

theorem two_mem {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h4 : (simple n).card = 4) :
    2 ∈ n.primeFactors := by
  have ha := two_exponent_ge_five hn h4
  rw [← Nat.support_factorization, Finsupp.mem_support_iff]
  omega

theorem candidates {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h4 : (simple n).card = 4) :
    simple n = {3,5,7,13} ∨ simple n = {3,5,7,19} := by
  apply FourPrimeCertificate.classify (simple n) h4
  · intro p hp
    obtain ⟨hm, hne, _⟩ := Finset.mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hm, hne, UnitaryFourSimple.simple_prime_le_132 hn h4 hp⟩
  · intro p hp
    exact no_simple_square hn hp
  · dsimp only
    by_cases hd : 128 ∣ ∏ p ∈ simple n, (p+1)
    · simp only [if_pos hd]
      apply UnitaryEnvelope.abundance_test (A := 65) (D := 64) hn (two_mem hn h4) (by decide)
      have h := seed_bound (two_exponent_ge_six hn hd)
      norm_num [term] at h ⊢
      exact h
    · simp only [if_neg hd]
      apply UnitaryEnvelope.abundance_test (A := 33) (D := 32) hn (two_mem hn h4) (by decide)
      have h := seed_bound (two_exponent_ge_five hn h4)
      norm_num [term] at h ⊢
      exact h

theorem simple_eq {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h4 : (simple n).card = 4) :
    simple n = {3,5,7,13} := by
  rcases candidates hn h4 with hs | hs
  · exact hs
  let low : Finset ℕ := {11,13,17,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149}
  have hlist : ∀ j : Fin 151, j.val.Prime → j.val ≠ 2 →
      j.val ∉ ({3,5,7,19}:Finset ℕ) → j.val ∈ low := by decide +kernel
  have hr := repeat_bound hn low (by
    intro p hp ht
    have hd := repeated_data hn hp
    exact hlist ⟨p,ht⟩ hd.1 hd.2.1 (hs ▸ hd.2.2.2))
  have hbound : (∏ p ∈ low, quad p)*(300/299) ≤ 10306/10000 := by decide +kernel
  have hd : 256 ∣ 2*n := by
    apply dvd_trans _ (shift_dvd_double hn)
    rw [hs]
    decide +kernel
  have hv := ((Nat.factorization_le_iff_dvd (by decide : (256 : ℕ) ≠ 0)
      (Nat.mul_ne_zero (by decide) hn.2.ne')).mpr hd) 2
  rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self,show (256:ℕ).factorization 2=8 by decide +kernel] at hv
  have hb := seed_bound (by omega : 7 ≤ n.factorization 2)
  have H := balance hn (two_mem hn h4)
  rw [hs] at H
  norm_num [unit] at H
  have hle := mul_le_mul hb (mul_le_mul_of_nonneg_left (hr.trans hbound) (by norm_num :
    0 ≤ (2560:ℚ)/1330)) (by unfold term; positivity) (by norm_num)
  norm_num at hb hle
  nlinarith

end FourSeed

/- The four-simple branch has either the known value or an odd-exponent repeated source. -/

namespace FourSeed

open OMA.R_Erdos1052_erdos_1052_R2
open UnitaryFourAdapter
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (mod_four_of_dvd_one_add_pow_even)

theorem exponent_even {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h4 : (simple n).card = 4) :
    Even (n.factorization 2) := by
  have hs := simple_eq hn h4
  have h2 := two_mem hn h4
  have hex : ∀ p ∈ simple n, 1+p^n.factorization p = p+1 := fun p hp => by
    simp [(Finset.mem_filter.mp hp).2.2,Nat.add_comm]
  have subs : insert 2 (simple n) ⊆ n.primeFactors := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl|hm
    · exact h2
    · exact (Finset.mem_filter.mp hm).1
  have hprod := (sum_udiv_of_isUnitaryPerfect hn).2
  rw [sum_udiv_eq_prod hn.2.ne'] at hprod
  have hd := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1+p^n.factorization p) subs
  have hnot : 2 ∉ simple n := by simp [simple]
  rw [Finset.prod_insert hnot,Finset.prod_congr rfl hex,hprod,hs] at hd
  norm_num at hd
  by_contra! h
  have hodd : Odd (n.factorization 2) := Nat.not_even_iff_odd.mp h
  have hthree : 3 ∣ 1+2^n.factorization 2 := by
    have hd' := hodd.nat_add_dvd_pow_add_pow 2 1
    simpa [Nat.add_comm] using hd'
  have h9 : 9 ∣ 2*n :=
    (show 9 ∣ (1+2^n.factorization 2)*2688 from Nat.mul_dvd_mul hthree (by decide : 3 ∣ 2688)).trans hd
  have h3 : 3 ∈ simple n := by rw [hs]; decide
  have hv := ((Nat.factorization_le_iff_dvd (by decide : (9:ℕ)≠0)
    (Nat.mul_ne_zero (by decide) hn.2.ne')).mpr h9) 3
  rw [Nat.factorization_mul (by decide : (2:ℕ)≠0) hn.2.ne',Finsupp.add_apply,
    (Finset.mem_filter.mp h3).2.2] at hv
  norm_num at hv
  have : (9:ℕ).factorization 3 = 2 := by decide +kernel
  omega

theorem seed_prime_one_mod_four {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h4 : (simple n).card = 4) (hp : p ∈ repeated n) (hd : p ∣ 2^n.factorization 2+1) :
    p % 4 = 1 :=
  mod_four_of_dvd_one_add_pow_even (repeated_data hn hp).1 (repeated_data hn hp).2.1
    (exponent_even hn h4) (by simpa [Nat.add_comm] using hd)

theorem source_odd {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h4 : (simple n).card = 4)
    (hp : p ∈ repeated n) (h3 : p % 4 = 3) :
    ∃ q ∈ repeated n, Odd (n.factorization q) ∧ p ∣ 1+q^n.factorization q := by
  have hpd := repeated_data hn hp
  have hs := simple_eq hn h4
  have hd := (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1).mul_left 2
  have hprod := (sum_udiv_of_isUnitaryPerfect hn).2
  rw [sum_udiv_eq_prod hn.2.ne'] at hprod
  rw [← hprod] at hd
  obtain ⟨q,hq,hdiv⟩ := (Prime.dvd_finsetProd_iff hpd.1.prime (fun q : ℕ => 1+q^n.factorization q)).mp hd
  have hodd : Odd (n.factorization q) := by
    apply Nat.not_even_iff_odd.mp
    intro hev
    have := mod_four_of_dvd_one_add_pow_even hpd.1 hpd.2.1 hev hdiv
    omega
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hodd) (exponent_even hn h4)
  refine ⟨q,Finset.mem_filter.mpr ⟨hq,hq2,?_⟩,hodd,hdiv⟩
  intro hqe
  have hmem : q ∈ simple n := Finset.mem_filter.mpr ⟨hq,hq2,hqe⟩
  rw [hqe,pow_one,Nat.add_comm] at hdiv
  have hpD : p ∣ ∏ q ∈ simple n, (q+1) := hdiv.trans (Finset.dvd_prod_of_mem (fun q : ℕ => q+1) hmem)
  rw [hs] at hpD
  norm_num at hpD
  have hfac : (2688:ℕ).primeFactors = {2,3,7} := by decide +kernel
  have hhit := Nat.mem_primeFactors.mpr ⟨hpd.1,hpD,(by decide : (2688:ℕ)≠0)⟩
  rw [hfac] at hhit
  simp only [Finset.mem_insert,Finset.mem_singleton] at hhit
  have hns := hpd.2.2.2
  rw [hs] at hns
  rcases hhit with h | h | h
  · exact hpd.2.1 h
  · exact hns (by simp [h])
  · exact hns (by simp [h])

theorem small_binary_eq {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h4 : (simple n).card = 4)
    (ha : n.factorization 2 = 6) : n = 87360 := by
  have hs := simple_eq hn h4
  have hratio := balance hn (two_mem hn h4)
  rw [hs] at hratio
  have hP : (∏ p ∈ repeated n, term n p) = 1 := by
    norm_num [unit,term,ha] at hratio
    unfold term
    linarith
  have hR : repeated n = ∅ := by
    by_contra! h
    have hi := Finset.prod_lt_prod_of_nonempty (f := fun _ : ℕ => (1:ℚ))
      (g := term n) (fun _ _ => zero_lt_one) (fun p hp => by
        have hp0 : 0<(p:ℚ) := by exact_mod_cast (repeated_data hn hp).1.pos
        unfold term
        exact lt_add_of_pos_right _ (by positivity)) h
    simp [hP] at hi
  have hfac : n.primeFactors = insert 2 (simple n) := by
    ext p
    by_cases h2 : p=2
    · subst p
      simp [two_mem hn h4]
    · simp only [Finset.mem_insert,h2,false_or]
      constructor
      · intro hp
        refine Finset.mem_filter.mpr ⟨hp,h2,?_⟩
        by_contra he
        have hr : p ∈ repeated n := Finset.mem_filter.mpr ⟨hp,h2,he⟩
        simp [hR] at hr
      · exact fun hp => (Finset.mem_filter.mp hp).1
  have h := Nat.prod_primeFactors_pow_factorization hn.2.ne'
  have hnot : 2 ∉ simple n := by simp [simple]
  rw [hfac, Finset.prod_insert hnot,ha] at h
  have hpw := Finset.prod_congr (s₁ := simple n) rfl (fun p (hp : p∈simple n) =>
    show p^n.factorization p=p by rw [(Finset.mem_filter.mp hp).2.2,pow_one])
  rw [hpw,hs] at h
  norm_num at h
  exact h

theorem small_receiver {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h4 : (simple n).card = 4) :
    n = 87360 ∨ ∃ p ∈ repeated n, p<151 ∧ p%4=3 := by
  by_cases ha : n.factorization 2 = 6
  · exact Or.inl (small_binary_eq hn h4 ha)
  right
  have he := exponent_even hn h4
  have hg := two_exponent_ge_five hn h4
  have ha8 : 8 ≤ n.factorization 2 := by obtain ⟨j,hj⟩ := he; omega
  by_contra! hnos
  let low : Finset ℕ := {17,29,37,41,53,61,73,89,97,101,109,113,137,149}
  have hlist : ∀ p : Fin 151, p.val.Prime → p.val ≠ 2 → p.val ∉ ({3,5,7,13}:Finset ℕ) →
      p.val % 4 ≠ 3 → p.val ∈ low := by decide +kernel
  have hs := simple_eq hn h4
  have hr := repeat_bound hn low (by
    intro p hp ht
    have hd := repeated_data hn hp
    exact hlist ⟨p,ht⟩ hd.1 hd.2.1 (hs ▸ hd.2.2.2) (hnos p hp ht))
  have hbound : (∏ p ∈ low, quad p)*(300/299) ≤ 1011/1000 := by decide +kernel
  have hb := seed_bound ha8
  have H := balance hn (two_mem hn h4)
  rw [hs] at H
  norm_num [unit] at H
  have hle := mul_le_mul hb (mul_le_mul_of_nonneg_left (hr.trans hbound) (by norm_num :
    0 ≤ (128:ℚ)/65)) (by unfold term; positivity) (by norm_num)
  norm_num at hle
  nlinarith

theorem even_repeated_classification {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h4 : (simple n).card = 4) (he : ∀ p ∈ repeated n, Even (n.factorization p)) : n=87360 := by
  rcases small_receiver hn h4 with h | ⟨p,hp,_,h3⟩
  · exact h
  obtain ⟨q,hq,hodd,_⟩ := source_odd hn h4 hp h3
  exact ((Nat.not_even_iff_odd.mpr hodd) (he q hq)).elim

end FourSeed

/- A uniform bound on repeated seed powers is equivalent to a bounded binary exponent on the four-simple branch. -/

namespace FourSeed

open OMA.R_Erdos1052_erdos_1052_R2
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (mod_four_of_dvd_one_add_pow_even)
open UnitaryFourAdapter

def seed (n : ℕ) := 2^n.factorization 2 + 1

def powers_bounded_at (n M : ℕ) := ∀ p ∈ repeated n, p ∣ seed n →
  p ^ min (n.factorization p) ((seed n).factorization p) ≤ M

theorem seed_dvd_n {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h4 : (simple n).card = 4) :
    seed n ∣ n := by
  have h := (sum_udiv_of_isUnitaryPerfect hn).2
  rw [sum_udiv_eq_prod hn.2.ne'] at h
  have hd := Finset.dvd_prod_of_mem (fun p : ℕ => 1+p^n.factorization p) (two_mem hn h4)
  have hg := two_exponent_ge_five hn h4
  have hodd : Odd (seed n) := (Even.pow_of_ne_zero (by decide : Even (2:ℕ)) (by omega :
    n.factorization 2 ≠ 0)).add_one
  apply (Nat.coprime_two_right.mpr hodd).dvd_of_dvd_mul_left
  simpa [seed,Nat.add_comm,h] using hd

theorem seed_dvd_factorial {n M : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h4 : (simple n).card = 4) (hM : powers_bounded_at n M) :
    seed n ∣ 65 * M.factorial := by
  have hs := simple_eq hn h4
  have hd := seed_dvd_n hn h4
  have hz : seed n ≠ 0 := by unfold seed; positivity
  have hfz : 65*M.factorial ≠ 0 := by positivity
  apply (Nat.factorization_le_iff_dvd hz hfz).mp
  intro p
  by_cases hp : p ∈ (seed n).primeFactors
  · obtain ⟨hpr,hdiv,_⟩ := Nat.mem_primeFactors.mp hp
    have hg := two_exponent_ge_five hn h4
    have hodd : Odd (seed n) := (Even.pow_of_ne_zero (by decide : Even (2:ℕ)) (by omega :
      n.factorization 2 ≠ 0)).add_one
    have h2 : p ≠ 2 := by
      rintro rfl
      exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr hdiv)
    have he := (Nat.factorization_le_iff_dvd hz hn.2.ne').mpr hd p
    apply (hpr.pow_dvd_iff_le_factorization hfz).mp
    by_cases hpS : p ∈ simple n
    · have h1 := (Finset.mem_filter.mp hpS).2.2
      have hpos := hpr.factorization_pos_of_dvd hz hdiv
      have hpow : (seed n).factorization p=1 := by omega
      rw [hpow,pow_one]
      refine dvd_mul_of_dvd_left ?_ _
      have hfour := mod_four_of_dvd_one_add_pow_even hpr h2 (exponent_even hn h4)
        (show p ∣ 1+2^n.factorization 2 by simpa [seed,Nat.add_comm] using hdiv)
      rw [hs] at hpS
      simp only [Finset.mem_insert,Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl
      · norm_num at hfour
      · decide
      · norm_num at hfour
      · decide
    · have hm := Nat.mem_primeFactors.mpr ⟨hpr,hdiv.trans hd,hn.2.ne'⟩
      have hr : p ∈ repeated n := Finset.mem_filter.mpr ⟨hm,h2,fun hex =>
        hpS (Finset.mem_filter.mpr ⟨hm,h2,hex⟩)⟩
      have hb := hM p hr hdiv
      rw [min_eq_right he] at hb
      exact dvd_mul_of_dvd_right (Nat.dvd_factorial (pow_pos hpr.pos _) hb) _
  · have he : (seed n).factorization p=0 := Finsupp.notMem_support_iff.mp hp
    simp [he]

theorem bound_iff {P : ℕ → Prop} :
    (∃ M : ℕ, ∀ n, Erdos1052.IsUnitaryPerfect n → (simple n).card = 4 → P n → powers_bounded_at n M) ↔
    (∃ A : ℕ, ∀ n, Erdos1052.IsUnitaryPerfect n → (simple n).card = 4 → P n → n.factorization 2 ≤ A) := by
  constructor
  · rintro ⟨M,h⟩
    refine ⟨65*M.factorial,fun n hn hf hp => ?_⟩
    have hd := seed_dvd_factorial hn hf (h n hn hf hp)
    have hle := Nat.le_of_dvd (by positivity : 0<65*M.factorial) hd
    have hlt : n.factorization 2 < 2^n.factorization 2 := Nat.lt_two_pow_self
    dsimp [seed] at hle
    omega
  · rintro ⟨A,h⟩
    refine ⟨2^A+1,fun n hn hf hp p hpR _ => ?_⟩
    have hpr := (repeated_data hn hpR).1
    have hz : seed n ≠ 0 := by unfold seed; positivity
    have hd := (hpr.pow_dvd_iff_le_factorization hz).mpr (min_le_right (n.factorization p) ((seed n).factorization p))
    have hl := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hd
    exact hl.trans (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide : 0<2) (h n hn hf hp)) 1)

end FourSeed

/- Any additional four-simple solution has a repeated 11, 19, or 23, outside its binary seed. -/

namespace FourSeed

open UnitaryFourAdapter OMA.R_Erdos1052_erdos_1052_R2

theorem repeat_card {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h4 : (simple n).card = 4) :
    (repeated n).card+6 ≤ n.factorization 2 := by
  let f := fun p : ℕ => 1+p^n.factorization p
  have hs := simple_eq hn h4
  have hd : Disjoint (simple n) (repeated n) := Finset.disjoint_left.mpr (fun _ hp hr => (repeated_data hn hr).2.2.2 hp)
  have hsub : simple n ∪ repeated n ⊆ n.primeFactors := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h <;> exact (Finset.mem_filter.mp h).1
  have hprod := (sum_udiv_of_isUnitaryPerfect hn).2
  rw [sum_udiv_eq_prod hn.2.ne'] at hprod
  have hpart := Finset.prod_dvd_prod_of_subset _ _ f hsub
  rw [Finset.prod_union hd] at hpart
  have hsimple : (∏ p ∈ simple n, f p) = 2688 := by
    have he := Finset.prod_congr (s₁:=simple n) rfl (fun p (hp : p∈simple n) =>
      show f p=p+1 by simp [f,(Finset.mem_filter.mp hp).2.2,Nat.add_comm])
    rw [he,hs]
    decide
  have heven : ∀ p ∈ repeated n, 2 ∣ f p := by
    intro p hp
    have hd := repeated_data hn hp
    have hv : Odd (p^n.factorization p) := (hd.1.odd_of_ne_two hd.2.1).pow
    exact even_iff_two_dvd.mp (by simpa [f,Nat.add_comm] using hv.add_one)
  have hpow : 2^(repeated n).card ∣ ∏ p ∈ repeated n, f p := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ heven
  have hs128 : 2^7 ∣ ∏ p ∈ simple n, f p := hsimple ▸ (by decide : 2^7 ∣ 2688)
  have hfull : 2^(7+(repeated n).card) ∣ 2*n := by
    rw [pow_add,← hprod]
    exact (Nat.mul_dvd_mul hs128 hpow).trans hpart
  have hv := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.mul_ne_zero (by decide) hn.2.ne')).mp hfull
  rw [Nat.factorization_mul (by decide : (2:ℕ)≠0) hn.2.ne',Finsupp.add_apply,Nat.prime_two.factorization_self] at hv
  omega

private theorem cap {p b n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p∈repeated n)
    (hb : 0<b) (hle : b≤p) : term n p ≤ quad b := by
  have hpd := repeated_data hn hp
  have hp1 : (1:ℚ)≤p := by exact_mod_cast hpd.1.one_le
  have hb' : (0:ℚ)<b := by exact_mod_cast hb
  have hl : (b:ℚ)≤p := by exact_mod_cast hle
  apply add_le_add_right
  apply inv_anti₀ (sq_pos_of_pos hb')
  exact (pow_le_pow_left₀ hb'.le hl 2).trans (pow_le_pow_right₀ hp1 hpd.2.2.1)

theorem not_eight {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h4 : (simple n).card = 4) :
    n.factorization 2 ≠ 8 := by
  intro ha
  have hs := simple_eq hn h4
  have hd : 257 ∣ n := by simpa [seed,ha] using seed_dvd_n hn h4
  have hm := Nat.mem_primeFactors.mpr ⟨(by norm_num : (257:ℕ).Prime),hd,hn.2.ne'⟩
  have hr : 257 ∈ repeated n := by
    refine Finset.mem_filter.mpr ⟨hm,by decide,fun h => ?_⟩
    have hi : 257∈simple n := Finset.mem_filter.mpr ⟨hm,by decide,h⟩
    simp [hs] at hi
  have hc := repeat_card hn h4
  have hcard : ((repeated n).erase 257).card ≤ 1 := by
    rw [Finset.card_erase_of_mem hr]
    omega
  have hsmall : ∀ p ∈ repeated n, 11≤p := by
    intro p hp
    have hd := repeated_data hn hp
    by_contra! h
    have hl : ∀ j : Fin 11, j.val.Prime → j.val≠2 → j.val∈({3,5,7,13}:Finset ℕ) := by decide +kernel
    exact hd.2.2.2 (hs ▸ hl ⟨p,h⟩ hd.1 hd.2.1)
  have htail : (∏ p ∈ (repeated n).erase 257, term n p) ≤ quad 11 := calc
    _ ≤ ∏ _p ∈ (repeated n).erase 257, quad 11 :=
      Finset.prod_le_prod (fun p _ => by unfold term; positivity) (fun p hp =>
        cap hn (Finset.mem_erase.mp hp).2 (by decide) (hsmall p (Finset.mem_erase.mp hp).2))
    _ = (quad 11)^((repeated n).erase 257).card := by simp
    _ ≤ (quad 11)^1 := pow_le_pow_right₀ (by norm_num [quad]) hcard
    _ = _ := pow_one _
  have hR := mul_le_mul (cap hn hr (by decide) (le_refl 257)) htail
    (Finset.prod_nonneg (fun p _ => by unfold term; positivity)) (by norm_num [quad])
  rw [Finset.mul_prod_erase _ _ hr] at hR
  have H := balance hn (two_mem hn h4)
  rw [hs] at H
  have hseed : term n 2 = 257/256 := by norm_num [term,ha]
  rw [hseed] at H
  norm_num [unit] at H
  norm_num [quad] at hR
  linarith

theorem receivers_three {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h4 : (simple n).card = 4) :
    n=87360 ∨ ∃ p ∈ ({11,19,23}: Finset ℕ), p ∈ repeated n ∧
      ∃ q ∈ repeated n, Odd (n.factorization q) ∧ p ∣ 1+q^n.factorization q := by
  by_cases hk : n.factorization 2=6
  · exact Or.inl (small_binary_eq hn h4 hk)
  right
  have he := exponent_even hn h4
  have hg := two_exponent_ge_five hn h4
  have h8 := not_eight hn h4
  have ha : 10 ≤ n.factorization 2 := by obtain ⟨j,hj⟩ := he; omega
  have hm : ∃ p ∈ ({11,19,23}:Finset ℕ), p∈repeated n := by
    by_contra! h
    let low : Finset ℕ := {17,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149}
    have hs := simple_eq hn h4
    have hlist : ∀ j : Fin 151, j.val.Prime → j.val≠2 → j.val∉({3,5,7,13}:Finset ℕ) →
       j.val∉({11,19,23}:Finset ℕ) → j.val∈low := by decide +kernel
    have hr := repeat_bound hn low (by
      intro p hp ht
      have hd := repeated_data hn hp
      exact hlist ⟨p,ht⟩ hd.1 hd.2.1 (hs ▸ hd.2.2.2) (fun hc => h p hc hp))
    have hbound : (∏ p ∈ low, quad p)*(300/299) ≤ 10143/10000 := by decide +kernel
    have H := balance hn (two_mem hn h4)
    rw [hs] at H
    norm_num [unit] at H
    have hle := mul_le_mul (seed_bound ha) (mul_le_mul_of_nonneg_left (hr.trans hbound) (by norm_num :
      0≤(128:ℚ)/65)) (by unfold term; positivity) (by norm_num)
    norm_num at hle
    nlinarith
  obtain ⟨p,hp,hr⟩ := hm
  refine ⟨p,hp,hr,source_odd hn h4 hr ?_⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> decide

end FourSeed

/- A sharp exponent constraint and a second forced repeated prime on the four-simple branch. -/

namespace FourSeed

open UnitaryFourAdapter OMA.R_Erdos1052_erdos_1052_R2

private theorem source_unique {n l p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hl : l ∈ simple n) (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors)
    (hd : l∣1+p^n.factorization p) (hd' : l∣1+q^n.factorization q) : p=q := by
  by_contra h
  have hnp : p∉({q}:Finset ℕ) := by simpa using h
  have hsub : ({p,q}:Finset ℕ) ⊆ n.primeFactors := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl <;> assumption
  have hprod := (sum_udiv_of_isUnitaryPerfect hn).2
  rw [sum_udiv_eq_prod hn.2.ne'] at hprod
  have hh := Finset.prod_dvd_prod_of_subset _ _ (fun r : ℕ => 1+r^n.factorization r) hsub
  rw [Finset.prod_insert hnp,Finset.prod_singleton,hprod] at hh
  have H := (Nat.mul_dvd_mul hd hd').trans hh
  obtain ⟨hlm,hl2,he⟩ := Finset.mem_filter.mp hl
  have hpr := Nat.prime_of_mem_primeFactors hlm
  have hz : (2:ℕ).factorization l=0 := by
    by_contra hc
    exact hl2 (Nat.prime_two.eq_of_factorization_pos hc).symm
  have hv := ((Nat.factorization_le_iff_dvd (Nat.mul_ne_zero hpr.ne_zero hpr.ne_zero)
    (Nat.mul_ne_zero (by decide) hn.2.ne')).mpr H) l
  rw [Nat.factorization_mul hpr.ne_zero hpr.ne_zero,Nat.factorization_mul (by decide : (2:ℕ)≠0)
    hn.2.ne',Finsupp.add_apply,Finsupp.add_apply,hpr.factorization_self,he,hz] at hv
  omega

private def low11 : Finset ℕ := {11,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149}
private def charged : Finset ℕ := {17,23,37,43,47,53,67,73,83,97,103,107,113,127,137}

private def w11 (p : ℕ) : ℚ :=
  if p=11 then 1+((p:ℚ)^4)⁻¹ else if p∈charged then 1+((p:ℚ)^3)⁻¹ else quad p

private theorem w_one (p : ℕ) : 1 ≤ w11 p := by
  unfold w11 quad
  split
  · exact le_add_of_nonneg_right (by positivity)
  · split <;> exact le_add_of_nonneg_right (by positivity)

private theorem point_cap {n p k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p∈repeated n)
    (he : k≤n.factorization p) : term n p ≤ 1+((p:ℚ)^k)⁻¹ := by
  have hpr := (repeated_data hn hp).1
  have hpos : 0<(p:ℚ) := by exact_mod_cast hpr.pos
  exact add_le_add_right (inv_anti₀ (pow_pos hpos _) (pow_le_pow_right₀ (by exact_mod_cast hpr.one_le) he)) 1

theorem eleven_squared {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h4 : (simple n).card = 4)
    (hne : n≠87360) : n.factorization 11=2 := by
  classical
  by_contra h11
  have h6 : n.factorization 2≠6 := fun h => hne (small_binary_eq hn h4 h)
  have he := exponent_even hn h4
  have h8 := not_eight hn h4
  have hg := two_exponent_ge_five hn h4
  have ha : 10 ≤ n.factorization 2 := by obtain ⟨j,hj⟩ := he; omega
  have hs := simple_eq hn h4
  have h3 : 3∈simple n := by rw [hs]; decide
  have h5 : 5∈simple n := by rw [hs]; decide
  have hodd : 11∈repeated n → ¬ Odd (n.factorization 11) := by
    intro hr ho
    have H := (show 3∣12 by decide).trans (ho.nat_add_dvd_pow_add_pow 11 1)
    have hd : 3∣1+11^n.factorization 11 := by simpa [Nat.add_comm] using H
    have H5 : 3∣1+5^n.factorization 5 := by rw [(Finset.mem_filter.mp h5).2.2]; decide
    have := source_unique hn h3 (Finset.mem_filter.mp hr).1 (Finset.mem_filter.mp h5).1 hd H5
    omega
  let R := repeated n
  let L := R ∩ low11
  let E := L.filter (fun p => p∈charged ∧ n.factorization p=2)
  have hMark : ∀ p∈charged, 17≤p ∧ 5 ∣ 1+p^2 := by decide +kernel
  have hSmall : ∀ p:Fin 151, p.val.Prime → p.val≠2 → p.val∉({3,5,7,13}:Finset ℕ) → p.val∈low11 := by decide +kernel
  have hE (p) (hp : p∈E) : p∈R ∧ p∈charged ∧ n.factorization p=2 :=
    ⟨(Finset.mem_inter.mp (Finset.mem_filter.mp hp).1).1,(Finset.mem_filter.mp hp).2⟩
  have hcard : E.card≤1 := by
    refine Finset.card_le_one_iff.mpr (fun {p q} hp hq => ?_)
    obtain ⟨hr,hm,hp2⟩ := hE p hp
    obtain ⟨hr',hm',hq2⟩ := hE q hq
    apply source_unique hn h5 (Finset.mem_filter.mp hr).1 (Finset.mem_filter.mp hr').1
    · rw [hp2]; exact (hMark p hm).2
    · rw [hq2]; exact (hMark q hm').2
  let C : ℚ := 290/289
  have hc : 1≤C := by norm_num [C]
  have hpoint (p) (hp : p∈L) : term n p ≤ (if p∈E then C else 1)*w11 p := by
    have hr := (Finset.mem_inter.mp hp).1
    have hpd := repeated_data hn hr
    by_cases h : p∈E
    · rw [if_pos h]
      have hg := (hMark p (hE p h).2.1).1
      have hg' : (17:ℚ)≤p := by exact_mod_cast hg
      have hsq := pow_le_pow_left₀ (by norm_num : (0:ℚ)≤17) hg' 2
      have hh := inv_anti₀ (by norm_num : (0:ℚ)<17^2) hsq
      have ht : term n p ≤ C := (point_cap hn hr hpd.2.2.1).trans (by dsimp [C]; norm_num at hh ⊢; linarith)
      exact ht.trans (le_mul_of_one_le_right (by norm_num [C]) (w_one p))
    rw [if_neg h,one_mul]
    by_cases he11 : p=11
    · subst p
      have hx := hodd hr
      have hev : Even (n.factorization 11) := Nat.not_odd_iff_even.mp hx
      have h4e : 4≤n.factorization 11 := by obtain ⟨j,hj⟩ := hev; omega
      simpa [w11] using point_cap hn hr h4e
    by_cases hm : p∈charged
    · have he2 : n.factorization p≠2 := fun h2 => h (Finset.mem_filter.mpr ⟨hp,hm,h2⟩)
      simpa [w11,he11,hm] using point_cap hn hr (by omega : 3≤n.factorization p)
    · simpa [w11,he11,hm,quad] using point_cap hn hr hpd.2.2.1
  have hhL : L.filter (fun p => p∈E) = E := by ext p; simp [E]
  have hcharge : (∏ p∈L,if p∈E then C else 1) ≤ C := by
    rw [Finset.prod_ite,Finset.prod_const_one,mul_one,hhL,Finset.prod_const]
    simpa using pow_le_pow_right₀ hc hcard
  have hLo : (∏ p∈L,term n p) ≤ C*(∏ p∈low11,w11 p) := calc
    _ ≤ ∏ p∈L,(if p∈E then C else 1)*w11 p := Finset.prod_le_prod (fun p _ => by unfold term; positivity) hpoint
    _ = _ := Finset.prod_mul_distrib
    _ ≤ _ := mul_le_mul hcharge (Finset.prod_le_prod_of_subset_of_one_le Finset.inter_subset_right
      (fun p _ => zero_le_one.trans (w_one p)) (fun p _ _ => w_one p))
      (Finset.prod_nonneg (fun p _ => zero_le_one.trans (w_one p))) (by norm_num [C])
  have hHi := odd_square_tail (R \ low11) 151 (by decide) (by
    intro p hp
    obtain ⟨hr,hl⟩ := Finset.mem_sdiff.mp hp
    have hd := repeated_data hn hr
    exact ⟨by by_contra! h; exact hl (hSmall ⟨p,h⟩ hd.1 hd.2.1 (hs ▸ hd.2.2.2)),
      hd.1.odd_of_ne_two hd.2.1⟩)
  have hHigh : (∏ p∈R \ low11,term n p) ≤ (300:ℚ)/299 := by
    apply (Finset.prod_le_prod (fun p _ => by unfold term; positivity)
      (fun p hp => point_cap hn (Finset.mem_sdiff.mp hp).1 (repeated_data hn (Finset.mem_sdiff.mp hp).1).2.2.1)).trans
    norm_num at hHi ⊢
    exact hHi
  have ht := mul_le_mul hLo hHigh (Finset.prod_nonneg (fun p _ => by unfold term; positivity))
    (mul_nonneg (by norm_num [C]) (Finset.prod_nonneg (fun p _ => zero_le_one.trans (w_one p))))
  change (∏ p∈R ∩ low11,term n p)*(∏ p∈R \ low11,term n p) ≤ _ at ht
  rw [Finset.prod_inter_mul_prod_sdiff] at ht
  have hnum : (290/289:ℚ)*(∏ p∈low11,w11 p)*(300/299) ≤ 10143/10000 := by decide +kernel
  have H := balance hn (two_mem hn h4)
  rw [hs] at H
  norm_num [unit] at H
  have hle := mul_le_mul (seed_bound ha) (mul_le_mul_of_nonneg_left (ht.trans hnum) (by norm_num :
    0≤(128:ℚ)/65)) (by unfold term; positivity) (by norm_num)
  norm_num at hle
  nlinarith

theorem sixty_one_repeated {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h4 : (simple n).card=4)
    (hne : n≠87360) : 61∈repeated n := by
  have h11 := eleven_squared hn h4 hne
  have hm : 11∈n.primeFactors := by
    rw [← Nat.support_factorization,Finsupp.mem_support_iff,h11]
    decide
  have hh := Finset.dvd_prod_of_mem (fun q : ℕ => 1+q^n.factorization q) hm
  have hprod := (sum_udiv_of_isUnitaryPerfect hn).2
  rw [sum_udiv_eq_prod hn.2.ne'] at hprod
  rw [hprod,h11] at hh
  have hpr : (61:ℕ).Prime := by decide
  have hd : 61∣n := (hpr.dvd_mul.mp ((show 61∣1+11^2 by decide).trans hh)).resolve_left (by decide)
  have hr := Nat.mem_primeFactors.mpr ⟨hpr,hd,hn.2.ne'⟩
  refine Finset.mem_filter.mpr ⟨hr,by decide,fun he => ?_⟩
  have h : 61∈simple n := Finset.mem_filter.mpr ⟨hr,by decide,he⟩
  simp [simple_eq hn h4] at h

end FourSeed

/- The obligatory factor 61 lies outside the binary-seed contribution. -/

namespace FourSeed

open UnitaryFourAdapter OMA.R_Erdos1052_erdos_1052_R2

theorem seed_times_sixty_one {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h4 : (simple n).card=4) (hne : n≠87360) : 61*seed n ∣ n := by
  have h11 := eleven_squared hn h4 hne
  have hm : 11∈n.primeFactors := by
    rw [← Nat.support_factorization,Finsupp.mem_support_iff,h11]
    decide
  have hsub : ({2,11}:Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact two_mem hn h4
    · exact hm
  have hprod := (sum_udiv_of_isUnitaryPerfect hn).2
  rw [sum_udiv_eq_prod hn.2.ne'] at hprod
  have hh := Finset.prod_dvd_prod_of_subset _ _ (fun p:ℕ => 1+p^n.factorization p) hsub
  rw [hprod] at hh
  norm_num [h11] at hh
  apply Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0<(2:ℕ))
  rw [show 2*(61*seed n) = (1+2^n.factorization 2)*122 by unfold seed; ring]
  exact hh

theorem sixty_one_valuation {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h4 : (simple n).card=4) (hne : n≠87360) :
    (seed n).factorization 61 < n.factorization 61 := by
  have hd := seed_times_sixty_one hn h4 hne
  have hz : seed n≠0 := by unfold seed; positivity
  have hv := (Nat.factorization_le_iff_dvd (Nat.mul_ne_zero (by decide) hz) hn.2.ne').mpr hd 61
  rw [Nat.factorization_mul (by decide : (61:ℕ)≠0) hz,Finsupp.add_apply,
    (by norm_num : (61:ℕ).Prime).factorization_self] at hv
  omega

theorem forced_eleven_and_sixty_one {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h4 : (simple n).card=4) :
    n=87360 ∨ (n.factorization 11=2 ∧ 61∈repeated n ∧ 61*seed n∣n ∧
    ∃ q ∈ repeated n, Odd (n.factorization q) ∧ 11∣1+q^n.factorization q) := by
  by_cases h : n=87360
  · exact Or.inl h
  have he := eleven_squared hn h4 h
  have hm : 11∈n.primeFactors := by
    rw [← Nat.support_factorization,Finsupp.mem_support_iff,he]
    decide
  have hr : 11∈repeated n := Finset.mem_filter.mpr ⟨hm,by decide,by omega⟩
  exact Or.inr ⟨he,sixty_one_repeated hn h4 h,seed_times_sixty_one hn h4 h,source_odd hn h4 hr (by decide)⟩

end FourSeed
