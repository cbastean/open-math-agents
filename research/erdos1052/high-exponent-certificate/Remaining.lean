import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R3

/-! Combine the established Fermat-level exclusions with the three remaining seed cases. -/

namespace E5HighFamily

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.UnitaryFermatLevels
  (excluded_levels)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1
  (two_pow_add_one_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R3
  (exists_fermat_prime_mod3)

theorem remaining {m e k : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*(1+3^e)*(∏ p ∈ P, (p+1)) = 2^(m+1)*3^e*(∏ p ∈ P, p))
    (hk : 20 ≤ k) (level : m % 2^(k+1) = 2^k) :
    k=20 ∨ k=24 ∨ 33 ≤ k := by
  by_contra h
  push Not at h
  have mem : k ∈ ({21,22,23,25,26,27,28,29,30,31,32} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  exact (excluded_levels hP E k mem) (by simpa [pow_succ, Nat.mul_comm] using level)

/-- A positive exponent divisible by 2^20 has a large binary seed whenever the
two fixed Fermat sieves and the existing high-divisibility case are available. -/
theorem large_seed_of_twenty
    (f20 : ∀ {q : ℕ}, q.Prime → 3 ∣ q+1 → q ∣ 2^(2^20)+1 → 2^47+1 ≤ q)
    (f24 : ∀ {q : ℕ}, q.Prime → 3 ∣ q+1 → q ∣ 2^(2^24)+1 → 2^47+1 ≤ q)
    {m : ℕ} {P : Finset ℕ} (hm : 0 < m) (hd : 2^20 ∣ m)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*(1+3^5)*(∏ p ∈ P, (p+1)) = 2^(m+1)*3^5*(∏ p ∈ P, p))
    (high : 2^33 ∣ m → ∃ q : ℕ, q.Prime ∧ 3 ∣ q+1 ∧ q ∣ 2^m+1 ∧ 2^47+1 ≤ q) :
    ∃ q : ℕ, q.Prime ∧ 3 ∣ q+1 ∧ q ∣ 2^m+1 ∧ 2^47+1 ≤ q := by
  let k := m.factorization 2
  have hk : 20 ≤ k := (Nat.prime_two.pow_dvd_iff_le_factorization hm.ne').mp hd
  have oddpart : (ordCompl[2] m) % 2 = 1 := by
    have := Nat.not_dvd_ordCompl Nat.prime_two hm.ne'
    omega
  have level : m % 2^(k+1) = 2^k := by
    calc m % 2^(k+1) = (2^k * ordCompl[2] m) % (2^k*2) :=
           congrArg₂ Nat.mod (Nat.ordProj_mul_ordCompl_eq_self m 2).symm (pow_succ _ _)
         _ = 2^k * ((ordCompl[2] m) % 2) := by rw [Nat.mul_mod_mul_left]
         _ = 2^k := by rw [oddpart, mul_one]
  rcases remaining hP E hk level with hc | hc | hc
  · obtain ⟨q,hq,_,_,h3,hF⟩ := exists_fermat_prime_mod3 (k:=20) (by decide)
    have hlev : m % (2*2^20) = 2^20 := by simpa [hc, pow_succ, Nat.mul_comm] using level
    exact ⟨q,hq,h3,hF.trans (two_pow_add_one_dvd_of_odd_mul hlev),f20 hq h3 hF⟩
  · obtain ⟨q,hq,_,_,h3,hF⟩ := exists_fermat_prime_mod3 (k:=24) (by decide)
    have hlev : m % (2*2^24) = 2^24 := by simpa [hc, pow_succ, Nat.mul_comm] using level
    exact ⟨q,hq,h3,hF.trans (two_pow_add_one_dvd_of_odd_mul hlev),f24 hq h3 hF⟩
  · exact high ((Nat.prime_two.pow_dvd_iff_le_factorization hm.ne').mpr hc)

end E5HighFamily
