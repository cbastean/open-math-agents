import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-! Odd prime factors of the even-exponent seed in a single-core unitary balance. -/

namespace SingleCoreSeed
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts S_sq prime_dvd_prime_pow exists_prime_mod3 mod_four_of_dvd_one_add_pow_even)

theorem odd_seed_primes_one_mod_twelve {a q e : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3) (he : Even e) (he0 : 0 < e)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+q^e)*∏ p ∈ S, (p+1) = 2^(a+1)*q^e*∏ p ∈ S,p)
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hd : r ∣ 1+q^e) : r%12=1 := by
  have hfour := mod_four_of_dvd_one_add_pow_even hr hr2 he hd
  have hqdiv : q ∣ q^e := dvd_pow_self q he0.ne'
  have hqout : ¬ q ∣ 1+q^e := by
    intro hh
    have h1 := (Nat.dvd_add_iff_left hqdiv).mpr hh
    exact hq.not_dvd_one h1
  have h6 : (1+q^e)%12 = 2 := by
    obtain ⟨k,hk⟩ := he
    have hqodd := hq.odd_of_ne_two hq2
    have hn3 : ¬3 ∣ q := fun hx => hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hx).symm
    have hres : q%12=1 ∨ q%12=5 ∨ q%12=7 ∨ q%12=11 := by
      have := Nat.odd_iff.mp hqodd
      omega
    have hsq : q*q % 12 = 1 := by rw [Nat.mul_mod]; rcases hres with h|h|h|h <;> rw [h]
    have hpow : (q*q)^k % 12 = 1 := by rw [Nat.pow_mod,hsq,one_pow]; decide
    rw [hk, ← two_mul, pow_mul, pow_two, Nat.add_mod, hpow]
  have hrn0 : r%3 ≠ 0 := by
    intro h
    have hh := (Nat.dvd_of_mod_eq_zero h).trans hd
    omega
  by_contra! hnot
  have hr3 : r%3 = 2 := by omega
  obtain ⟨U,hU⟩ := (show 2 ∣ 1+q^e by omega)
  have hu : U%6=1 := by omega
  rw [hU] at hd
  have hru : r ∣ U := (hr.dvd_mul.mp hd).resolve_left
    (fun hh => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hh))
  obtain ⟨t,ht⟩ := hru
  have ht3 : t%3=2 := by
    have hm : (r*t)%3=1 := by rw [← ht]; omega
    rw [Nat.mul_mod,hr3] at hm
    omega
  obtain ⟨s,hs,hsd,hs3⟩ := exists_prime_mod3 t ht3
  have hsU : s ∣ U := ht ▸ hsd.mul_left r
  have hs2 : s ≠ 2 := by
    rintro rfl
    omega
  have hdU : U ∣ 1+q^e := hU ▸ dvd_mul_left _ _
  have hsdK := hsU.trans hdU
  have hrK : r ∣ 1+q^e := (ht ▸ dvd_mul_right r t).trans hdU
  have hK : ∀ x : ℕ, x.Prime → x ∣ q^e → x ∈ ({q} : Finset ℕ) :=
    prime_dvd_prime_pow hq
  have hout {x} (h : x ∣ 1+q^e) : x ∉ ({q} : Finset ℕ) := by
    simpa only [mem_singleton] using (show x ≠ q from fun hx => hqout (hx ▸ h))
  obtain ⟨_,_,uniq,_,_,_,mem,_⟩ := facts hS hK E
  have hrs := uniq 3 Nat.prime_three (by decide) (by simpa using hq3.symm)
    r (mem r hr hr2 (hout hrK) hrK) s (mem s hs hs2 (hout hsdK) hsdK) (by omega) (by omega)
  subst s
  have hsqU : r*r ∣ U := ht ▸ Nat.mul_dvd_mul_left r hsd
  exact S_sq hS hK E hr hr2 (hout hrK) (((hsqU.trans hdU).mul_left (2^a+1)).mul_right _)

theorem five_dvd_of_residues {q e : ℕ}
    (hq5 : q%5=2 ∨ q%5=3) (he4 : e%4=2) : 5 ∣ 1+q^e := by
  have h4 : q^4 % 5 = 1 := by rw [Nat.pow_mod]; rcases hq5 with h|h <;> rw [h]
  have h2 : q^2 % 5 = 4 := by rw [Nat.pow_mod]; rcases hq5 with h|h <;> rw [h]
  apply Nat.dvd_of_mod_eq_zero
  rw [show e = 4*(e/4)+2 by omega, pow_add, pow_mul, Nat.add_mod, Nat.mul_mod,
    Nat.pow_mod (q^4),h4,one_pow,h2]
  decide

/-- The completion set in the assigned finiteness question is empty in these residue classes. -/
theorem no_completing_exponent {q e : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (hq5 : q%5=2 ∨ q%5=3) (he4 : e%4=2) :
    {a : ℕ | let b := 2^a * q^e
             let u := ∏ r ∈ b.primeFactors, (1+r^b.factorization r)
             5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Icc 3 u ∧
               (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) ∧
               u * (∏ p ∈ S, (1+p)) = (2*b) * ∏ p ∈ S,p} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro a
  rintro ⟨ha,S,_,hlarge,hprime,hbal⟩
  let b := 2^a*q^e
  have he0 : 0 < e := by omega
  have hpf : b.primeFactors = {2,q} := by
    dsimp [b]
    rw [Nat.primeFactors_mul (by positivity) (pow_ne_zero _ hq.ne_zero),
      Nat.primeFactors_prime_pow (by omega) Nat.prime_two, Nat.primeFactors_prime_pow he0.ne' hq,
      Finset.singleton_union]
  have fac : b.factorization = Finsupp.single 2 a + Finsupp.single q e := by
    dsimp [b]
    rw [Nat.factorization_mul (by positivity) (pow_ne_zero _ hq.ne_zero),
      Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow hq]
  have hu : (∏ r ∈ b.primeFactors, (1+r^b.factorization r)) = (2^a+1)*(1+q^e) := by
    rw [hpf, Finset.prod_insert (by simpa using hq2.symm), Finset.prod_singleton, fac]
    simp [Finsupp.single_eq_of_ne, hq2, Ne.symm hq2, Nat.add_comm 1]
  change (∏ r ∈ b.primeFactors, (1+r^b.factorization r)) * _ = (2*b)*_ at hbal
  rw [hu] at hbal
  have hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := by
    intro p hp
    exact ⟨(hprime p hp).1, by have := (mem_Icc.mp (hlarge hp)).1; omega⟩
  have E : (2^a+1)*(1+q^e)*∏ p ∈ S, (p+1) = 2^(a+1)*q^e*∏ p ∈ S,p := by
    calc
      _ = (2*b) * ∏ p ∈ S,p := by simpa only [Nat.add_comm 1] using hbal
      _ = _ := by dsimp [b]; ring
  have bad := odd_seed_primes_one_mod_twelve hq hq2 hq3 (even_iff_two_dvd.mpr (by omega))
    he0 hS E (by decide : Nat.Prime 5) (by decide) (five_dvd_of_residues hq5 he4)
  omega

/-- In the exceptional large-core residue class, the seed can be squarefree
and the prime core can divide the power-of-two seed with exponent a multiple of four. -/
theorem example_2273 : Nat.Prime 2273 ∧ 2273%24=17 ∧ 4 ∣ 284 ∧ 2273 ∣ 2^284+1 ∧
    1+2273^2 = 2*5*516653 ∧ Nat.Prime 516653 ∧ 516653%12=5 := by
  have hd : 2273 ∣ 2^284+1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [show 284 = 142+142 by decide, pow_add, Nat.add_mod, Nat.mul_mod]
    decide
  exact ⟨by norm_num, by decide, by decide, hd, by decide, by norm_num, by decide⟩

/-- A divisor at a fixed exponent d persists whenever e/d is odd. -/
theorem persistent_factor {q d e r : ℕ} (_hd : 0 < d) (he : e%(2*d)=d)
    (hf : r ∣ 1+q^d) : r ∣ 1+q^e := by
  let k := e/(2*d)
  have hsplit := Nat.mod_add_div e (2*d)
  rw [he] at hsplit
  have hrep : e = d*(2*k+1) := by
    calc e = d+(2*d)*k := hsplit.symm
         _ = _ := by ring
  rw [hrep,pow_mul]
  apply hf.trans
  simpa only [one_pow, Nat.add_comm 1] using
    (show Odd (2*k+1) from ⟨k,rfl⟩).nat_add_dvd_pow_add_pow (q^d) 1

/-- Five first-power obstructions force sixty-four to divide the positive even exponent at 257. -/
theorem exponent_at_257 {a e : ℕ} {S : Finset ℕ} (he : Even e) (he0 : 0 < e)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+257^e)*∏ p ∈ S, (p+1) = 2^(a+1)*257^e*∏ p ∈ S,p) :
    64 ∣ e := by
  have exclude (r d : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (h12 : r%12 ≠ 1)
      (hd : 0 < d) (ht : r ∣ 1+257^d) : e%(2*d) ≠ d := by
    intro h
    exact h12 (odd_seed_primes_one_mod_twelve (q := 257) (by norm_num) (by decide) (by decide) he he0 hS E
      hr hr2 (persistent_factor hd h ht))
  have b1 := exclude 5 2 (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have b2 := exclude 17 4 (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have b3 := exclude 1601 8 (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have b4 := exclude 25409 16 (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have b5 := exclude 65537 32 (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have h2 := even_iff_two_dvd.mp he
  omega

/-- On the high-divisibility branch at 17, four odd prime factors exclude the next four dyadic classes. -/
theorem exponent_at_17 {a e : ℕ} {S : Finset ℕ} (he : 16 ∣ e) (he0 : 0 < e)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+17^e)*∏ p ∈ S, (p+1) = 2^(a+1)*17^e*∏ p ∈ S,p) :
    256 ∣ e := by
  have heven : Even e := even_iff_two_dvd.mpr (by omega)
  have exclude (r d : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (h12 : r%12 ≠ 1)
      (hd : 0 < d) (ht : r ∣ 1+17^d) : e%(2*d) ≠ d := by
    intro h
    exact h12 (odd_seed_primes_one_mod_twelve (q := 17) (by norm_num) (by decide) (by decide)
      heven he0 hS E hr hr2 (persistent_factor hd h ht))
  have b4 := exclude 257 16 (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have b5 := exclude 1409 32 (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have b6 := exclude 138497 64 (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have b7 := exclude 3329 128 (by norm_num) (by decide) (by decide) (by decide) (by decide)
  omega

end SingleCoreSeed
