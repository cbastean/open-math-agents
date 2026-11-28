import OMAReductions.R_Erdos1052_erdos_1052_R1
import Mathlib

/-! # Restrictions on the exponent of five in unitary perfect numbers

Write `e = v₅(n)` and `a = v₂(n)`. Assume five is the only odd prime whose
square divides the unitary perfect number `n`. The theorem
`FiveCore.terminal_prime` finds a simple prime divisor `r` of `n` for which
the order of five modulo `r` is exactly `2^(v₂(e)+1)`. When three has a unique
simple source, `FiveCore.second_generation` controls the odd prime divisors
one step further along the chain.

The final results exclude every valuation `6 ≤ v₂(e) ≤ 20` under the branch's
unique-source assumptions for three and seven. They also exclude
sixteen residue classes for `a` when `e ≡ 2 (mod 4)`. Under the stated
restrictions on `e`, `a ≡ 78 (mod 156)` forces `2097152 ∣ e`.

The proofs use the unitary divisor-sum identity from the first reduction of
Erdős problem 1052. The uniform upper bound on `a` remains open. -/

namespace FiveNonres

private theorem mul_nonres {a b : ℕ} (ha : a < 5) (hb : b < 5)
    (hab : a * b % 5 = 2 ∨ a * b % 5 = 3) (hm : ¬(b = 2 ∨ b = 3)) :
    a = 2 ∨ a = 3 := by
  interval_cases a <;> interval_cases b <;> norm_num at *

private theorem prime_factor_nonres (n : ℕ) (h : n % 5 = 2 ∨ n % 5 = 3) :
    ∃ r : ℕ, r.Prime ∧ r ∣ n ∧ (r % 5 = 2 ∨ r % 5 = 3) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn : 1 < n := by omega
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    have hd := Nat.minFac_dvd n
    by_cases hm : n.minFac % 5 = 2 ∨ n.minFac % 5 = 3
    · exact ⟨n.minFac, hp, hd, hm⟩
    have hprod : ((n / n.minFac) % 5 * (n.minFac % 5)) % 5 = n % 5 := by
      rw [← Nat.mul_mod, Nat.div_mul_cancel hd]
    have hq := mul_nonres (Nat.mod_lt (n / n.minFac) (by decide : 0 < 5))
      (Nat.mod_lt _ (by decide : 0 < 5)) (by simpa only [hprod] using h) hm
    obtain ⟨r, hr, hrd, hmod⟩ := ih (n / n.minFac) (Nat.div_lt_self (by omega) hp.one_lt) hq
    exact ⟨r, hr, hrd.trans (Nat.div_dvd_of_dvd hd), hmod⟩

theorem five_nonsquare {r : ℕ} (hr : r.Prime) (hodd : r ≠ 2)
    (hm : r % 5 = 2 ∨ r % 5 = 3) : ¬ IsSquare (5 : ZMod r) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact r.Prime := ⟨hr⟩
  have hn : ¬ IsSquare (r : ZMod 5) := by
    rw [← ZMod.natCast_mod r 5]
    rcases hm with h | h <;> rw [h] <;> decide
  exact fun h => hn ((ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one
    (p := 5) (q := r) (by decide) hodd).mpr (by simpa using h))

theorem nonresidue_prime (s : ℕ) : ∃ r : ℕ, r.Prime ∧ r ∣ (5^(2^s)+1)/2 ∧
    (r % 5 = 2 ∨ r % 5 = 3) ∧ ¬ IsSquare (5 : ZMod r) := by
  have hp10 (k : ℕ) : 5^(k+1) % 10 = 5 := by
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by positivity : 2^s ≠ 0)
  have h10 : 5^(2^s) % 10 = 5 := hk ▸ hp10 k
  have h4 : 5^(2^s) % 4 = 1 := by
    calc
      _ = (5 % 4)^(2^s) % 4 := Nat.pow_mod _ _ _
      _ = 1 := by norm_num
  obtain ⟨r, hr, hrd, hm⟩ := prime_factor_nonres ((5^(2^s)+1)/2) (by omega)
  have hr2 : r ≠ 2 := by
    rintro rfl
    omega
  exact ⟨r, hr, hrd, hm, five_nonsquare hr hr2 hm⟩

end FiveNonres

namespace FiveCore

theorem core_order {r s : ℕ} (hr : r.Prime)
    (hd : r ∣ (5 ^ (2 ^ s) + 1) / 2)
    (hns : ¬ IsSquare (5 : ZMod r)) :
    orderOf (5 : ZMod r) = 2 ^ (s + 1) ∧ padicValNat 2 (r - 1) = s + 1 := by
  let : Fact r.Prime := ⟨hr⟩
  have hr2 : r ≠ 2 := by
    rintro rfl
    exact hns (by decide)
  have h5 : (5 : ZMod r) ≠ 0 := by
    rintro h
    exact hns (h ▸ IsSquare.zero)
  have hpar : Odd (5 ^ (2 ^ s) : ℕ) := (by decide : Odd (5 : ℕ)).pow
  have hdouble : (5 ^ (2 ^ s) + 1) / 2 * 2 = 5 ^ (2 ^ s) + 1 := by
    rcases hpar with ⟨k, hk⟩
    omega
  have hsum : r ∣ 5 ^ (2 ^ s) + 1 := hdouble ▸ hd.mul_right 2
  have hc := (ZMod.natCast_eq_zero_iff _ _).mpr hsum
  push_cast at hc
  have hminus : (5 : ZMod r) ^ (2 ^ s) = -1 := eq_neg_of_add_eq_zero_left hc
  have htwo : (2 : ZMod r) ≠ 0 := by
    change (↑(2 : ℕ) : ZMod r) ≠ 0
    intro h
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 r).mp h))
  have horder : orderOf (5 : ZMod r) = 2 ^ (s + 1) := by
    apply orderOf_eq_prime_pow
    · rw [hminus]
      intro h
      apply htwo
      linear_combination -h
    · rw [pow_succ, pow_mul, hminus]
      norm_num
  refine ⟨horder, ?_⟩
  have hlt : 1 < r := hr.one_lt
  have hiff := @Nat.pow_dvd_iff_le_padicValNat 2 (s+1) (r-1) (by decide) (by omega)
  have hlo : s + 1 ≤ padicValNat 2 (r-1) := hiff.mp (horder ▸
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h5))
  by_contra! hh
  have hnext : 2 ^ ((s+1)+1) ∣ r-1 :=
    (Nat.pow_dvd_iff_le_padicValNat (by decide : 2 ≠ 1) (by omega)).mpr (by omega)
  obtain ⟨k, hk⟩ := hnext
  rw [pow_succ, mul_right_comm] at hk
  have hhalf : r / 2 = 2 ^ (s + 1) * k := by omega
  apply hns
  apply (ZMod.euler_criterion r h5).mpr
  apply orderOf_dvd_iff_pow_eq_one.mp
  rw [horder, hhalf]
  exact dvd_mul_right _ _

theorem core_dvd_shift (e : ℕ) (he : e ≠ 0) :
    5 ^ (2 ^ padicValNat 2 e) + 1 ∣ 5 ^ e + 1 := by
  have ht := Nat.not_dvd_divMaxPow (by decide : 1 < 2) he
  have htodd : Odd (e.divMaxPow 2) := by
    rw [Nat.odd_iff]
    omega
  have hd := htodd.nat_add_dvd_pow_add_pow (x := 5 ^ (2 ^ padicValNat 2 e)) (y := 1)
  simpa [one_pow, ← pow_mul, Nat.pow_padicValNat_mul_divMaxPow] using hd

end FiveCore

namespace FiveCore

/-- The odd unitary component at 5 has a simple prime of prescribed order.
No other component of the unitary divisor sum can supply this prime. -/
theorem terminal_prime {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) :
    let s := padicValNat 2 (n.factorization 5)
    ∃ r : ℕ, r.Prime ∧ n.factorization r = 1 ∧ r ∣ (5^(2^s)+1)/2 ∧
      (r % 5 = 2 ∨ r % 5 = 3) ∧ orderOf (5 : ZMod r) = 2^(s+1) ∧
      padicValNat 2 (r-1) = s+1 ∧
      ∀ p ∈ n.primeFactors, p ≠ 5 → ¬ r ∣ 1 + p ^ n.factorization p := by
  let e := n.factorization 5
  let s := padicValNat 2 e
  let f (p : ℕ) := 1 + p ^ n.factorization p
  have hn0 := hn.2.ne'
  have hp5 : Nat.Prime 5 := by decide
  have h5n := (show 5 ∣ 5^2 by decide).trans (((hrep 5).mpr rfl).2.2)
  have h5mem := Nat.mem_primeFactors.mpr ⟨hp5, h5n, hn0⟩
  have he : e ≠ 0 := (hp5.factorization_pos_of_dvd hn0 h5n).ne'
  obtain ⟨r, hr, hd, hmod, hns⟩ := FiveNonres.nonresidue_prime s
  obtain ⟨ho, hv⟩ := core_order hr hd hns
  have hr2 : r ≠ 2 := by rintro rfl; exact hns (by decide)
  have hr5 : r ≠ 5 := by rintro rfl; norm_num at hmod
  have hpar := (by decide : Odd (5 : ℕ)).pow (n := 2^s)
  have hd2 : (5^(2^s)+1)/2 * 2 = 5^(2^s)+1 := by
    rcases hpar with ⟨k, hk⟩
    omega
  have hrshift : r ∣ f 5 := by
    change r ∣ 1 + 5^e
    rw [add_comm]
    exact (hd2 ▸ hd.mul_right 2).trans (core_dvd_shift e he)
  have hall : ∏ p ∈ n.primeFactors, f p = 2*n :=
    OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hsum := Finset.dvd_prod_of_mem f h5mem
  rw [hall] at hsum
  have hcop := (Nat.coprime_primes hr Nat.prime_two).mpr hr2
  have hrn := hcop.dvd_of_dvd_mul_left (hrshift.trans hsum)
  have hrsq : ¬ r^2 ∣ n := fun h => hr5 ((hrep r).mp ⟨hr, hr2, h⟩)
  have hlo := hr.factorization_pos_of_dvd hn0 hrn
  have hhi := mt (hr.pow_dvd_iff_le_factorization hn0).mpr hrsq
  refine ⟨r, hr, by omega, hd, hmod, ho, hv, ?_⟩
  intro p hp hne hpdiv
  have sub : ({5,p} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with h | h
    · exact h ▸ h5mem
    · exact (Finset.mem_singleton.mp h) ▸ hp
  have hpair := Finset.prod_dvd_prod_of_subset _ _ f sub
  rw [Finset.prod_pair (Ne.symm hne), hall] at hpair
  have hdiv : r^2 ∣ 2*n := by
    rw [pow_two]
    exact (mul_dvd_mul hrshift hpdiv).trans hpair
  exact hrsq ((hcop.pow_left 2).dvd_of_dvd_mul_left hdiv)

end FiveCore

/- # Congruences for the next generation of simple prime factors -/

namespace FiveDescent

lemma prime_two_mod_three {m : ℕ} (hm : m % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q % 3 = 2 := by
  induction m using Nat.recOnMul with
  | zero => omega
  | one => omega
  | prime q hq => exact ⟨q, hq, dvd_rfl, hm⟩
  | mul a b iha ihb =>
    have h : a % 3 = 2 ∨ b % 3 = 2 := by
      rw [Nat.mul_mod] at hm
      have ha' := Nat.mod_lt a (by decide : 0 < 3)
      have hb' := Nat.mod_lt b (by decide : 0 < 3)
      interval_cases ha : a % 3 <;> interval_cases hb : b % 3 <;> simp_all
    rcases h with ha | hb
    · obtain ⟨q, hq, hd, hr⟩ := iha ha
      exact ⟨q, hq, hd.mul_right b, hr⟩
    · obtain ⟨q, hq, hd, hr⟩ := ihb hb
      exact ⟨q, hq, hd.mul_left a, hr⟩

/-- A divisor coprime to ten and congruent to one modulo three cannot
contain the unique odd simple prime congruent to two modulo three. -/
theorem factor_mod_three {n m : ℕ} (hn : n ≠ 0)
    (hrep : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (h3u : ∃! q, q ∈ n.primeFactors ∧ q ≠ 2 ∧ q ≠ 5 ∧ 3 ∣ q+1)
    (hm : m ∣ n) (hm2 : ¬ 2 ∣ m) (hm5 : ¬ 5 ∣ m) (hmod : m % 3 = 1)
    {r : ℕ} (hr : r.Prime) (hrm : r ∣ m) : r % 3 = 1 := by
  have hr2 : r ≠ 2 := fun h => hm2 (h ▸ hrm)
  have hr5 : r ≠ 5 := fun h => hm5 (h ▸ hrm)
  have hzero : r % 3 ≠ 0 := by
    intro h
    have := (Nat.dvd_of_mod_eq_zero h).trans hrm
    omega
  by_contra h
  have hrmod : r % 3 = 2 := by omega
  obtain ⟨k, hk⟩ := hrm
  have hkmod : k % 3 = 2 := by
    rw [hk, Nat.mul_mod, hrmod] at hmod
    omega
  obtain ⟨q, hq, hqk, hqmod⟩ := prime_two_mod_three hkmod
  have hqm : q ∣ m := hk ▸ hqk.mul_left r
  have hq2 : q ≠ 2 := fun h => hm2 (h ▸ hqm)
  have hq5 : q ≠ 5 := fun h => hm5 (h ▸ hqm)
  have hrm' : r ∣ m := ⟨k, hk⟩
  have heq : r = q := h3u.unique
    ⟨Nat.mem_primeFactors.mpr ⟨hr, hrm'.trans hm, hn⟩, hr2, hr5, by omega⟩
    ⟨Nat.mem_primeFactors.mpr ⟨hq, hqm.trans hm, hn⟩, hq2, hq5, by omega⟩
  subst q
  apply hr5
  apply (hrep r).mp
  refine ⟨hr, hr2, dvd_trans ?_ hm⟩
  rw [pow_two, hk]
  exact mul_dvd_mul_left r hqk

theorem next_generation {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (h3u : ∃! q, q ∈ n.primeFactors ∧ q ≠ 2 ∧ q ≠ 5 ∧ 3 ∣ q+1)
    (hr : r ∈ n.primeFactors) (hs : n.factorization r = 1)
    (hm12 : r % 12 = 1) (hm5 : r % 5 = 2 ∨ r % 5 = 3) :
    ∀ q : ℕ, q.Prime → q ∣ (r+1)/2 → q % 3 = 1 := by
  let f (p : ℕ) := 1 + p ^ n.factorization p
  have hf : f r ∣ 2*n := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn ▸
    Finset.dvd_prod_of_mem f hr
  have hshift : 2 * ((r+1)/2) ∣ 2*n := by
    simpa [f, hs, add_comm, show 2*((r+1)/2)=r+1 by omega] using hf
  have hdiv := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hshift
  intro q hq hd
  exact factor_mod_three hn.2.ne' hrep h3u hdiv (by omega) (by omega) (by omega) hq hd

end FiveDescent

namespace FiveCore

theorem half_shift_properties {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (he : Even (n.factorization 5)) :
    let e := n.factorization 5
    let m := (5^e+1)/2
    2*m = 5^e+1 ∧ m ∣ n ∧ ¬ 2 ∣ m ∧ ¬ 5 ∣ m ∧ m % 3 = 1 := by
  let e := n.factorization 5
  let f (p : ℕ) := 1 + p ^ n.factorization p
  let m := (5^e+1)/2
  have hp5 : Nat.Prime 5 := by decide
  have h5n := (show 5 ∣ 5^2 by decide).trans (((hrep 5).mpr rfl).2.2)
  have h5mem := Nat.mem_primeFactors.mpr ⟨hp5, h5n, hn.2.ne'⟩
  have he0 : e ≠ 0 := (hp5.factorization_pos_of_dvd hn.2.ne' h5n).ne'
  have hpar : Odd (5^e : ℕ) := (by decide : Odd (5 : ℕ)).pow
  have heq : 2*m = 5^e+1 := by dsimp [m]; rcases hpar with ⟨k,hk⟩; omega
  have hmn : m ∣ n := by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
    rw [heq]
    have hf := Finset.dvd_prod_of_mem f h5mem
    rw [show (∏ p ∈ n.primeFactors, f p) = 2*n from OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at hf
    simpa [f,e,add_comm] using hf
  have hm4 : (5^e) % 4 = 1 := by rw [Nat.pow_mod]; norm_num
  have hm05 : (5^e) % 5 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 5 he0)
  have hm03 : (5^e) % 3 = 1 := by
    obtain ⟨k,hk⟩ := he
    change 5 ^ n.factorization 5 % 3 = 1
    rw [hk, ← two_mul, pow_mul, Nat.pow_mod]
    norm_num
  exact ⟨heq, hmn, by change ¬ 2 ∣ m; omega, by change ¬ 5 ∣ m; omega,
    by change m % 3 = 1; omega⟩

/-- In the branch with a unique simple source for three, the selected terminal
prime and the odd primes dividing its successor all equal one modulo three. -/
theorem second_generation {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (he : Even (n.factorization 5))
    (h3u : ∃! q, q ∈ n.primeFactors ∧ q ≠ 2 ∧ q ≠ 5 ∧ 3 ∣ q+1) :
    let s := padicValNat 2 (n.factorization 5)
    ∃ r : ℕ, r.Prime ∧ n.factorization r = 1 ∧ r ∣ (5^(2^s)+1)/2 ∧
      (r % 5 = 2 ∨ r % 5 = 3) ∧ orderOf (5 : ZMod r) = 2^(s+1) ∧
      padicValNat 2 (r-1) = s+1 ∧ r % 12 = 1 ∧
      ∀ q : ℕ, q.Prime → q ∣ (r+1)/2 → q % 3 = 1 := by
  let e := n.factorization 5
  let s := padicValNat 2 e
  have hp5 : Nat.Prime 5 := by decide
  have h5n := (show 5 ∣ 5^2 by decide).trans (((hrep 5).mpr rfl).2.2)
  have he0 : e ≠ 0 := (hp5.factorization_pos_of_dvd hn.2.ne' h5n).ne'
  have hs : 1 ≤ s := (Nat.pow_dvd_iff_le_padicValNat (by decide : 2 ≠ 1) he0).mp
    (by simpa using he.two_dvd)
  obtain ⟨r,hr,hv,hd,hm5,ho,hval,_⟩ := terminal_prime hn hrep
  have hrmem : r ∈ n.primeFactors := by
    apply Nat.mem_primeFactors.mpr
    refine ⟨hr, ?_, hn.2.ne'⟩
    simpa using (hr.pow_dvd_iff_le_factorization hn.2.ne').mpr (show 1 ≤ n.factorization r by omega)
  let m := (5^e+1)/2
  obtain ⟨heq,hmn,hm2,hm05,hm03⟩ := half_shift_properties hn hrep he
  change 2*m = 5^e+1 at heq
  have hrm : r ∣ m := by
    have hfull := core_dvd_shift e he0
    have hpar' : Odd (5^(2^s) : ℕ) := (by decide : Odd (5 : ℕ)).pow
    have hdbl : 2*((5^(2^s)+1)/2) = 5^(2^s)+1 := by rcases hpar' with ⟨k,hk⟩; omega
    apply hd.trans
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
    rw [hdbl, heq]
    exact hfull
  have hm3 := FiveDescent.factor_mod_three hn.2.ne' hrep h3u hmn hm2 hm05 hm03 hr hrm
  have hrpos := hr.one_lt
  have hr4 : 2^2 ∣ r-1 := (Nat.pow_dvd_iff_le_padicValNat (by decide : 2 ≠ 1)
    (by omega)).mpr (by change padicValNat 2 (r-1) = s+1 at hval; omega)
  have hr12 : r % 12 = 1 := by norm_num at hr4; omega
  exact ⟨r,hr,hv,hd,hm5,ho,hval,hr12,FiveDescent.next_generation hn hrep h3u hrmem hv hr12 hm5⟩

end FiveCore

/- # Additional excluded fifth-component exponents from the unique source of three -/

namespace FiveChains

private lemma prime_8375593 : Nat.Prime 8375593 := by
  refine lucas_primality 8375593 (10 : ZMod 8375593) ?_ (fun q hq hd => ?_)
  · reduce_mod_char
  · have e : 8375593 - 1 = [2 ^ 3, 3, 163, 2141].prod := by norm_num
    rw [e] at hd
    obtain ⟨d, hs, hqs⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · have eq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqs)
      subst q
      reduce_mod_char
      decide +kernel
    · have eq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hqs
      subst q
      reduce_mod_char
      decide +kernel
    · have eq : q = 163 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hqs
      subst q
      reduce_mod_char
      decide +kernel
    · have eq : q = 2141 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hqs
      subst q
      reduce_mod_char
      decide +kernel

private lemma prime_502535581 : Nat.Prime 502535581 := by
  refine lucas_primality 502535581 (2 : ZMod 502535581) ?_ (fun q hq hd => ?_)
  · reduce_mod_char
  · have e : 502535581 - 1 = [2 ^ 2, 3, 5, 8375593].prod := by norm_num
    rw [e] at hd
    obtain ⟨d, hs, hqs⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · have eq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqs)
      subst q
      reduce_mod_char
      decide +kernel
    · have eq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hqs
      subst q
      reduce_mod_char
      decide +kernel
    · have eq : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hqs
      subst q
      reduce_mod_char
      decide +kernel
    · have eq : q = 8375593 := (Nat.prime_dvd_prime_iff_eq hq prime_8375593).mp hqs
      subst q
      reduce_mod_char
      decide +kernel

private lemma seed_large_prime : Nat.Prime 3666499598977 := by
  refine lucas_primality 3666499598977 (7 : ZMod 3666499598977) ?_ (fun q hq hd => ?_)
  · reduce_mod_char
  · have e : 3666499598977 - 1 = [2 ^ 7, 3, 19, 502535581].prod := by norm_num
    rw [e] at hd
    obtain ⟨d, hs, hqs⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · have eq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqs)
      subst q
      reduce_mod_char
      decide +kernel
    · have eq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hqs
      subst q
      reduce_mod_char
      decide +kernel
    · have eq : q = 19 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hqs
      subst q
      reduce_mod_char
      decide +kernel
    · have eq : q = 502535581 := (Nat.prime_dvd_prime_iff_eq hq prime_502535581).mp hqs
      subst q
      reduce_mod_char
      decide +kernel



lemma additional_exponents {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrepeat : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (hthree : ∃! q, q ∈ n.primeFactors ∧ q ≠ 2 ∧ q ≠ 5 ∧ 3 ∣ q + 1) :
    ∀ s ∈ [6,7,8,9,11,13,15], n.factorization 5 % (2 ^ (s+1)) ≠ 2 ^ s := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have h5sq := ((hrepeat 5).mpr rfl).2.2
  have h5n : 5 ∣ n := (show 5 ∣ 5 ^ 2 by decide).trans h5sq
  let f (p : ℕ) := 1 + p ^ n.factorization p
  have hsend (p q : ℕ) (hp : p.Prime) (hpn : p ∣ n) (hq : q.Prime)
      (hq2 : 2 < q) (hd : q ∣ f p) : q ∣ n := by
    have hall := Finset.dvd_prod_of_mem f (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩)
    have heq : ∏ p ∈ n.primeFactors, f p = 2 * n :=
      OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
    rw [heq] at hall
    exact (hq.dvd_mul.mp (hd.trans hall)).resolve_left
      (fun h => (Nat.not_dvd_of_pos_of_lt (by decide) hq2) h)
  have seed (d p : ℕ) (hm : n.factorization 5 % (2 * d) = d)
      (hp : p.Prime) (hp2 : 2 < p) (hd : p ∣ 5 ^ d + 1) : p ∣ n := by
    have he := Nat.mod_add_div (n.factorization 5) (2 * d)
    rw [hm] at he
    let v := (n.factorization 5) / (2 * d)
    have hf : n.factorization 5 = d * (2 * v + 1) := by dsimp [v]; nlinarith
    apply hsend 5 p (by decide) h5n hp hp2
    change p ∣ 1 + 5 ^ n.factorization 5
    rw [hf, pow_mul, Nat.add_comm]
    exact hd.trans (by simpa using (show Odd (2 * v + 1) from ⟨v, rfl⟩).nat_add_dvd_pow_add_pow (5 ^ d) 1)
  have nextp (p q : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5) (hpn : p ∣ n)
      (hq : q.Prime) (hq2 : 2 < q) (hqp : q ∣ p + 1) : q ∣ n := by
    have hlo := hp.factorization_pos_of_dvd hn0 hpn
    have hhi : ¬ 2 ≤ n.factorization p := fun h =>
      hp5 ((hrepeat p).mp ⟨hp, hp2, (hp.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    apply hsend p q hp hpn hq hq2
    simpa [f, show n.factorization p = 1 by omega, Nat.add_comm] using hqp
  have unique (p q : ℕ) (hp : p.Prime) (hpt : 2 < p) (hp5 : p ≠ 5) (hpn : p ∣ n)
      (hyp : 3 ∣ p + 1) (hq : q.Prime) (hqt : 2 < q) (hq5 : q ≠ 5) (hqn : q ∣ n)
      (hyq : 3 ∣ q + 1) : p = q := by
    apply hthree.unique
    · exact ⟨Nat.mem_primeFactors.mpr ⟨hp,hpn,hn0⟩, by omega, hp5, hyp⟩
    · exact ⟨Nat.mem_primeFactors.mpr ⟨hq,hqn,hn0⟩, by omega, hq5, hyq⟩
  intro s hs h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h769 := seed 64 769 h (by norm_num) (by decide) (by decide +kernel)
    have h11 := nextp 769 11 (by norm_num) (by decide) (by decide) h769 (by norm_num) (by decide) (by decide +kernel)
    have h3666499598977 := seed 64 3666499598977 h seed_large_prime (by decide) (by decide +kernel)
    have h113 := nextp 3666499598977 113 seed_large_prime (by decide) (by decide) h3666499598977 (by norm_num) (by decide) (by decide +kernel)
    exact (by decide : (11 : ℕ) ≠ 113) (unique 11 113 (by norm_num) (by decide) (by decide) h11 (by decide +kernel) (by norm_num) (by decide) (by decide) h113 (by decide +kernel))
  · have h257 := seed 128 257 h (by norm_num) (by decide) (by decide +kernel)
    have h43 := nextp 257 43 (by norm_num) (by decide) (by decide) h257 (by norm_num) (by decide) (by decide +kernel)
    have h11 := nextp 43 11 (by norm_num) (by decide) (by decide) h43 (by norm_num) (by decide) (by decide +kernel)
    exact (by decide : (257 : ℕ) ≠ 11) (unique 257 11 (by norm_num) (by decide) (by decide) h257 (by decide +kernel) (by norm_num) (by decide) (by decide) h11 (by decide +kernel))
  · have h1655809 := seed 256 1655809 h (by norm_num) (by decide) (by decide +kernel)
    have h47 := nextp 1655809 47 (by norm_num) (by decide) (by decide) h1655809 (by norm_num) (by decide) (by decide +kernel)
    have h271 := nextp 1655809 271 (by norm_num) (by decide) (by decide) h1655809 (by norm_num) (by decide) (by decide +kernel)
    have h17 := nextp 271 17 (by norm_num) (by decide) (by decide) h271 (by norm_num) (by decide) (by decide +kernel)
    exact (by decide : (47 : ℕ) ≠ 17) (unique 47 17 (by norm_num) (by decide) (by decide) h47 (by decide +kernel) (by norm_num) (by decide) (by decide) h17 (by decide +kernel))
  · have h19457 := seed 512 19457 h (by norm_num) (by decide) (by decide +kernel)
    have h23 := nextp 19457 23 (by norm_num) (by decide) (by decide) h19457 (by norm_num) (by decide) (by decide +kernel)
    exact (by decide : (19457 : ℕ) ≠ 23) (unique 19457 23 (by norm_num) (by decide) (by decide) h19457 (by decide +kernel) (by norm_num) (by decide) (by decide) h23 (by decide +kernel))
  · have h1503233 := seed 2048 1503233 h (by norm_num) (by decide) (by decide +kernel)
    have h23 := nextp 1503233 23 (by norm_num) (by decide) (by decide) h1503233 (by norm_num) (by decide) (by decide +kernel)
    exact (by decide : (1503233 : ℕ) ≠ 23) (unique 1503233 23 (by norm_num) (by decide) (by decide) h1503233 (by decide +kernel) (by norm_num) (by decide) (by decide) h23 (by decide +kernel))
  · have h163841 := seed 8192 163841 h (by norm_num) (by decide) (by decide +kernel)
    have h47 := nextp 163841 47 (by norm_num) (by decide) (by decide) h163841 (by norm_num) (by decide) (by decide +kernel)
    exact (by decide : (163841 : ℕ) ≠ 47) (unique 163841 47 (by norm_num) (by decide) (by decide) h163841 (by decide +kernel) (by norm_num) (by decide) (by decide) h47 (by decide +kernel))
  · have h65537 := seed 32768 65537 h (by norm_num) (by decide) (by decide +kernel)
    have h11 := nextp 65537 11 (by norm_num) (by decide) (by decide) h65537 (by norm_num) (by decide) (by decide +kernel)
    exact (by decide : (65537 : ℕ) ≠ 11) (unique 65537 11 (by norm_num) (by decide) (by decide) h65537 (by decide +kernel) (by norm_num) (by decide) (by decide) h11 (by decide +kernel))

end FiveChains

/- # Excluding three fifth-component exponents using the unique sources of 3 and 7 -/

namespace FiveChains
private lemma prime_39714817 : Nat.Prime 39714817 := by
  refine lucas_primality 39714817 (11 : ZMod 39714817) ?_ (fun q hq hd => ?_)
  · reduce_mod_char
  · have e : 39714817 - 1 = [2 ^ 17, 3, 101].prod := by norm_num
    rw [e] at hd
    obtain ⟨d, hs, hqs⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · have eq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqs)
      subst q
      reduce_mod_char
      decide +kernel
    · have eq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hqs
      subst q
      reduce_mod_char
      decide +kernel
    · have eq : q = 101 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hqs
      subst q
      reduce_mod_char
      decide +kernel

lemma high_exponents {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrepeat : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (huniq : ∀ t ∈ ({3, 7} : Finset ℕ), ∃! q, q ∈ n.primeFactors ∧ q ≠ 2 ∧ q ≠ 5 ∧ t ∣ q + 1) :
    ∀ s ∈ [16,17,18], n.factorization 5 % (2 ^ (s+1)) ≠ 2 ^ s := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have h5sq := ((hrepeat 5).mpr rfl).2.2
  have h5n : 5 ∣ n := (show 5 ∣ 5 ^ 2 by decide).trans h5sq
  let f (p : ℕ) := 1 + p ^ n.factorization p
  have hsend (p q : ℕ) (hp : p.Prime) (hpn : p ∣ n) (hq : q.Prime)
      (hq2 : 2 < q) (hd : q ∣ f p) : q ∣ n := by
    have hall := Finset.dvd_prod_of_mem f (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩)
    have heq : ∏ p ∈ n.primeFactors, f p = 2 * n :=
      OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
    rw [heq] at hall
    exact (hq.dvd_mul.mp (hd.trans hall)).resolve_left
      (fun h => (Nat.not_dvd_of_pos_of_lt (by decide) hq2) h)
  have seed (d p : ℕ) (hm : n.factorization 5 % (2 * d) = d)
      (hp : p.Prime) (hp2 : 2 < p) (hd : p ∣ 5 ^ d + 1) : p ∣ n := by
    have he := Nat.mod_add_div (n.factorization 5) (2 * d)
    rw [hm] at he
    let v := (n.factorization 5) / (2 * d)
    have hf : n.factorization 5 = d * (2 * v + 1) := by dsimp [v]; nlinarith
    apply hsend 5 p (by decide) h5n hp hp2
    change p ∣ 1 + 5 ^ n.factorization 5
    rw [hf, pow_mul, Nat.add_comm]
    exact hd.trans (by simpa using (show Odd (2 * v + 1) from ⟨v, rfl⟩).nat_add_dvd_pow_add_pow (5 ^ d) 1)
  have nextp (p q : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5) (hpn : p ∣ n)
      (hq : q.Prime) (hq2 : 2 < q) (hqp : q ∣ p + 1) : q ∣ n := by
    have hlo := hp.factorization_pos_of_dvd hn0 hpn
    have hhi : ¬ 2 ≤ n.factorization p := fun h =>
      hp5 ((hrepeat p).mp ⟨hp, hp2, (hp.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    apply hsend p q hp hpn hq hq2
    simpa [f, show n.factorization p = 1 by omega, Nat.add_comm] using hqp
  have unique (t : ℕ) (ht : t ∈ ({3, 7} : Finset ℕ)) (p q : ℕ) (hp : p.Prime) (hpt : 2 < p) (hp5 : p ≠ 5) (hpn : p ∣ n)
      (hyp : t ∣ p + 1) (hq : q.Prime) (hqt : 2 < q) (hq5 : q ≠ 5) (hqn : q ∣ n)
      (hyq : t ∣ q + 1) : p = q := by
    apply (huniq t ht).unique
    · exact ⟨Nat.mem_primeFactors.mpr ⟨hp,hpn,hn0⟩, by omega, hp5, hyp⟩
    · exact ⟨Nat.mem_primeFactors.mpr ⟨hq,hqn,hn0⟩, by omega, hq5, hyq⟩
  intro s hs h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · have h39714817 := seed 65536 39714817 h prime_39714817 (by decide) (by decide +kernel)
    have h11 := nextp 39714817 11 prime_39714817 (by decide) (by decide) h39714817 (by norm_num) (by decide) (by decide +kernel)
    have h138863 := nextp 39714817 138863 prime_39714817 (by decide) (by decide) h39714817 (by norm_num) (by decide) (by decide +kernel)
    exact (by decide : (11 : ℕ) ≠ 138863) (unique 3 (by decide) 11 138863 (by norm_num) (by decide) (by decide) h11 (by decide +kernel) (by norm_num) (by decide) (by decide) h138863 (by decide +kernel))
  · have h786433 := seed 131072 786433 h (by norm_num) (by decide) (by decide +kernel)
    have h11 := nextp 786433 11 (by norm_num) (by decide) (by decide) h786433 (by norm_num) (by decide) (by decide +kernel)
    have h35747 := nextp 786433 35747 (by norm_num) (by decide) (by decide) h786433 (by norm_num) (by decide) (by decide +kernel)
    exact (by decide : (11 : ℕ) ≠ 35747) (unique 3 (by decide) 11 35747 (by norm_num) (by decide) (by decide) h11 (by decide +kernel) (by norm_num) (by decide) (by decide) h35747 (by decide +kernel))
  · have h14155777 := seed 262144 14155777 h (by norm_num) (by decide) (by decide +kernel)
    have h13 := nextp 14155777 13 (by norm_num) (by decide) (by decide) h14155777 (by norm_num) (by decide) (by decide +kernel)
    exact (by decide : (13 : ℕ) ≠ 14155777) (unique 7 (by decide) 13 14155777 (by norm_num) (by decide) (by decide) h13 (by decide +kernel) (by norm_num) (by decide) (by decide) h14155777 (by decide +kernel))

end FiveChains

/- # Joint residue obstructions from the two prime-power sources -/

namespace FiveMixed

theorem power_source {b d e r : ℕ} (hd : r ∣ b ^ d + 1) (he : e % (2 * d) = d) :
    r ∣ 1 + b ^ e := by
  have h := Nat.mod_add_div e (2 * d)
  rw [he] at h
  let t := e / (2 * d)
  have he' : e = d * (2 * t + 1) := by dsimp [t]; nlinarith
  rw [he', pow_mul, add_comm]
  exact hd.trans (by simpa using (show Odd (2*t+1) from ⟨t, rfl⟩).nat_add_dvd_pow_add_pow (b^d) 1)

theorem two_source_exclusions {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hrep : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) (h2 : 2 ∣ n) :
    (n.factorization 5 % 4 = 2 → padicValNat 2 n % 12 ≠ 6) ∧
    (n.factorization 5 % 8 = 4 → padicValNat 2 n % 52 ≠ 26) := by
  have hn := hu.2.ne'
  let f (p : ℕ) := 1 + p ^ n.factorization p
  have bal : ∏ p ∈ n.primeFactors, f p = 2*n :=
    OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hu
  have mem (p : ℕ) (hp : p.Prime) (hd : p ∣ n) : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩
  have m2 := mem 2 Nat.prime_two h2
  have m5 := mem 5 (by norm_num) ((show 5 ∣ 5^2 by decide).trans (((hrep 5).mpr rfl).2.2))
  have noDup (r p q : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hr5 : r ≠ 5) (hpq : p ≠ q)
      (mp : p ∈ n.primeFactors) (mq : q ∈ n.primeFactors) (dp : r ∣ f p) (dq : r ∣ f q) : False := by
    have hs : ({p,q} : Finset ℕ) ⊆ n.primeFactors :=
      Finset.insert_subset mp (Finset.singleton_subset_iff.mpr mq)
    have dh := Finset.prod_dvd_prod_of_subset _ _ f hs
    rw [Finset.prod_pair hpq, bal] at dh
    have hmul : r^2 ∣ 2*n := by simpa [pow_two] using (mul_dvd_mul dp dq).trans dh
    have hc := (Nat.coprime_primes hr Nat.prime_two).mpr hr2
    have hsq : r^2 ∣ n := (hc.pow_left 2).dvd_of_dvd_mul_left hmul
    exact hr5 ((hrep r).mp ⟨hr, hr2, hsq⟩)
  have fa : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  constructor
  · intro he ha
    have d5 : 13 ∣ f 5 := power_source (by decide : 13 ∣ 5^2+1) he
    have d2 : 13 ∣ f 2 := by
      change 13 ∣ 1+2^n.factorization 2
      rw [fa]
      exact power_source (by decide : 13 ∣ 2^6+1) ha
    exact noDup 13 2 5 (by decide) (by decide) (by decide) (by decide) m2 m5 d2 d5
  · intro he ha
    have d5 : 313 ∣ f 5 := power_source (by decide : 313 ∣ 5^4+1) he
    have hdiv := Finset.dvd_prod_of_mem f m5
    rw [bal] at hdiv
    have h313 : Nat.Prime 313 := by norm_num
    have divide := (h313.dvd_mul.mp (d5.trans hdiv)).resolve_left (by decide : ¬313 ∣ 2)
    have simple : n.factorization 313 = 1 := by
      have hlo := h313.factorization_pos_of_dvd hn divide
      have hhi : ¬2 ≤ n.factorization 313 := fun h => (by decide : 313 ≠ 5)
        ((hrep 313).mp ⟨h313, by decide, (h313.pow_dvd_iff_le_factorization hn).mpr h⟩)
      omega
    have d313 : 157 ∣ f 313 := by simp [f, simple]
    have d2 : 157 ∣ f 2 := by
      change 157 ∣ 1+2^n.factorization 2
      rw [fa]
      exact power_source (by decide : 157 ∣ 2^26+1) ha
    exact noDup 157 2 313 (by norm_num) (by decide) (by decide) (by decide)
      m2 (mem 313 h313 divide) d2 d313

theorem multiple_64 {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hr : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) (he : Even (n.factorization 5))
    (h8 : n.factorization 5 % 16 ≠ 8) (h16 : n.factorization 5 % 32 ≠ 16)
    (h32 : n.factorization 5 % 64 ≠ 32) (ha : padicValNat 2 n % 156 = 78) :
    64 ∣ n.factorization 5 := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
  obtain ⟨hx,hy⟩ := two_source_exclusions hu hr h2
  have ee2 : n.factorization 5 % 4 ≠ 2 := fun h => hx h (by omega)
  have ee4 : n.factorization 5 % 8 ≠ 4 := fun h => hy h (by omega)
  obtain ⟨t, ht⟩ := he
  omega

end FiveMixed

/- # Disjoint branches from the two prime-power factors -/

namespace FiveTree

theorem separate {n u v : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hrep : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) (h2 : 2 ∣ n)
    (up : u.Prime) (vp : v.Prime) (ul : 5 < u) (vl : 5 < v)
    (ud : u ∣ 1+5^n.factorization 5) (vd : v ∣ 1+2^padicValNat 2 n) :
    u ≠ v ∧ ¬ u ∣ v+1 ∧ ¬ v ∣ u+1 ∧
    ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 5 → r ∣ u+1 → ¬r ∣ v+1 := by
  have hn := hu.2.ne'
  let f (p : ℕ) := 1 + p ^ n.factorization p
  have bal : ∏ p ∈ n.primeFactors, f p = 2*n := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hu
  have mem (p : ℕ) (hp : p.Prime) (h : p ∣ n) : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, h, hn⟩
  have m2 := mem 2 Nat.prime_two h2
  have m5 := mem 5 (by decide) ((show 5 ∣ 5^2 by decide).trans (((hrep 5).mpr rfl).2.2))
  have ud' : u ∣ f 5 := ud
  have vd' : v ∣ f 2 := by simpa [f, Nat.factorization_def n Nat.prime_two] using vd
  have active {x r : ℕ} (hr : r.Prime) (hr2 : 2 < r) (mx : x ∈ n.primeFactors) (hd : r ∣ f x) : r ∣ n := by
    have hh := Finset.dvd_prod_of_mem f mx
    rw [bal] at hh
    exact (hr.dvd_mul.mp (hd.trans hh)).resolve_left (Nat.not_dvd_of_pos_of_lt (by decide) hr2)
  have udiv := active up (by omega) m5 ud'
  have vdiv := active vp (by omega) m2 vd'
  have simple {r : ℕ} (hr : r.Prime) (hl : 5 < r) (hd : r ∣ n) : f r = r+1 := by
    have hlo := hr.factorization_pos_of_dvd hn hd
    have hhi : ¬2 ≤ n.factorization r := fun hh => hl.ne' ((hrep r).mp
      ⟨hr, by omega, (hr.pow_dvd_iff_le_factorization hn).mpr hh⟩)
    simp [f, show n.factorization r = 1 by omega, add_comm]
  have mu := mem u up udiv
  have mv := mem v vp vdiv
  have su := simple up ul udiv
  have sv := simple vp vl vdiv
  have noDup {r p q : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hr5 : r ≠ 5) (hpq : p ≠ q)
      (mp : p ∈ n.primeFactors) (mq : q ∈ n.primeFactors) (dp : r ∣ f p) (dq : r ∣ f q) : False := by
    have hs : ({p,q} : Finset ℕ) ⊆ n.primeFactors := Finset.insert_subset mp (Finset.singleton_subset_iff.mpr mq)
    have dh := Finset.prod_dvd_prod_of_subset _ _ f hs
    rw [Finset.prod_pair hpq, bal] at dh
    have hmul : r^2 ∣ 2*n := by simpa [pow_two] using (mul_dvd_mul dp dq).trans dh
    have hc := (Nat.coprime_primes hr Nat.prime_two).mpr hr2
    exact hr5 ((hrep r).mp ⟨hr, hr2, (hc.pow_left 2).dvd_of_dvd_mul_left hmul⟩)
  have hne : u ≠ v := by
    rintro rfl
    exact noDup up (by omega) (by omega) (by decide) m5 m2 ud' vd'
  exact ⟨hne, fun hd => noDup up (by omega) (by omega) (by omega) m5 mv ud' (sv ▸ hd),
    fun hd => noDup vp (by omega) (by omega) (by omega) m2 mu vd' (su ▸ hd),
    fun r hr hr2 hr5 hx hy => noDup hr hr2 hr5 hne mu mv (su ▸ hx) (sv ▸ hy)⟩

theorem source_pow {b d e r : ℕ} (hd : r ∣ b ^ d + 1) (he : e % (2 * d) = d) : r ∣ 1 + b ^ e := by
  have h := Nat.mod_add_div e (2 * d)
  rw [he] at h
  let t := e / (2 * d)
  have he' : e = d * (2 * t + 1) := by dsimp [t]; nlinarith
  rw [he', pow_mul, add_comm]
  exact hd.trans (by simpa using (show Odd (2*t+1) from ⟨t, rfl⟩).nat_add_dvd_pow_add_pow (b^d) 1)

theorem excludes {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hr : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (he : n.factorization 5 % 4 = 2) :
    ∀ d ∈ ({3, 5, 11, 23, 31, 43, 59, 73, 97, 103, 107, 109, 113, 127, 191, 197} : Finset ℕ),
        padicValNat 2 n % (4*d) ≠ 2*d := by
  intro d hd ha
  have ar (q : ℕ) (hq : q.Prime) (hl : 5 < q) (hp : q ∣ 2^(2*d)+1)
      (hfed : q = 13 ∨ 13 ∣ q+1 ∨ 7 ∣ q+1) (hd0 : 0 < d) : False := by
    have hp2 : 2 ∣ n := dvd_of_one_le_padicValNat (by
      by_contra! hh
      have hz : padicValNat 2 n = 0 := by omega
      simp [hz] at ha
      omega)
    have hz := source_pow (by decide : 13 ∣ 5^2+1) he
    have hv := source_pow hp (by simpa [show 2*(2*d)=4*d by omega] using ha)
    obtain ⟨hne, hn13, _, hn7⟩ := separate hu hr hp2 (by decide) hq (by decide) hl hz hv
    rcases hfed with hh | hh | hh
    · exact hne hh.symm
    · exact hn13 hh
    · exact hn7 7 (by decide) (by decide) (by decide) (by decide) hh
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ar 13 (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact ar 41 (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact ar 2113 (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact ar 1013 (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact ar 49477 (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact ar 101653 (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact ar 3541 (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact ar 293 (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact ar 389 (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact ar 41201 (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact ar 857 (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact ar 5669 (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact ar 58309 (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact ar 18797 (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact ar 3821 (by norm_num) (by decide) (by decide +kernel) (by decide) (by decide)
  · exact ar 52009 (by norm_num) (by decide) (by decide +kernel) (by decide) (by decide)

end FiveTree

namespace FiveMixed

private def square_residue (b : ℕ) : ℕ → ℕ
  | 0 => 5 % b
  | s+1 => (square_residue b s)^2 % b

private theorem square_residue_eq (b s : ℕ) : square_residue b s = 5^(2^s) % b := by
  induction s with
  | zero => simp [square_residue]
  | succ s ih =>
    rw [square_residue, ih, pow_succ (2 : ℕ), pow_mul]
    exact (Nat.pow_mod _ _ _).symm

private theorem checked_divisor (b s : ℕ) (hb : 1 < b)
    (h : square_residue b s + 1 = b) : b ∣ 5^(2^s)+1 := by
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, ← square_residue_eq, Nat.mod_eq_of_lt hb, h, Nat.mod_self]

/-- An odd divisor suffices for the congruence obstruction, even when its
factorization is unknown. -/
theorem exclude_divisor {n d b : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hr : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (he : Even (n.factorization 5))
    (h3u : ∃! q, q ∈ n.primeFactors ∧ q ≠ 2 ∧ q ≠ 5 ∧ 3 ∣ q+1)
    (hb : Odd b) (hm : b % 3 = 2) (hd : b ∣ 5 ^ d + 1) :
    n.factorization 5 % (2*d) ≠ d := by
  intro h
  obtain ⟨hdouble,hmn,hm2,hm5,hm3⟩ := FiveCore.half_shift_properties hu hr he
  have hfull := power_source hd h
  rw [add_comm, ← hdouble] at hfull
  have hbdiv := hb.coprime_two_right.dvd_of_dvd_mul_left hfull
  obtain ⟨q,hq,hqb,hq3⟩ := FiveDescent.prime_two_mod_three hm
  have := FiveDescent.factor_mod_three hu.2.ne' hr h3u hmn hm2 hm5 hm3 hq (hqb.trans hbdiv)
  omega

/-- FactorDB supplies the trial divisors. Lean verifies their residues and
divisibility directly, without any primality assumption. -/
theorem additional_divisors {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hr : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (he : Even (n.factorization 5))
    (h3u : ∃! q, q ∈ n.primeFactors ∧ q ≠ 2 ∧ q ≠ 5 ∧ 3 ∣ q+1) :
    ∀ s ∈ [10,12,14,19,20], n.factorization 5 % (2^(s+1)) ≠ 2^s := by
  intro s hs
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact exclude_divisor (d := 2^10) (b := 222098200322834700098885633) hu hr he h3u
      (by decide) (by decide) (checked_divisor _ 10 (by decide) (by decide +kernel))
  · exact exclude_divisor (d := 2^12) (b := 125960554963956072449) hu hr he h3u
      (by decide) (by decide) (checked_divisor _ 12 (by decide) (by decide +kernel))
  · exact exclude_divisor (d := 2^14) (b := 1367005311397627489855671697409) hu hr he h3u
      (by decide) (by decide) (checked_divisor _ 14 (by decide) (by decide +kernel))
  · exact exclude_divisor (d := 2^19) (b := 7340033) hu hr he h3u
      (by decide) (by decide) (checked_divisor _ 19 (by decide) (by decide +kernel))
  · exact exclude_divisor (d := 2^20) (b := 729938285969318871041) hu hr he h3u
      (by decide) (by decide) (checked_divisor _ 20 (by decide) (by decide +kernel))

/-- The small dyadic exclusions combine with both mixed congruences. -/
private theorem extend_two_power {s e : ℕ} (hd : 2^s ∣ e)
    (hx : e % (2^(s+1)) ≠ 2^s) : 2^(s+1) ∣ e := by
  obtain ⟨k, hk⟩ := hd
  rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
  · refine ⟨j, ?_⟩
    rw [hk, hj, pow_succ]
    ring
  · exfalso
    apply hx
    have he : e = 2^s + 2^(s+1)*j := by rw [hk,hj,pow_succ]; ring
    have hpos := Nat.two_pow_pos s
    rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by rw [pow_succ]; omega)]

theorem multiple_2097152 {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hr : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (he : Even (n.factorization 5))
    (h8 : n.factorization 5 % 16 ≠ 8) (h16 : n.factorization 5 % 32 ≠ 16)
    (h32 : n.factorization 5 % 64 ≠ 32)
    (hunique : ∀ p ∈ ({3,7} : Finset ℕ), ∃! q, q ∈ n.primeFactors ∧ q ≠ 2 ∧ q ≠ 5 ∧ p ∣ q+1)
    (ha : padicValNat 2 n % 156 = 78) : 2097152 ∣ n.factorization 5 := by
  have h64 := multiple_64 hu hr he h8 h16 h32 ha
  have h3u := hunique 3 (by decide)
  have hsep := FiveChains.additional_exponents hu hr h3u
  have hhigh := FiveChains.high_exponents hu hr hunique
  have hdiv := additional_divisors hu hr he h3u
  have run (k : ℕ) (hk : 6 ≤ k) (ht : k ≤ 21) : 2^k ∣ n.factorization 5 := by
    induction k, hk using Nat.le_induction with
    | base => exact h64
    | succ k hlo ih =>
      apply extend_two_power (ih (by omega))
      have hlt : k < 21 := by omega
      interval_cases k <;> first | exact hsep _ (by decide) | exact hhigh _ (by decide) | exact hdiv _ (by decide)
  exact run 21 (by decide) (by decide)

end FiveMixed

#print axioms FiveNonres.nonresidue_prime
#print axioms FiveCore.terminal_prime
#print axioms FiveDescent.next_generation
#print axioms FiveCore.second_generation
#print axioms FiveChains.additional_exponents
#print axioms FiveChains.high_exponents
#print axioms FiveMixed.two_source_exclusions
#print axioms FiveMixed.multiple_64
#print axioms FiveTree.separate
#print axioms FiveTree.excludes
#print axioms FiveMixed.additional_divisors
#print axioms FiveMixed.multiple_2097152
