import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.FieldTheory.Finite.Basic

/-! Infinite families of excluded exponents for the unitary-perfect branch with a single repeated odd prime, three. -/

/-
If three is the unique repeated odd prime, the successor of a prime in either
seed cannot contain the square of an odd prime other than three. Applying
Euler's criterion to the binary seed excludes two families of periods.
The Euler-criterion and Dirichlet arguments build on AlfredMelson's merged
progression sieve for the ternary exponent congruent to two modulo four.
-/
namespace UnitarySquareSieve

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

private theorem simple_factorization {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) :
    ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
  intro p hp hp2 hp3
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpos := hprime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
  by_contra hne
  have hpow := (hprime.pow_dvd_iff_le_factorization hn.2.ne').mpr (show 2 ≤ n.factorization p by omega)
  exact hp3 ((hs p).mp ⟨hprime, hp2, hpow⟩)

theorem square_free_seed_successors {n q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hr : r.Prime)
    (hr2 : r ≠ 2) (hr3 : r ≠ 3) (hsq : q * q ∣ r + 1) :
    (¬ r ∣ 2 ^ padicValNat 2 n + 1) ∧ (¬ r ∣ 1 + 3 ^ n.factorization 3) := by
  have h3n := (dvd_pow_self 3 two_ne_zero).trans ((hs 3).mpr rfl).2.2
  have h3 := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 3), h3n, hn.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn h3 (by decide) (simple_factorization hn hs)
  rw [Nat.factorization_def n Nat.prime_two] at E
  obtain ⟨_,binary,_,_,_,square,ternary,_⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := n.factorization 3) (by decide)) E
  have hqS : q ∉ ({3} : Finset ℕ) := by simpa using hq3
  have hrS : r ∉ ({3} : Finset ℕ) := by simpa using hr3
  exact ⟨fun hd => square q hq hq2 hqS r (binary r hr hr2 hrS hd) hsq,
         fun hd => square q hq hq2 hqS r (ternary r hr hr2 hrS hd) hsq⟩

private theorem seven_not_binary (a : ℕ) : ¬ 7 ∣ 2^a+1 := by
  intro h
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at hz
  obtain ⟨k,hk⟩ : ∃ k, a = 3*k+a%3 := ⟨a/3, (Nat.div_add_mod _ _).symm⟩
  nth_rw 1 [hk] at hz
  rw [pow_add,pow_mul, show (2:ZMod 7)^3 = 1 by decide, one_pow, one_mul] at hz
  have hl : a % 3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases h : a%3 <;> exact absurd hz (by decide)

/-- Whenever the ternary seed also misses seven, its occurrence in n has a
unique simple prime supplier. This includes all five small exponents. -/
theorem seven_supplier {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (h7 : 7 ∣ n) (ht : ¬ 7 ∣ 1 + 3 ^ n.factorization 3) :
    ∃! p : ℕ, p.Prime ∧ p ∣ n ∧ p % 7 = 6 := by
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  have h3n := (dvd_pow_self 3 two_ne_zero).trans ((hs 3).mpr rfl).2.2
  have h3 := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 3), h3n, hn.2.ne'⟩
  have seven : Nat.Prime 7 := by decide
  obtain ⟨hP, E⟩ := kernel_balance_one hn h3 (by decide) (simple_factorization hn hs)
  have hmem {p : ℕ} (hp : p.Prime) (hd : p ∣ n) (h2 : p ≠ 2) (h3 : p ≠ 3) : p ∈ P := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
      ⟨h2, Nat.mem_primeFactors.mpr ⟨hp, hd, hn.2.ne'⟩⟩, by simpa using h3⟩
  have h7P := hmem seven h7 (by decide) (by decide)
  have hd := (Finset.dvd_prod_of_mem (fun p : ℕ => p) h7P).mul_left
    (2 ^ (n.factorization 2 + 1) * 3 ^ n.factorization 3)
  change 7 ∣ _ at hd
  rw [← E] at hd
  have hprod := (seven.dvd_mul.mp hd).resolve_left (fun h =>
      (seven.dvd_mul.mp h).elim (seven_not_binary _) ht)
  obtain ⟨p, hp, hp7⟩ := (seven.prime.dvd_finsetProd_iff (fun p : ℕ => p+1)).mp hprod
  refine ⟨p, ⟨(hP p hp).1, Nat.dvd_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1), by omega⟩, ?_⟩
  intro q hq
  obtain ⟨_,_,huniq,_⟩ := facts hP
    (prime_dvd_prime_pow (z := 3) (e := n.factorization 3) (by decide)) E
  exact huniq 7 seven (by decide) (by decide) q
    (hmem hq.1 hq.2.1 (by have := hq.2.2; omega) (by have := hq.2.2; omega)) p hp
    (by have := hq.2.2; omega) hp7

theorem forbidden_binary_period {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hr : r.Prime) (hres : r % 200 = 99 ∨ r % 200 = 149) :
    padicValNat 2 n % (r - 1) ≠ r / 2 := by
  let : Fact r.Prime := ⟨hr⟩
  have hr8 : r % 8 = 3 ∨ r % 8 = 5 := by omega
  have hqr : legendreSym r 2 = -1 := by
    rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_eq_if_mod_eight]
    rcases hr8 with h | h <;> simp [h, show r % 2 = 1 by omega]
  have hpow := legendreSym.eq_pow r (2 : ℤ)
  rw [hqr] at hpow
  have hdiv : r ∣ 1 + 2 ^ (r / 2) := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast at hpow ⊢
    rw [← hpow]; simp
  intro ha
  have hd := hdiv.trans (one_add_pow_dvd_of_odd_mul (by rwa [show 2*(r/2) = r-1 by omega]))
  exact (square_free_seed_successors hn hs (q := 5) (by decide) (by decide) (by decide)
    hr (by omega) (by omega) (by omega)).1 (by simpa [add_comm] using hd)

/-- There are excluded exponents coprime to each prescribed odd modulus in
both the odd layer and the layer congruent to two modulo four. -/
theorem fresh_binary_periods (M L : ℕ) (hM : Odd M) (evenLayer : Bool) :
    ∃ a : ℕ, L < a ∧ a % 4 = (if evenLayer then 2 else 1) ∧ a.Coprime M ∧
      ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
        (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → padicValNat 2 n ≠ a := by
  let C : ℕ := if evenLayer then 150 else 100
  let R := C*M^2-1
  obtain ⟨k,hk⟩ := hM
  have hoddSq : M ^ 2 = 4*(k^2+k)+1 := by rw [hk]; ring
  have hR : R % 200 = (if evenLayer then 149 else 99) := by
    cases evenLayer <;> dsimp [R,C] <;> rw [hoddSq] <;> omega
  have hRM : M ∣ R+1 := by
    refine ⟨C*M, ?_⟩
    calc R+1 = C*M^2 := by cases evenLayer <;> dsimp [R,C] <;> omega
         _ = M*(C*M) := by ring
  have hc200 : R.Coprime 200 := by
    change R.gcd 200 = 1
    rw [Nat.gcd_comm, Nat.gcd_rec 200 R, hR]
    cases evenLayer <;> decide
  have hcM : R.Coprime M := by
    by_contra h
    obtain ⟨q,hq,hr,hm⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact hq.not_dvd_one ((Nat.dvd_add_iff_right hr).mpr (hm.trans hRM))
  obtain ⟨r,hrL,hr,hcon⟩ := Nat.forall_exists_prime_gt_and_modEq (2*L+2)
    (q := 200*M) (a := R) (by omega) (Nat.coprime_mul_iff_right.mpr ⟨hc200,hcM⟩)
  have hrres := Eq.trans (hcon.of_dvd (dvd_mul_right 200 M) : r % 200 = R % 200) hR
  have h1 : r+1 ≡ R+1 [MOD M] := (hcon.of_dvd (dvd_mul_left M 200)).add_right 1
  have hMr := Nat.modEq_zero_iff_dvd.mp (h1.trans (Nat.modEq_zero_iff_dvd.mpr hRM))
  have hres : r % 200 = 99 ∨ r % 200 = 149 := by cases evenLayer <;> simp_all
  refine ⟨r/2, by omega, by cases evenLayer <;> simp_all <;> omega, ?_, ?_⟩
  · by_contra h
    obtain ⟨q,hq,ha,hm⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hda : q ∣ 2*(r/2) := ha.mul_left _
    have hd2 : q ∣ 2 := (Nat.dvd_add_iff_right hda).mpr
      (by rw [show 2*(r/2)+2 = r+1 by omega]; exact hm.trans hMr)
    have heq := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd2
    subst q
    omega
  · intro n hn hs ha
    exact forbidden_binary_period hn hs hr hres (by rw [ha, Nat.mod_eq_of_lt (by omega)])

end UnitarySquareSieve

/-
Every sufficiently large prime s produces a larger prime q such that the
odd part s*q of an exponent in the given two-adic layer forces a square
factor of the shifted exponential. The argument uses the alternating
quotient congruence proved in adammcarter's kernel reduction.
-/
namespace UnitaryRoughSquare

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem rough_square_for_prime {b t s : ℕ} (hb : 2 ≤ b) (hs : s.Prime)
    (hlarge : b^(2^t)+1 < s) :
    ∃ q : ℕ, q.Prime ∧ s < q ∧ s ∣ q-1 ∧ q*q ∣ b^(2^t*s*q)+1 := by
  let x := b^(2^t)
  have hx : 1 < x := one_lt_pow₀ (by omega : 1 < b) (by positivity)
  change x+1 < s at hlarge
  have hsodd := hs.odd_of_ne_two (by omega)
  obtain ⟨Q, hQ, hQmod⟩ := exists_quot_mod (z := x) hsodd
  have hpow : x < x^s := by
    simpa using (pow_lt_pow_right₀ hx (show 1<s by omega))
  have hQ1 : Q ≠ 1 := by intro heq; rw [heq, mul_one] at hQ; omega
  obtain ⟨q, hq, hqQ⟩ := Nat.exists_prime_and_dvd hQ1
  have hqx : q ∣ 1 + x^s := by rw [hQ]; exact hqQ.mul_left _
  have hnot : ¬ q ∣ x+1 := by
    intro hd
    have hQs := Nat.ModEq.of_dvd hd hQmod
    have hqs := Nat.modEq_zero_iff_dvd.mp (hQs.symm.trans (Nat.modEq_zero_iff_dvd.mpr hqQ))
    have heq := (Nat.prime_dvd_prime_iff_eq hq hs).mp hqs
    have := Nat.le_of_dvd (show 0 < x+1 by omega) hd
    omega
  let : Fact q.Prime := ⟨hq⟩
  let : Fact s.Prime := ⟨hs⟩
  have hcast := (ZMod.natCast_eq_zero_iff _ _).mpr hqx
  push_cast at hcast
  have hneg : (-(x: ZMod q))^s = 1 := by rw [hsodd.neg_pow]; linear_combination -hcast
  have hne : -(x : ZMod q) ≠ 1 := by
    intro heq
    apply hnot
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination -heq
  have hnz : -(x : ZMod q) ≠ 0 := by
    intro heq
    rw [heq, zero_pow hs.ne_zero] at hneg
    exact zero_ne_one hneg
  have hord : orderOf (-(x : ZMod q)) = s := orderOf_eq_prime hneg hne
  have hsdiv := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hnz)
  rw [hord] at hsdiv
  have hsq : s < q := by have := Nat.le_of_dvd (by have := hq.two_le; omega) hsdiv; omega
  obtain ⟨T,hT,hTmod⟩ := exists_quot_mod (z := x^s) (hq.odd_of_ne_two (by omega))
  have hqz : q ∣ x^s+1 := by simpa [add_comm] using hqx
  have hqT := Nat.modEq_zero_iff_dvd.mp ((Nat.ModEq.of_dvd hqz hTmod).trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_refl q)))
  refine ⟨q,hq,hsq,hsdiv,?_⟩
  rw [pow_mul, pow_mul, ← add_comm, hT]
  exact mul_dvd_mul hqz hqT

theorem rough_square_all_layers (b t L : ℕ) (hb : 2 ≤ b) :
    ∃ s q : ℕ, s.Prime ∧ q.Prime ∧ L < s ∧ s < q ∧ s ∣ q-1 ∧
      Odd (s*q) ∧ q*q ∣ b^(2^t*s*q)+1 := by
  obtain ⟨s,hsL,hs⟩ := Nat.exists_infinite_primes (L + b^(2^t) + 2)
  obtain ⟨q,hq,hsq,hdiv,hpow⟩ := rough_square_for_prime (t := t) hb hs (by omega)
  have hbpow : 0 < b^(2^t) := by positivity
  refine ⟨s,q,hs,hq,by omega,hsq,hdiv,?_,hpow⟩
  exact (hs.odd_of_ne_two (by omega)).mul (hq.odd_of_ne_two (by omega))

theorem binary_ternary_squarefree {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hq : q.Prime) (hq3 : 3 < q) :
    (¬ q*q ∣ 2 ^ padicValNat 2 n + 1) ∧ (¬ q*q ∣ 3 ^ n.factorization 3 + 1) := by
  have h3n := (dvd_pow_self 3 two_ne_zero).trans ((hs 3).mpr rfl).2.2
  have h3 := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 3), h3n, hn.2.ne'⟩
  have hsimple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
    intro p hp hp2 hp3
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpos := hpr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    by_contra hne
    have hd := (hpr.pow_dvd_iff_le_factorization hn.2.ne').mpr (show 2 ≤ n.factorization p by omega)
    exact hp3 ((hs p).mp ⟨hpr,hp2,hd⟩)
  obtain ⟨hP,E⟩ := kernel_balance_one hn h3 (by decide) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hb := S_sq hP (prime_dvd_prime_pow (z := 3) (e := n.factorization 3) (by decide)) E
    hq (by omega) (by simp; omega)
  constructor
  · intro h; exact hb ((h.mul_right _).mul_right _)
  · intro h; rw [add_comm] at h; exact hb ((h.mul_left _).mul_right _)

/-- A single exponent excludes both seeds. Its odd part is a product of three
primes beyond any specified cutoff, with multiplicities allowed. -/
theorem simultaneous_excluded_layers (t L : ℕ) :
    ∃ s q r : ℕ, s.Prime ∧ q.Prime ∧ r.Prime ∧ L < s ∧ s < q ∧ s < r ∧
      Odd (s*q*r) ∧
      ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
        (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
        (padicValNat 2 n ≠ 2^t*(s*q*r)) ∧ (n.factorization 3 ≠ 2^t*(s*q*r)) := by
  obtain ⟨s,hsL,hs⟩ := Nat.exists_infinite_primes (L+2^(2^t)+3^(2^t)+5)
  have htwo : 0 < (2 : ℕ)^(2^t) := by positivity
  have hthree : 0 < (3 : ℕ)^(2^t) := by positivity
  have hs3 : 3 < s := by omega
  obtain ⟨q,hq,hqs,_,h2⟩ := rough_square_for_prime (t := t) (b := 2) (by decide) hs (by omega)
  obtain ⟨r,hr,hrs,_,h3⟩ := rough_square_for_prime (t := t) (b := 3) (by decide) hs (by omega)
  have hoq := hq.odd_of_ne_two (by omega)
  have hor := hr.odd_of_ne_two (by omega)
  refine ⟨s,q,r,hs,hq,hr,by omega,hqs,hrs,((hs.odd_of_ne_two (by omega)).mul hoq).mul hor,?_⟩
  intro n hn hS
  constructor
  · intro ha
    apply (binary_ternary_squarefree hn hS hq (by omega)).1
    rw [ha, show 2^t*(s*q*r) = (2^t*s*q)*r by ring, pow_mul]
    exact h2.trans (by simpa using hor.nat_add_dvd_pow_add_pow (2^(2^t*s*q)) 1)
  · intro he
    apply (binary_ternary_squarefree hn hS hr (by omega)).2
    rw [he, show 2^t*(s*q*r) = (2^t*s*r)*q by ring, pow_mul]
    exact h3.trans (by simpa using hoq.nat_add_dvd_pow_add_pow (3^(2^t*s*r)) 1)

end UnitaryRoughSquare

namespace TernaryPrimeWitness

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-- Euler's criterion supplies a prime of the ternary seed. Its successor
would spend two factors of 5, whereas 5 is simple. -/
theorem forbidden_period {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hr : r.Prime) (h4 : r % 4 = 1) (h3 : r % 3 = 2) (h25 : 25 ∣ r+1) :
    n.factorization 3 % (r-1) ≠ r/2 := by
  let : Fact r.Prime := ⟨hr⟩
  have h3mod : (r : ℤ) % 3 = 2 := by omega
  have hleg : legendreSym r 3 = -1 := by
    have qr := legendreSym.quadratic_reciprocity_one_mod_four (p:=r) (q:=3) h4 (by decide)
    norm_num1 at qr
    rw [← qr, legendreSym.mod 3 (r:ℤ)]
    change legendreSym 3 ((r:ℤ)%3) = -1
    rw [h3mod, legendreSym.at_two (p:=3) (by decide)]
    norm_num [ZMod.χ₈_nat_eq_if_mod_eight]
  have hpow := legendreSym.eq_pow r (3 : ℤ)
  rw [hleg] at hpow
  have hrdiv : r ∣ 1 + 3 ^ (r/2) := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast at hpow ⊢
    rw [← hpow]
    simp
  intro hperiod
  have hrd := hrdiv.trans (one_add_pow_dvd_of_odd_mul (z:=3)
    (by rwa [show 2*(r/2) = r-1 by omega]))
  exact (UnitarySquareSieve.square_free_seed_successors hn hs (q:=5) (by decide) (by decide)
    (by decide) hr (by omega) (by omega) h25).2 hrd

/-- In each positive two-adic layer, there are arbitrarily large excluded
ternary periods coprime to any given odd number. Their prime witness r equals
twice the period plus one and its successor is a multiple of 25. The
Dirichlet construction builds on @AlfredMelson's work on the first layer. -/
theorem fresh_periods (t M L : ℕ) (ht : 1 ≤ t) (hM : Odd M) :
    ∃ r : ℕ, r.Prime ∧ L < r/2 ∧ (r/2) % (2^(t+1)) = 2^t ∧
      (r/2).Coprime M ∧ 25 ∣ r+1 ∧
      ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
        (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
        n.factorization 3 % (r-1) ≠ r/2 := by
  let A : ℕ := 2^(t+2)
  let B : ℕ := 75*M
  have hBodd : Odd B := (by decide : Odd (75:ℕ)).mul hM
  have hBpos := Nat.pos_of_ne_zero (show B ≠ 0 by
    have ho := Nat.odd_iff.mp hBodd; omega)
  have hApos : 0 < A := Nat.pow_pos (by decide)
  have hAB : A.Coprime B := (Nat.coprime_two_left.mpr hBodd).pow_left (t+2)
  obtain ⟨R, hRa, hRb⟩ := Nat.chineseRemainder hAB (2^(t+1)+1) (B-1)
  have hval : Odd (2^(t+1)+1) := by
    refine ⟨2^t, ?_⟩
    rw [pow_succ]; omega
  have hcA : R.Coprime A := by
    change Nat.gcd R A = 1
    rw [hRa.gcd_eq]
    exact (Nat.coprime_two_right.mpr hval).pow_right (t+2)
  have hcB : R.Coprime B := by
    change Nat.gcd R B = 1
    rw [hRb.gcd_eq]
    exact (Nat.coprime_self_sub_left (by omega : 1 ≤ B)).mpr (Nat.coprime_one_left _)
  obtain ⟨r,hrL,hr,hcon⟩ := Nat.forall_exists_prime_gt_and_modEq (2*L+6)
    (q:=A*B) (a:=R) (by positivity) (Nat.coprime_mul_iff_right.mpr ⟨hcA,hcB⟩)
  have hrA := (hcon.of_dvd (dvd_mul_right A B)).trans hRa
  have hrB := (hcon.of_dvd (dvd_mul_left B A)).trans hRb
  have hBdr : B ∣ r+1 := Nat.modEq_zero_iff_dvd.mp
    (show r+1 ≡ 0 [MOD B] from (hrB.add_right 1).trans (by simp [show B-1+1=B by omega]))
  have h25 : 25 ∣ r+1 := (show 25 ∣ B from ⟨3*M, by dsimp [B]; ring⟩).trans hBdr
  have h3d : 3 ∣ r+1 := (show 3 ∣ B from ⟨25*M, by dsimp [B]; ring⟩).trans hBdr
  have hMd : M ∣ r+1 := (dvd_mul_left M 75).trans hBdr
  have h4l : 4 ∣ A := pow_dvd_pow 2 (by omega : 2 ≤ t+2)
  have h4r : 4 ∣ 2^(t+1) := pow_dvd_pow 2 (by omega : 2 ≤ t+1)
  have hr4con : r ≡ 1 [MOD 4] := (hrA.of_dvd h4l).trans (by
    simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr h4r).add_right 1)
  have hr4 : r % 4 = 1 := hr4con
  have h1pos : 1 < 2^(t+1) := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega)
  have hrval : r % A = 2^(t+1)+1 := by
    apply (show r % A = (2^(t+1)+1)%A from hrA).trans
    apply Nat.mod_eq_of_lt
    dsimp only [A]
    rw [show t+2=t+1+1 by omega, pow_succ]
    omega
  have hexact : (r/2) % (2^(t+1)) = 2^t := by
    rw [← Nat.mod_mul_left_div_self]
    rw [← pow_succ]
    change r % A / 2 = _
    rw [hrval, pow_succ]
    omega
  refine ⟨r, hr, by omega, hexact, ?_, h25, fun n hn hs =>
    forbidden_period hn hs hr hr4 (by omega) h25⟩
  by_contra h
  obtain ⟨q,hq,ha,hm⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hd : q ∣ 2*(r/2) := ha.mul_left _
  have h2 : q ∣ 2 := (Nat.dvd_add_iff_right hd).mpr
    (by rw [show 2*(r/2)+2 = r+1 by omega]; exact hm.trans hMd)
  have heq := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2
  subst q
  have ho := Nat.odd_iff.mp hM
  omega

end TernaryPrimeWitness

/- Two distinct sources of seven exclude ternary exponents four modulo eight. -/

namespace TernarySevenCollision

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-- When the exponent is four modulo eight, 41 is a source of 7.
A second prime of the ternary seed cannot also supply 7. -/
theorem forbidden_period {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hr : r.Prime) (hr41 : r ≠ 41) (hres : r % 336 = 41) :
    n.factorization 3 % (r-1) ≠ r/2 := by
  intro hperiod
  let : Fact r.Prime := ⟨hr⟩
  have h3mod : (r : ℤ) % 3 = 2 := by omega
  have hleg : legendreSym r 3 = -1 := by
    have qr := legendreSym.quadratic_reciprocity_one_mod_four (p:=r) (q:=3) (by omega) (by decide)
    norm_num1 at qr
    rw [← qr, legendreSym.mod 3 (r:ℤ)]
    change legendreSym 3 ((r:ℤ)%3) = -1
    rw [h3mod, legendreSym.at_two (p:=3) (by decide)]
    norm_num [ZMod.χ₈_nat_eq_if_mod_eight]
  have hpow := legendreSym.eq_pow r (3 : ℤ)
  rw [hleg] at hpow
  have hrdiv : r ∣ 1 + 3 ^ (r/2) := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast at hpow ⊢
    rw [← hpow]
    simp
  have hrseed := hrdiv.trans (one_add_pow_dvd_of_odd_mul (z:=3)
    (by rwa [show 2*(r/2) = r-1 by omega]))
  have periodEq : n.factorization 3 ≡ r / 2 [MOD r - 1] := by
    change _ = (r / 2) % (r - 1)
    rwa [Nat.mod_eq_of_lt (by omega : r / 2 < r - 1)]
  have h8 := periodEq.of_dvd (show 8 ∣ r-1 by omega)
  change n.factorization 3 % 8 = r / 2 % 8 at h8
  have he4 : n.factorization 3 % (2*4) = 4 := by omega
  have h41seed := dvd_trans (by decide : 41 ∣ 1 + 3^4) (one_add_pow_dvd_of_odd_mul he4)
  have h3n := (dvd_pow_self 3 two_ne_zero).trans ((hs 3).mpr rfl).2.2
  have h3 := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 3), h3n, hn.2.ne'⟩
  have hsimple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
    intro p hp hp2 hp3
    have prime := Nat.prime_of_mem_primeFactors hp
    have pos := prime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    by_contra hne
    exact hp3 ((hs p).mp ⟨prime, hp2, (prime.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  obtain ⟨hP, E⟩ := kernel_balance_one hn h3 (by decide) hsimple
  obtain ⟨_, _, unique, _, _, _, ternary, _⟩ :=
    facts hP (prime_dvd_prime_pow (z:=3) (e:=n.factorization 3) (by decide)) E
  have h41P := ternary 41 (by decide) (by decide) (by decide) h41seed
  have hrP := ternary r hr (by omega) (by simp; omega) hrseed
  exact hr41 (unique 7 (by decide) (by decide) (by decide) r hrP 41 h41P (by omega) (by decide))

/-- This family excludes arbitrarily large exponents four modulo eight that
avoid every prime factor of any given odd number. The prime-in-progression
construction follows @AlfredMelson's work on the two-modulo-four layer. -/
theorem fresh_periods (M L : ℕ) (hM : Odd M) :
    ∃ e : ℕ, L < e ∧ e % 8 = 4 ∧ e.Coprime M ∧
      ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
        (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 ≠ e := by
  let R := 42*M^2-1
  have hodd := Nat.odd_iff.mp hM
  have hsq : M^2 % 8 = 1 := by
    rw [Nat.pow_mod]
    have h : M % 8 = 1 ∨ M % 8 = 3 ∨ M % 8 = 5 ∨ M % 8 = 7 := by omega
    rcases h with h | h | h | h <;> rw [h]
  have hR : R % 336 = 41 := by dsimp [R]; omega
  have hRM : M ∣ R+1 := by
    refine ⟨42*M, ?_⟩
    calc R+1 = 42*M^2 := by dsimp [R]; omega
         _ = M*(42*M) := by ring
  have hc336 : R.Coprime 336 := by
    change R.gcd 336 = 1
    rw [Nat.gcd_comm, Nat.gcd_rec 336 R, hR]
    decide
  have hcM : R.Coprime M := by
    by_contra h
    obtain ⟨q,hq,hr,hm⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact hq.not_dvd_one ((Nat.dvd_add_iff_right hr).mpr (hm.trans hRM))
  obtain ⟨r,hrL,hr,hcon⟩ := Nat.forall_exists_prime_gt_and_modEq (2*L+44)
    (q := 336*M) (a := R) (by omega) (Nat.coprime_mul_iff_right.mpr ⟨hc336,hcM⟩)
  have hres := Eq.trans (hcon.of_dvd (dvd_mul_right 336 M) : r % 336 = R % 336) hR
  have h1 : r+1 ≡ R+1 [MOD M] := (hcon.of_dvd (dvd_mul_left M 336)).add_right 1
  have hMr : M ∣ r+1 := Nat.modEq_zero_iff_dvd.mp (h1.trans (Nat.modEq_zero_iff_dvd.mpr hRM))
  refine ⟨r/2, by omega, by omega, ?_, ?_⟩
  · by_contra h
    obtain ⟨q,hq,ha,hm⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hd : q ∣ 2*(r/2) := ha.mul_left _
    have h2 : q ∣ 2 := (Nat.dvd_add_iff_right hd).mpr
      (by rw [show 2*(r/2)+2 = r+1 by omega]; exact hm.trans hMr)
    have heq := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2
    subst q
    omega
  · intro n hn hs he
    exact forbidden_period hn hs hr (by omega) hres (by rw [he, Nat.mod_eq_of_lt (by omega)])

end TernarySevenCollision
