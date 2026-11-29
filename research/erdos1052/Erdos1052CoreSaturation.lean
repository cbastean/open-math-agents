import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1
import Mathlib.NumberTheory.Fermat

/-!
# The 3-adic budget for a fixed odd core

Desk note #230423 by @thematthewdunlop-cpu proposed the saturation
criterion, building on the seed-prime size observation in note #227555
by @ayutaz. Here the exact balance gives the budget for the entire
simple support. A prime from the base Fermat factor then excludes
balanced completions of saturated cores at sufficiently large depth.
-/
namespace CoreSaturation

open OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1 (split_core_sum base_seed_dvd)

def coreSum (c : ℕ) := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)

def Balance (a c : ℕ) (S : Finset ℕ) : Prop :=
  (∏ q ∈ (2^a*c).primeFactors, (1 + q^(2^a*c).factorization q)) *
    (∏ q ∈ S, (1+q)) = (2*(2^a*c)) * ∏ q ∈ S, q

theorem ledger {a c : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hS : ∀ q ∈ S, q.Prime ∧ ¬q ∣ 2^a*c) (bal : Balance a c S) :
    (1+2^a).factorization 3 + (coreSum c).factorization 3 +
      (∑ q ∈ S, (1+q).factorization 3) = c.factorization 3 + (if 3 ∈ S then 1 else 0) := by
  have v := congrArg (fun m : ℕ => m.factorization 3) bal
  rw [split_core_sum ha hc] at v
  have hprod₁ : (∏ q ∈ S, (1+q)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun _ _ => by omega)
  have hprod₂ : (∏ q ∈ S, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (hS q hq).1.ne_zero)
  have hcore : coreSum c ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => by omega)
  change (((1+2^a)*coreSum c)*(∏ q ∈ S,(1+q))).factorization 3 =
    ((2*(2^a*c))*(∏ q ∈ S, q)).factorization 3 at v
  rw [Nat.factorization_mul (mul_ne_zero (by positivity) hcore) hprod₁,
    Nat.factorization_mul (by positivity) hcore,
    Nat.factorization_mul (by have := hc.pos; positivity) hprod₂,
    Nat.factorization_mul (by decide) (mul_ne_zero (by positivity) hc.pos.ne'),
    Nat.factorization_mul (by positivity) hc.pos.ne'] at v
  simp only [Finsupp.add_apply, Nat.factorization_prod_apply (fun q (_ : q ∈ S) =>
    show 1+q ≠ 0 by omega), Nat.factorization_prod_apply (fun q hq => (hS q hq).1.ne_zero)] at v
  have htwo : (2^a).factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h))
  have hsum : (∑ q ∈ S, q.factorization 3) = if 3 ∈ S then 1 else 0 := by
    calc
      _ = S.sum (fun q => if q = 3 then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro q hq
        by_cases h : q = 3
        · subst q; simp [Nat.prime_three.factorization_self]
        · rw [if_neg h]
          exact Nat.factorization_eq_zero_of_not_dvd (fun hd =>
            h ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hS q hq).1).mp hd).symm)
      _ = _ := by simp
  have htwo' : (2:ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  simpa only [htwo, hsum, htwo', zero_add] using v

theorem support_budget {a c : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hS : ∀ q ∈ S, q.Prime ∧ ¬q ∣ 2^a*c) (bal : Balance a c S) :
    (1+2^a).factorization 3 + (coreSum c).factorization 3 +
      (S.filter (fun q => q%3 = 2)).card ≤ max 1 (c.factorization 3) := by
  have hv := ledger ha hc hS bal
  have hcount : (S.filter (fun q => q%3 = 2)).card ≤ ∑ q ∈ S, (1+q).factorization 3 := by
    calc
      _ = ∑ q ∈ S.filter (fun q => q%3 = 2), 1 := by simp
      _ ≤ ∑ q ∈ S.filter (fun q => q%3 = 2), (1+q).factorization 3 := by
        apply Finset.sum_le_sum
        intro q hq
        have := (Finset.mem_filter.mp hq).2
        exact Nat.prime_three.factorization_pos_of_dvd (by omega) (by omega)
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  by_cases hm : 3 ∈ S
  · have hnd : ¬3 ∣ c := fun h => (hS 3 hm).2 (h.mul_left _)
    rw [Nat.factorization_eq_zero_of_not_dvd hnd, if_pos hm] at hv
    omega
  · rw [if_neg hm] at hv
    omega

private theorem two_mod_three_factor {m : ℕ} (h : m%3 = 2) :
    ∃ q, q.Prime ∧ q ∣ m ∧ q%3 = 2 := by
  have list (l : List ℕ) (hl : l.prod % 3 = 2) : ∃ q ∈ l, q%3 = 2 := by
    induction l with
    | nil => simp at hl
    | cons x xs ih =>
      by_cases hx : x%3 = 2
      · exact ⟨x, by simp, hx⟩
      rw [List.prod_cons, Nat.mul_mod] at hl
      have hx' : x%3 = 0 ∨ x%3 = 1 := by omega
      rcases hx' with hh | hh <;> simp [hh] at hl
      obtain ⟨q,hq,hres⟩ := ih hl
      exact ⟨q, List.mem_cons_of_mem _ hq, hres⟩
  have hm : m ≠ 0 := by omega
  obtain ⟨q,hq,hres⟩ := list m.primeFactorsList (by rwa [Nat.prod_primeFactorsList hm])
  exact ⟨q, Nat.prime_of_mem_primeFactorsList hq, Nat.dvd_of_mem_primeFactorsList hq, hres⟩

private theorem even_seed_residue {k : ℕ} (hk : Even k) : (2^k+1)%3 = 2 := by
  obtain ⟨j,hj⟩ := hk
  have he : k = 2*j := by omega
  have hpow := (show 2^2 ≡ 1 [MOD 3] by decide).pow j
  change (2^2)^j % 3 = 1^j % 3 at hpow
  rw [he, pow_mul, Nat.add_mod, hpow, one_pow]
  decide

private theorem seed_prime_mem {a c q : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hS : ∀ q ∈ S, q.Prime ∧ ¬q ∣ 2^a*c)
    (bal : Balance a c S) (hq : q.Prime) (hdseed : q ∣ 2^a+1) (hnc : ¬q ∣ c) :
    q ∈ S := by
  have hq2 : q ≠ 2 := by
    intro he
    subst q
    exact (even_two.pow_of_ne_zero ha.ne').add_one.not_two_dvd_nat hdseed
  have hb := bal
  unfold Balance at hb
  rw [split_core_sum ha hc] at hb
  have hdtotal : q ∣ (2*(2^a*c)) * (∏ p ∈ S, p) := by
    rw [←hb]
    exact ((show q ∣ 1+2^a by simpa [Nat.add_comm] using hdseed).mul_right _).mul_right _
  have hqt : ¬ q ∣ 2 := fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  have hqb : ¬ q ∣ 2*(2^a*c) := by
    intro h
    rcases hq.dvd_mul.mp h with h | h
    · exact hqt h
    · rcases hq.dvd_mul.mp h with h | h
      · exact hqt (hq.dvd_of_dvd_pow h)
      · exact hnc h
  obtain ⟨p,hp,hqp⟩ := (hq.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp
    ((hq.dvd_mul.mp hdtotal).resolve_left hqb)
  exact ((Nat.prime_dvd_prime_iff_eq hq (hS p hp).1).mp hqp).symm ▸ hp

private theorem seed_prime_large {a q : ℕ} (ha : 0 < a) (hq : q.Prime)
    (hd : q ∣ 2^a+1) : 2^(padicValNat 2 a+1) < q := by
  have hq2 : q ≠ 2 := fun he => (even_two.pow_of_ne_zero ha.ne').add_one.not_two_dvd_nat (he ▸ hd)
  have hh : q ∣ (2^(Nat.divMaxPow a 2))^(2^padicValNat 2 a)+1 := by
    rwa [← pow_mul, Nat.mul_comm, Nat.pow_padicValNat_mul_divMaxPow]
  obtain ⟨k,hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hq hq2 hh
  have hk0 : 1 ≤ k := by
    by_contra! hz
    have hkz : k=0 := by omega
    exact hq.ne_one (by simpa [hkz] using hk)
  have hle := Nat.mul_le_mul_right (2^(padicValNat 2 a+1)) hk0
  simp only [one_mul] at hle
  omega

/-- Only core primes in the residue class two modulo three need to be
smaller than the dyadic cutoff. The left side counts distinct prime
divisors of the entire seed, including all of its Fermat factors. -/
theorem seed_budget {a c : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hS : ∀ q ∈ S, q.Prime ∧ ¬q ∣ 2^a*c) (bal : Balance a c S)
    (hsize : ∀ q ∈ c.primeFactors, q%3=2 → q ≤ 2^(padicValNat 2 a+1)) :
    (1+2^a).factorization 3 + (coreSum c).factorization 3 +
      ((2^a+1).primeFactors.filter (fun q => q%3=2)).card ≤ max 1 (c.factorization 3) := by
  have hsub : (2^a+1).primeFactors.filter (fun q => q%3=2) ⊆
      S.filter (fun q => q%3=2) := by
    intro q hq
    obtain ⟨hp,hres⟩ := Finset.mem_filter.mp hq
    obtain ⟨hprime,hd,_⟩ := Nat.mem_primeFactors.mp hp
    apply Finset.mem_filter.mpr
    refine ⟨seed_prime_mem ha hc hS bal hprime hd ?_,hres⟩
    intro hqc
    exact (seed_prime_large ha hprime hd).not_ge
      (hsize q (Nat.mem_primeFactors.mpr ⟨hprime,hqc,hc.pos.ne'⟩) hres)
  exact (Nat.add_le_add_left (Finset.card_le_card hsub) _).trans (support_budget ha hc hS bal)

theorem no_completion_by_core_primes {a c : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hS : ∀ q ∈ S, q.Prime ∧ ¬q ∣ 2^a*c)
    (hsat : max 1 (c.factorization 3) ≤ (coreSum c).factorization 3)
    (hdepth : 0 < padicValNat 2 a)
    (hsize : ∀ q ∈ c.primeFactors, q%3=2 → q ≤ 2^(padicValNat 2 a+1)) :
    ¬ Balance a c S := by
  intro bal
  let t := padicValNat 2 a
  have hexp : Even (2^t) := even_two.pow_of_ne_zero hdepth.ne'
  obtain ⟨q,hq,hqd,hres⟩ := two_mod_three_factor (even_seed_residue hexp)
  have hmem : q ∈ (2^a+1).primeFactors := Nat.mem_primeFactors.mpr
    ⟨hq,hqd.trans (base_seed_dvd ha), by positivity⟩
  have hcard : 0 < ((2^a+1).primeFactors.filter (fun q => q%3=2)).card :=
    Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hmem,hres⟩⟩
  have hbound := seed_budget ha hc hS bal hsize
  omega

theorem no_completion {a c : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hS : ∀ q ∈ S, q.Prime ∧ ¬q ∣ 2^a*c)
    (hsat : max 1 (c.factorization 3) ≤ (coreSum c).factorization 3)
    (hdepth : 0 < padicValNat 2 a) (hsize : c ≤ 2^(padicValNat 2 a+1)) :
    ¬ Balance a c S := by
  apply no_completion_by_core_primes ha hc hS hsat hdepth
  intro q hq _
  exact (Nat.le_of_dvd hc.pos (Nat.dvd_of_mem_primeFactors hq)).trans hsize

/-- In a 3-free odd core, one factor of odd exponent at a prime equal to
two modulo three already uses the full budget. -/
theorem saturated_of_odd_supplier {c z : ℕ} (hz : z ∈ c.primeFactors)
    (h3 : ¬3 ∣ c) (hres : z%3 = 2) (hodd : Odd (c.factorization z)) :
    max 1 (c.factorization 3) ≤ (coreSum c).factorization 3 := by
  have hz3 : 3 ∣ z+1 := by omega
  have h := hodd.nat_add_dvd_pow_add_pow z 1
  rw [one_pow, Nat.add_comm (z^_)] at h
  have hd := (hz3.trans h).trans (Finset.dvd_prod_of_mem (fun q => 1+q^(c.factorization q)) hz)
  have hpos : coreSum c ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => by omega)
  have hv := Nat.prime_three.factorization_pos_of_dvd hpos hd
  rw [Nat.factorization_eq_zero_of_not_dvd h3]
  omega

/-- The dyadic-depth threshold is uniform in all odd exponents of five. -/
theorem five_power_no_completion {a e : ℕ} {S : Finset ℕ} (ha : 0 < a) (he : Odd e)
    (hS : ∀ q ∈ S, q.Prime ∧ ¬q ∣ 2^a*5^e) (hdepth : 1 < padicValNat 2 a) :
    ¬ Balance a (5^e) S := by
  have hp : Nat.Prime 5 := by decide
  have he0 : e ≠ 0 := by obtain ⟨k,hk⟩ := he; omega
  have hf := Nat.primeFactors_prime_pow he0 hp
  have h5 : 5 ∈ (5^e).primeFactors := by simp [hf]
  have hn3 : ¬3 ∣ 5^e := fun h => (by decide : ¬3 ∣ 5) (Nat.prime_three.dvd_of_dvd_pow h)
  have hs := saturated_of_odd_supplier h5 hn3 (by decide)
    (by rwa [Nat.factorization_pow_self hp])
  apply no_completion_by_core_primes ha ((by decide : Odd 5).pow) hS hs (by omega)
  intro q hq _
  have hq5 : q=5 := by simpa [hf] using hq
  have hle := Nat.pow_le_pow_right (n := 2) (by decide) (show 3 ≤ padicValNat 2 a+1 by omega)
  omega

/-- The assigned hypothesis holds for each saturated core, with explicit
constants K=D=0 and T=c. The contradiction is independent of the size of S. -/
theorem saturated_fixed_core (c : ℕ) (hc : Odd c)
    (hsat : max 1 (c.factorization 3) ≤ (coreSum c).factorization 3) :
    ∃ K T D : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      5 ≤ a → 4 ≤ S.card → K < S.card → T < padicValNat 2 a → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      u*(∏ q ∈ S, (1+q)) = (2*b)*(∏ q ∈ S, q) →
      ∀ p ∈ S, ∀ r ∈ S, p ≠ r → p ∣ 2^(2^padicValNat 2 a)+1 →
        r ∣ 2^a+1 → min p r ≤ D := by
  refine ⟨0,c,0,?_⟩
  intro a S _ _ ha _ _ ht _ hS hbal
  have hsize := (padicValNat 2 a + 1).lt_two_pow_self
  exact (no_completion (by omega) hc hS hsat (by omega) (by omega) hbal).elim

end CoreSaturation
