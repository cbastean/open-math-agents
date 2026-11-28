import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1

/-!
# Prime powers in the binary seed of a unitary perfect number

Write `a` for the exponent of 2 in `n` and call `2^a + 1` the binary seed.
Wall's example shows that 5 is the least admissible bound on the five known
unitary perfect numbers for the repeated prime powers shared with the seed.
For `a > 3`, every odd prime power dividing `a` divides `q - 1` for a prime
`q` in the seed. The counting theorem also treats the exceptional exponent 3.

PR #44810 by @loud-whisper relates the uniform bound to a Fermat valuation
and the gcd of `a` with its seed. We prove the exact valuation and a converse
bound on that gcd. PR #47405 by @cbastean treats repeated primes from one or
two unitary divisor sums in a related family. The unitary divisor product
formula and small-exponent classification come from the merged R2 reduction.
-/

namespace WallSeedBound

open OMA.R_Erdos1052_erdos_1052_R2

def simple (n : ℕ) := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
def repeated (n : ℕ) := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
def seed (n : ℕ) := 2 ^ n.factorization 2 + 1
def shared (n p : ℕ) := p ^ min (n.factorization p) ((seed n).factorization p)

/-- The binary seed's entire multiplicity is available in n at every prime. -/
theorem seed_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    2 ^ n.factorization 2 + 1 ∣ n := by
  have h₂ : 2 ∣ n := by
    by_cases h : n.factorization 2 < 5
    · rcases small_two_exponent hn h with rfl | rfl | rfl <;> decide
    · exact Nat.dvd_of_factorization_pos (by omega)
  have hmem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h₂,hn.2.ne'⟩
  have hpow := dvd_pow_self 2 (Nat.prime_two.factorization_pos_of_dvd hn.2.ne' h₂).ne'
  have hodd : Odd (2 ^ n.factorization 2 + 1) := by rw [Nat.odd_iff]; omega
  have hprod := Finset.dvd_prod_of_mem (fun p : ℕ => 1 + p ^ n.factorization p) hmem
  have htotal := (sum_udiv_of_isUnitaryPerfect hn).2
  rw [sum_udiv_eq_prod hn.2.ne'] at htotal
  rw [htotal, add_comm] at hprod
  exact (Nat.coprime_two_right.mpr hodd).dvd_of_dvd_mul_left hprod

theorem seed_min {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (p : ℕ) :
    min (n.factorization p) ((2 ^ n.factorization 2 + 1).factorization p) =
      (2 ^ n.factorization 2 + 1).factorization p :=
  min_eq_right ((Nat.factorization_le_iff_dvd (by positivity) hn.2.ne').mpr (seed_dvd hn) p)

def boundAt (M n : ℕ) : Prop :=
  4 ≤ (simple n).card → ∀ p ∈ repeated n, p ∣ seed n → shared n p ≤ M

def wall : ℕ := 146361946186458562560000

private theorem unitary_of_product {n : ℕ} (hn : n ≠ 0)
    (h : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2*n) :
    Erdos1052.IsUnitaryPerfect n := by
  have h₁ := sum_udiv_eq_sum_proper_add hn
  rw [sum_udiv_eq_prod hn, h] at h₁
  exact ⟨by omega, Nat.pos_of_ne_zero hn⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
theorem wall_unitary : Erdos1052.IsUnitaryPerfect wall :=
  unitary_of_product (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
theorem wall_data :
    simple wall = {3,7,11,13,19,37,79,109,157,313} ∧ repeated wall = {5} ∧
    seed wall = 262145 ∧ wall.factorization 5 = 4 ∧ (seed wall).factorization 5 = 1 := by
  decide +kernel

theorem bound_forces_five {M : ℕ}
    (hM : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → boundAt M n) : 5 ≤ M := by
  obtain ⟨hS,hR,hseed,h5,hs5⟩ := wall_data
  have h := hM wall wall_unitary (by rw [hS]; decide) 5 (by simp [hR]) (by rw [hseed]; decide)
  simpa [shared,h5,hs5] using h

def terms (n : ℕ) : Finset ℕ :=
  if 4 ≤ (simple n).card then ((repeated n).filter (fun p => p ∣ seed n)).image (shared n) else ∅

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
theorem known_example_terms :
    [(6 : ℕ),60,90,87360,wall].map terms = [∅,∅,∅,∅,{5}] ∧
    [(6 : ℕ),60,90,87360,wall].map (fun n => (simple n).card) = [1,2,1,4,10] := by
  decide +kernel

theorem known_examples_iff {M : ℕ} :
    (∀ n ∈ ({6,60,90,87360,wall} : Finset ℕ), boundAt M n) ↔ 5 ≤ M := by
  have good : ∀ n ∈ ({6,60,90,87360,wall} : Finset ℕ), boundAt 5 n := by
    unfold boundAt
    decide +kernel
  constructor
  · intro h
    obtain ⟨hS,hR,hseed,h5,hs5⟩ := wall_data
    have z := h wall (by simp) (by rw [hS]; decide) 5 (by simp [hR]) (by rw [hseed]; decide)
    simpa [shared,h5,hs5] using z
  · intro h n hn hcard p hp hd
    exact (good n hn hcard p hp hd).trans h

end WallSeedBound

namespace SeedTower

private lemma growth {x k : ℕ} (hx : 2 ≤ x) (hk : 3 ≤ k)
    (hbase : 3 ≤ x ∨ 4 ≤ k) : k * (x + 1) < x ^ k + 1 := by
  have step (i : ℕ) (hi : 3 ≤ i) (h : i * (x+1) < x^i+1) :
      (i+1)*(x+1) < x^(i+1)+1 := by
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul (show 1 ≤ i by omega) (show 0 ≤ x+1 by omega),
      Nat.mul_le_mul (show i*(x+1) ≤ x^i by omega) hx]
  rcases hbase with hx3 | hk4
  · induction k, hk using Nat.le_induction with
    | base => nlinarith [show 9 ≤ x*x from Nat.mul_le_mul hx3 hx3,
        show 9*x ≤ (x*x)*x from Nat.mul_le_mul_right x (Nat.mul_le_mul hx3 hx3)]
    | succ i hi ih => exact step i hi ih
  · induction k, hk4 using Nat.le_induction with
    | base => nlinarith [show 8*x ≤ (x*x*x)*x from
        Nat.mul_le_mul_right x (Nat.mul_le_mul (Nat.mul_le_mul hx hx) hx)]
    | succ i hi ih => exact step i (by omega) (ih (by omega))

/-- An odd-prime step above the exceptional base (2,3) contributes a new prime. -/
theorem fresh {x p : ℕ} (hx : 2 ≤ x) (he : Even x) (hp : p.Prime)
    (hodd : Odd p) (hbase : 3 ≤ x ∨ 4 ≤ p) :
    ∃ q : ℕ, q.Prime ∧ q ∣ x^p+1 ∧ ¬ q ∣ x+1 := by
  obtain ⟨Q,hQ⟩ := (show x+1 ∣ x^p+1 by simpa using hodd.nat_add_dvd_pow_add_pow x 1)
  have hQ0 : Q ≠ 0 := by intro h; simp [h] at hQ
  have hp3 : 3 ≤ p := by have := hp.two_le; obtain ⟨k,hk⟩ := hodd; omega
  have hg := growth hx hp3 hbase
  by_contra! hall
  have hdiv : Q ∣ p := by
    apply (Nat.factorization_le_iff_dvd hQ0 hp.ne_zero).mp
    intro q
    by_cases hq : q.Prime <;> try simp [Nat.factorization_eq_zero_of_not_prime _ hq]
    by_cases hqQ : q ∣ Q <;> try simp [Nat.factorization_eq_zero_of_not_dvd hqQ]
    have hqN : q ∣ x^p+1 := hQ ▸ hqQ.mul_left _
    have hqA := hall q hq hqN
    have hqx : ¬ q ∣ x := by
      intro h
      have hdiv : q ∣ 1 := (Nat.dvd_add_iff_right h).mpr hqA
      exact hq.not_dvd_one hdiv
    have : Fact q.Prime := ⟨hq⟩
    have hqOdd := hq.odd_of_ne_two (by rintro rfl; exact hqx he.two_dvd)
    have hv := padicValNat.pow_add_pow hqOdd hqA hqx hodd
    simp only [one_pow] at hv
    rw [← Nat.factorization_def _ hq, ← Nat.factorization_def _ hq,
      ← Nat.factorization_def _ hq, hQ, Nat.factorization_mul (by omega) hQ0,
      Finsupp.add_apply] at hv
    omega
  have := Nat.le_of_dvd hp.pos hdiv
  nlinarith [Nat.mul_le_mul_left (x+1) this]

theorem primitive_layer {b p j : ℕ} (hb : 2 ≤ b) (he : Even b) (hp : p.Prime)
    (hodd : Odd p) (hbase : 3 ≤ b^(p^j) ∨ 4 ≤ p) :
    ∃ q : ℕ, q.Prime ∧ q ∣ b^(p^(j+1))+1 ∧
      orderOf (-(b : ZMod q)) = p^(j+1) ∧ p^(j+1) ∣ q-1 := by
  have hj : p^j ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hx : 2 ≤ b^(p^j) := by
    exact (show 2 ≤ b by omega).trans (Nat.le_self_pow hj b)
  obtain ⟨q,hq,hnew,hold⟩ := fresh hx (he.pow_of_ne_zero hj) hp hodd hbase
  rw [← pow_mul, ← pow_succ] at hnew
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hh {k : ℕ} (hk : Odd k) : q ∣ b^k + 1 ↔ (-(b : ZMod q))^k = 1 := by
    rw [← ZMod.natCast_eq_zero_iff, hk.neg_pow]
    push_cast
    constructor <;> intro h <;> linear_combination -h
  have h1 := (hh hodd.pow).mp hnew
  have h0 := (hh hodd.pow).not.mp hold
  have H := orderOf_eq_prime_pow h0 h1
  have hnz : -(b : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow (pow_ne_zero _ hp.ne_zero)] at h1
    exact zero_ne_one h1
  exact ⟨q,hq,hnew,H,H ▸ ZMod.orderOf_dvd_card_sub_one hnz⟩

/-- Each order layer uses a distinct prime congruent to 1 modulo p. -/
theorem count_congruent {b p t : ℕ} (hb : 2 ≤ b) (he : Even b) (hp : p.Prime)
    (hodd : Odd p) (hbase : 3 ≤ b ∨ 4 ≤ p) :
    t ≤ ((b^(p^t)+1).primeFactors.filter (fun q => p ∣ q-1)).card := by
  classical
  have layer (i : ℕ) : ∃ q : ℕ, q.Prime ∧ q ∣ b^(p^(i+1))+1 ∧
      orderOf (-(b : ZMod q)) = p^(i+1) ∧ p^(i+1) ∣ q-1 := by
    apply primitive_layer hb he hp hodd
    exact hbase.imp (fun h => h.trans (Nat.le_self_pow (pow_ne_zero _ hp.ne_zero) b)) id
  choose f hf hd hord hcong using layer
  conv_lhs => rw [← Finset.card_range t]
  apply Finset.card_le_card_of_injOn f
  · intro i hi
    have hit : i+1 ≤ t := Finset.mem_range.mp hi
    have hpow : b^(p^(i+1))+1 ∣ b^(p^t)+1 := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hit
      rw [hk, pow_add p (i+1) k, pow_mul b (p^(i+1)) (p^k)]
      simpa using (show Odd (p^k) from hodd.pow).nat_add_dvd_pow_add_pow (b^(p^(i+1))) 1
    apply Finset.mem_filter.mpr
    exact ⟨Nat.mem_primeFactors.mpr ⟨hf i, (hd i).trans hpow, by positivity⟩,
      (dvd_pow_self p (by omega : i+1 ≠ 0)).trans (hcong i)⟩
  · intro i _ j _ hij
    have e := hord i
    rw [hij, hord j] at e
    have heq := (pow_right_injective₀ hp.pos hp.ne_one) e
    omega

/-- The only exceptional initial layer is 2^3+1=9. Allowing one unit covers it
    uniformly. The bound is local to the residue class 1 modulo p. -/
theorem exponent_le_congruent_count {a p : ℕ} (ha : a ≠ 0) (hp : p.Prime) (ho : Odd p) :
    a.factorization p ≤ ((2^a+1).primeFactors.filter (fun q => p ∣ q-1)).card + 1 := by
  generalize ht : a.factorization p = t
  have hd := Nat.ordProj_dvd a p
  change p^a.factorization p ∣ a at hd
  rw [ht] at hd
  rcases t with _ | t
  · omega
  rcases hd with ⟨m, hm⟩
  have hm0 : m ≠ 0 := by intro h; simp [h] at hm; contradiction
  let b := 2^(m*p)
  have hb : 3 ≤ b := by
    have hmp : 2 ≤ m*p := (Nat.le_mul_of_pos_left p (by omega : 0 < m)) |>.trans' hp.two_le
    exact (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) hmp)
  have he : Even b := (by decide : Even 2).pow_of_ne_zero (mul_ne_zero hm0 hp.ne_zero)
  have hc := count_congruent (t := t) (by omega : 2 ≤ b) he hp ho (Or.inl hb)
  have hpow : b^(p^t) = 2^a := by
    dsimp [b]
    rw [← pow_mul, hm, pow_succ]
    congr 1
    ac_rfl
  rw [hpow] at hc
  omega

/-- Outside a=3, every odd prime power in a occurs in q-1 for some
    prime q dividing the binary seed. -/
theorem prime_power_witness {a p t : ℕ} (ha : 3 < a) (hp : p.Prime)
    (ho : Odd p) (hd : p^(t+1) ∣ a) :
    ∃ q ∈ (2^a+1).primeFactors, p^(t+1) ∣ q-1 := by
  obtain ⟨m,hm⟩ := hd
  have hm0 : m ≠ 0 := by intro h; simp [h] at hm; omega
  let b := 2^m
  have hb : 2 ≤ b := Nat.le_self_pow hm0 2
  have he : Even b := (by decide : Even 2).pow_of_ne_zero hm0
  have hbase : 3 ≤ b^(p^t) ∨ 4 ≤ p := by
    by_contra! bad
    have hp3 : p = 3 := by have := hp.two_le; obtain ⟨r,hr⟩ := ho; omega
    have em : m*p^t ≤ 1 := by
      by_contra! h
      have hle := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 2 ≤ m*p^t)
      have hsmall := bad.1
      dsimp [b] at hsmall
      rw [← pow_mul] at hsmall
      norm_num at hle
      omega
    have hcalc : a = (m*p^t)*p := by rw [hm, pow_succ]; ac_rfl
    rw [hp3] at hcalc em
    omega
  obtain ⟨q,hq,hqD,_,hqC⟩ := primitive_layer (j := t) hb he hp ho hbase
  have hpow : b^(p^(t+1)) = 2^a := by
    dsimp [b]
    rw [← pow_mul, hm, Nat.mul_comm m]
  rw [hpow] at hqD
  exact ⟨q, Nat.mem_primeFactors.mpr ⟨hq,hqD,by positivity⟩, hqC⟩

end SeedTower

namespace SeedConverse

open OMA.R_Erdos1052_erdos_1052_R2

/-- Removing the p-part of the exponent subtracts exactly its valuation from
the seed valuation. Frobenius shows that divisibility survives the removal. -/
theorem seed_valuation_exact {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hs : p ∣ 2^a+1) :
    p ∣ 2^(ordCompl[p] a)+1 ∧
    (2^a+1).factorization p = (2^(ordCompl[p] a)+1).factorization p + a.factorization p := by
  let : Fact p.Prime := ⟨hp⟩
  let u := 2^(ordCompl[p] a)
  let b := a.factorization p
  have hex : u^(p^b) = 2^a := by
    rw [← pow_mul]
    congr 1
    exact (Nat.mul_comm _ _).trans (Nat.ordProj_mul_ordCompl_eq_self a p)
  have hpu : p ∣ u+1 := by
    have h := (ZMod.natCast_eq_zero_iff _ p).mpr (show p ∣ u^(p^b)+1 by rwa [hex])
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, ZMod.pow_card_pow] using h
  have hnot : ¬ p ∣ u := fun hdiv => hp.not_dvd_one ((Nat.dvd_add_iff_right hdiv).mpr hpu)
  have ho := hp.odd_of_ne_two hp2
  have hlte := padicValNat.pow_add_pow ho hpu hnot (ho.pow (n:=b))
  have val : (u^(p^b)+1).factorization p = (u+1).factorization p + (p^b).factorization p := by
    simpa only [Nat.factorization_def _ hp, one_pow] using hlte
  refine ⟨hpu, ?_⟩
  rwa [hex,Nat.factorization_pow_self hp] at val

theorem full_seed_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    2^n.factorization 2 + 1 ∣ n := WallSeedBound.seed_dvd hn

/-- Every bound for the individual repeated contributions forces the seed gcd
to divide the least common multiple of the positive integers through M/3. -/
theorem gcd_dvd_lcm {M n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hM : ∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      p ∣ 2^n.factorization 2+1 →
      p ^ min (n.factorization p) ((2^n.factorization 2+1).factorization p) ≤ M) :
    Nat.gcd (n.factorization 2) (2^n.factorization 2+1) ∣ (Finset.Icc 1 (M/3)).lcm id := by
  let a := n.factorization 2
  let s := 2^a+1
  let g := Nat.gcd a s
  have hs0 : s ≠ 0 := Nat.succ_ne_zero _
  have hg0 : g ≠ 0 := Nat.gcd_ne_zero_right hs0
  have hsn : s ∣ n := full_seed_dvd hn
  have hL : (Finset.Icc 1 (M/3)).lcm id ≠ 0 := Finset.lcm_ne_zero_iff.mpr (by
    intro x hx
    have := (Finset.mem_Icc.mp hx).1
    exact Nat.ne_of_gt this)
  apply (Nat.factorization_le_iff_dvd hg0 hL).mp
  intro p
  by_cases hg : g.factorization p = 0
  · rw [hg]
    exact Nat.zero_le _
  have hp := Nat.prime_of_mem_primeFactors (show p ∈ g.primeFactors by
    rwa [← Nat.support_factorization, Finsupp.mem_support_iff])
  have hpg := Nat.dvd_of_factorization_pos hg
  have hps : p ∣ s := hpg.trans (Nat.gcd_dvd_right _ _)
  have hpa : p ∣ a := hpg.trans (Nat.gcd_dvd_left _ _)
  have ha0 : a ≠ 0 := by
    intro he
    have he2 : s = 2 := by simp [s,he]
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (he2 ▸ hps)
    subst p
    exact (Nat.prime_two.factorization_pos_of_dvd hn.2.ne' (hps.trans hsn)).ne' he
  have hp2 : p ≠ 2 := by
    rintro rfl
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero ha0
    have hh : 2 ∣ 2^a + 1 := hps
    rw [hk,pow_succ] at hh
    omega
  obtain ⟨hbase,hval⟩ := seed_valuation_exact hp hp2 hps
  have hse : 2 ≤ s.factorization p := by
    have hpos : 0 < (2^(ordCompl[p] a)+1).factorization p := hp.factorization_pos_of_dvd (Nat.succ_ne_zero _) hbase
    have hposA := hp.factorization_pos_of_dvd ha0 hpa
    dsimp only [s]
    omega
  have hle := (Nat.factorization_le_iff_dvd hs0 hn.2.ne').mpr hsn p
  have hpn := Nat.mem_primeFactors.mpr ⟨hp, hps.trans hsn, hn.2.ne'⟩
  have hb := hM p (Finset.mem_filter.mpr ⟨hpn, hp2, by omega⟩) hps
  change p ^ min (n.factorization p) (s.factorization p) ≤ M at hb
  rw [min_eq_right hle] at hb
  have hga := (Nat.factorization_le_iff_dvd hg0 ha0).mpr (Nat.gcd_dvd_left a s) p
  have hbasepos : 0 < (2^(ordCompl[p] a)+1).factorization p := hp.factorization_pos_of_dvd (Nat.succ_ne_zero _) hbase
  have hstep : g.factorization p + 1 ≤ s.factorization p := by
    dsimp only [s]; omega
  have hthree : 3 ≤ p := by have := hp.two_le; omega
  have hsmall : p ^ g.factorization p ≤ M/3 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr
    calc
      _ ≤ p^g.factorization p * p := Nat.mul_le_mul_left _ hthree
      _ = p^(g.factorization p+1) := (pow_succ ..).symm
      _ ≤ _ := (Nat.pow_le_pow_right hp.pos hstep).trans hb
  exact (hp.pow_dvd_iff_le_factorization hL).mp
    (Finset.dvd_lcm (s:=Finset.Icc 1 (M/3)) (f:=id)
      (Finset.mem_Icc.mpr ⟨pow_pos hp.pos _, hsmall⟩))

theorem prime_le_bound {M n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hs : p ∣ 2^n.factorization 2+1)
    (hb : p ^ min (n.factorization p) ((2^n.factorization 2+1).factorization p) ≤ M) :
    p ≤ M := by
  have prime := Nat.prime_of_mem_primeFactors hp
  have v1 := prime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
  have v2 : 0 < (2^n.factorization 2+1).factorization p :=
    prime.factorization_pos_of_dvd (Nat.succ_ne_zero _) hs
  calc
    p = p^1 := (pow_one p).symm
    _ ≤ p^min (n.factorization p) ((2^n.factorization 2+1).factorization p) :=
      Nat.pow_le_pow_right prime.pos (by omega)
    _ ≤ M := hb

end SeedConverse

namespace SeedFermatExact

theorem valuation {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hs : p ∣ 2^a+1) :
    (2^a+1).factorization p = (2^(p-1)-1).factorization p + a.factorization p := by
  let : Fact p.Prime := ⟨hp⟩
  have ha : a ≠ 0 := by
    rintro rfl
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (by simpa using hs))
  have hpodd := hp.odd_of_ne_two hp2
  have hcop := Nat.prime_two.coprime_iff_not_dvd.mpr hpodd.not_two_dvd_nat
  have hflt : p ∣ 2^(p-1)-1 := by
    have h := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hp] at h
    exact h.symm.dvd'
  have hbig : 1 < (2:ℕ)^(p-1) := Nat.one_lt_pow (by have := hp.two_le; omega) (by decide)
  have h1 := padicValNat.pow_sub_pow (x:=2^(p-1)) (y:=1) hpodd hbig hflt
    (hp.coprime_iff_not_dvd.mp (hcop.symm.pow_right _)) ha
  simp only [one_pow] at h1
  let x := 2^a
  have hx : 1 < x := Nat.one_lt_pow ha (by decide)
  obtain ⟨k,hk⟩ := hp.even_sub_one hp2
  have hpk : ¬ p ∣ k := by
    intro hd
    have hkpos : 0 < k := by have := hp.two_le; omega
    have := Nat.le_of_dvd hkpos hd
    omega
  have hdif : x^2-1 = (x+1)*(x-1) := by
    simpa [Nat.mul_comm] using Nat.pow_two_sub_pow_two x 1
  have hpq : p ∣ x^2-1 := by rw [hdif]; exact dvd_mul_of_dvd_left hs _
  have hx2 : 1 < x^2 := one_lt_pow₀ hx (by decide)
  have hpcop : Nat.Coprime p (x^2) := (hcop.symm.pow_right a).pow_right 2
  have h2 := padicValNat.pow_sub_pow (x:=x^2) (y:=1) hpodd hx2 hpq
    (hp.coprime_iff_not_dvd.mp hpcop) (show k ≠ 0 by have := hp.two_le; omega)
  have hshift : ¬ p ∣ x-1 := by
    intro hd
    have hd2 : p ∣ 2 := by
      have heq : (x+1) - (x-1) = 2 := by omega
      rw [←heq]
      exact Nat.dvd_sub hs hd
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd2)
  rw [one_pow,hdif,padicValNat.mul (Nat.succ_ne_zero _) (by omega),
    padicValNat.eq_zero_of_not_dvd hshift,padicValNat.eq_zero_of_not_dvd hpk,add_zero,add_zero] at h2
  have hsame : ((x^2)^k) = (2^(p-1))^a := by
    dsimp [x]
    simp only [←pow_mul,hk]
    congr 1
    ring
  rw [hsame] at h2
  simpa only [Nat.factorization_def _ hp] using h2.symm.trans h1

end SeedFermatExact
