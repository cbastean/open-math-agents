import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R3

/-! A large seed for all binary levels at least 33 in the exponent-five unitary-perfect problem.

The order and finite arithmetic calculation leave one possible small Fermat divisor. If 13 is in the
prime support, using this exceptional divisor would spend the factor seven twice in the balance
equation. The final lemma therefore yields a seed of size at least `2^47+1` at every such level. -/
namespace HighRange

def residue (q : ℕ) : ℕ → ℕ
  | 0 => 2 % q
  | n+1 => let r := residue q n; (r*r) % q

theorem residue_spec (q n : ℕ) : residue q n = 2^(2^n) % q := by
  induction n with
  | zero => simp [residue]
  | succ n ih =>
    simp only [residue, ih, pow_succ (2 : ℕ) n, pow_mul, pow_two, Nat.mul_mod_mod,
      Nat.mod_mul_mod]

/-- The order argument is the one from @DPS0340's merged reduction, PR #43665. -/
theorem stride {q k : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hdiv : q ∣ 2^(2^k)+1) :
    2^(k+1) ∣ q-1 := by
  let : Fact q.Prime := ⟨hq⟩
  have htwo : (2 : ZMod q) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)
  have hbase : (2 : ZMod q)^(2^k : ℕ) = -1 := by
    have h0 := (ZMod.natCast_eq_zero_iff (2^(2^k)+1) q).mpr hdiv
    push_cast at h0
    linear_combination h0
  have horder : orderOf (2 : ZMod q) ∣ 2^(k+1) := orderOf_dvd_of_pow_eq_one (by
    rw [pow_succ, pow_mul, hbase]
    norm_num)
  obtain ⟨j,hjle,hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp horder
  have hjeq : j = k+1 := by
    by_contra hn
    have hd : orderOf (2 : ZMod q) ∣ 2^k := hj ▸ pow_dvd_pow 2 (by omega)
    have h1 := hbase.symm.trans (orderOf_dvd_iff_pow_eq_one.mp hd)
    apply htwo
    linear_combination -h1
  rw [hjeq] at hj
  exact hj ▸ ZMod.orderOf_dvd_card_sub_one htwo

def exceptional : ℕ := 2748779069441

/-- Test only the congruence class of interest. At level 36 allow the known divisor. -/
def clearIndex (k t : ℕ) : Bool :=
  let q := 2^(k+1)*t+1
  if (q+1)%3 == 0 then (k == 36 && q == exceptional) || (residue q k+1)%q != 0 else true

def window (k t : ℕ) : ℕ → Bool
  | 0 => clearIndex k t
  | d+1 => window k t d && window k (t+2^d) d

theorem index_checked {k t d j : ℕ} (hw : window k t d = true)
    (hlo : t ≤ j) (hhi : j < t+2^d) : clearIndex k j = true := by
  induction d generalizing t with
  | zero =>
    have ht : j = t := by simpa using (show j=t by simp only [pow_zero] at hhi; omega)
    exact ht ▸ hw
  | succ d ih =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hw
    by_cases hh : j < t+2^d
    · exact ih hl hlo hh
    · apply ih hr (by omega)
      rw [pow_succ] at hhi
      omega

theorem checked {k : ℕ} (lo : 33 ≤ k) (hi : k ≤ 45) : window k 0 (46-k) = true := by
  interval_cases k <;> decide +kernel

theorem exceptional_or_large {k q : ℕ} (hk : 33 ≤ k) (hq : q.Prime) (h3 : 3 ∣ q+1)
    (hd : q ∣ 2^(2^k)+1) : 2^47+1 ≤ q ∨ (k=36 ∧ q=exceptional) := by
  by_cases hbig : 2^47+1 ≤ q
  · exact Or.inl hbig
  right
  have hq2 : q ≠ 2 := by
    rintro rfl
    have hpow : 2 ∣ (2 : ℕ)^(2^k) := dvd_pow_self 2 (by positivity)
    exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_right hpow).mp hd)
  have hs := stride hq hq2 hd
  have hqpos := hq.one_lt
  have hle := Nat.le_of_dvd (by omega : 0 < q-1) hs
  have h45 : k ≤ 45 := by
    by_contra! h
    have hpow : (2:ℕ)^47 ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  obtain ⟨t,ht⟩ := hs
  have hqeq : 2^(k+1)*t+1 = q := by omega
  have hprod : (2:ℕ)^(k+1) * 2^(46-k) = 2^47 := by
    rw [← pow_add, show k+1+(46-k) = 47 by omega]
  have htbound : t < 2^(46-k) := by
    apply (Nat.mul_lt_mul_left (by positivity : 0 < (2:ℕ)^(k+1))).mp
    rw [hprod]
    omega
  have hv := index_checked (checked hk h45) (Nat.zero_le t) (by simpa using htbound)
  have hr : (residue q k+1)%q = 0 := by
    rw [residue_spec, Nat.mod_add_mod]
    exact Nat.mod_eq_zero_of_dvd hd
  simpa only [clearIndex, hqeq, Nat.mod_eq_zero_of_dvd h3, beq_self_eq_true,
    if_true, hr, bne_self_eq_false, Bool.or_false, Bool.and_eq_true, beq_iff_eq] using hv

theorem prime_ge {k q : ℕ} (hk : 33 ≤ k) (hq : q.Prime) (h3 : 3 ∣ q+1)
    (hd : q ∣ 2^(2^k)+1) : 2^47+1 ≤ q ∨ q=2748779069441 :=
  (exceptional_or_large hk hq h3 hd).imp_right And.right

/-- The listed exception really divides the level-36 Fermat number. -/
theorem exceptional_dvd : exceptional ∣ 2^(2^36)+1 := by
  apply Nat.dvd_of_mod_eq_zero
  have heval : (residue exceptional 36 + 1) % exceptional = 0 := by decide +kernel
  rwa [residue_spec, Nat.mod_add_mod] at heval

end HighRange


namespace HighSeed

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R3 (exists_fermat_prime_mod3)

/-- A small exceptional Fermat divisor would supply a second multiple of seven among the successors. -/
theorem large_seed
    (large : ∀ {k q : ℕ}, 33 ≤ k → q.Prime → 3 ∣ q+1 → q ∣ 2^(2^k)+1 →
      2^47+1 ≤ q ∨ q=2748779069441)
    {m : ℕ} {P : Finset ℕ} (hm : 0 < m) (hd : 2^33 ∣ m) (h13 : 13 ∈ P)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*(1+3^5)*(∏ p ∈ P, (p+1)) = 2^(m+1)*3^5*(∏ p ∈ P, p)) :
    ∃ q : ℕ, q.Prime ∧ 3 ∣ q+1 ∧ q ∣ 2^m+1 ∧ 2^47+1 ≤ q := by
  let k := m.factorization 2
  have hk : 33 ≤ k := (Nat.prime_two.pow_dvd_iff_le_factorization hm.ne').mp hd
  have ho : (ordCompl[2] m) % 2 = 1 := by
    have := Nat.not_dvd_ordCompl Nat.prime_two hm.ne'
    omega
  have level : m % 2^(k+1) = 2^k := by
    calc m % 2^(k+1) = (2^k * ordCompl[2] m) % (2^k*2) :=
           congrArg₂ Nat.mod (Nat.ordProj_mul_ordCompl_eq_self m 2).symm (pow_succ _ _)
         _ = 2^k * ((ordCompl[2] m) % 2) := by rw [Nat.mul_mod_mul_left]
         _ = 2^k := by rw [ho, mul_one]
  obtain ⟨q,hprime,hq2,_,h3,hF⟩ := exists_fermat_prime_mod3 (by omega : 1 ≤ k)
  have seed := hF.trans (two_pow_add_one_dvd_of_odd_mul (m := m) (d := 2^k) (by simpa [pow_succ, Nat.mul_comm] using level))
  refine ⟨q,hprime,h3,seed,?_⟩
  rcases large hk hprime h3 hF with hbound | hsmall
  · exact hbound
  · subst q
    obtain ⟨_,source,unique,_,_,_,_,_⟩ := facts (N := {3}) hP (prime_dvd_prime_pow (e := 5) Nat.prime_three) E
    have hqP := source 2748779069441 hprime hq2 (by decide) seed
    have heq := unique 7 (by decide) (by decide) (by decide) 13 h13 2748779069441 hqP
      (by decide) (by decide)
    exact (by decide : (13 : ℕ) ≠ 2748779069441) heq |>.elim

end HighSeed

theorem HighSeed.exists_large {m : ℕ} {P : Finset ℕ} (hm : 0 < m) (hd : 2^33 ∣ m)
    (h13 : 13 ∈ P) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*(1+3^5)*(∏ p ∈ P, (p+1)) = 2^(m+1)*3^5*(∏ p ∈ P, p)) :
    ∃ q : ℕ, q.Prime ∧ 3 ∣ q+1 ∧ q ∣ 2^m+1 ∧ 2^47+1 ≤ q :=
  HighSeed.large_seed HighRange.prime_ge hm hd h13 hP E
