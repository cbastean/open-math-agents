import Mathlib

namespace Erdos396Window

open Finset Nat

theorem valuation_at_residue {n L p : ℕ} (hn : L ≤ n) (hL : L ≤ p) :
    (n.descFactorial L).factorization p =
      if n % p < L then (n - n % p).factorization p else 0 := by
  classical
  have nz (i) (hi : i ∈ range L) : n - i ≠ 0 := by
    have := mem_range.mp hi
    omega
  have off (i) (hi : i ∈ range L) (hne : i ≠ n % p) : (n-i).factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have hil := mem_range.mp hi
    have heq : i ≡ n [MOD p] := (Nat.modEq_iff_dvd' (by omega)).mpr hd
    exact hne ((Nat.mod_eq_of_lt (by omega : i < p)).symm.trans heq)
  rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod nz, Finset.sum_apply']
  split_ifs with h
  · exact sum_eq_single_of_mem (n % p) (mem_range.mpr h) off
  · exact sum_eq_zero fun i hi => off i hi (by have := mem_range.mp hi; omega)

theorem prime_power_localizes {n L p e : ℕ} (hn : L ≤ n) (hL : L ≤ p)
    (hp : p.Prime) (he : 0 < e) :
    p ^ e ∣ n.descFactorial L ↔ n % p < L ∧ p ^ e ∣ n - n % p := by
  rw [hp.pow_dvd_iff_le_factorization (Nat.descFactorial_pos.mpr hn).ne', valuation_at_residue hn hL]
  by_cases hr : n % p < L
  · simp [hr, hp.pow_dvd_iff_le_factorization (by omega : n - n % p ≠ 0)]
  · simp [hr, Nat.ne_of_gt he]

theorem window_mod {q n : ℕ} (hq : q ∣ n + 1) {L : ℕ} (hn : L ≤ n) :
    (n.descFactorial L : ZMod q) = (-1 : ZMod q)^L * (L.factorial : ZMod q) := by
  have hz := (ZMod.natCast_eq_zero_iff (n+1) q).mpr hq
  rw [Nat.cast_add_one] at hz
  have hneg : (n : ZMod q) = -1 := eq_neg_of_add_eq_zero_left hz
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega : L ≤ n),
      ih (by omega), hneg, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    ring

theorem small_valuation {n L p : ℕ} (hn : L ≤ n) (hp : p.Prime)
    (hfix : p ^ (L.factorial.factorization p + 1) ∣ n + 1) :
    (n.descFactorial L).factorization p = L.factorial.factorization p := by
  have hw := (Nat.descFactorial_pos.mpr hn).ne'
  apply le_antisymm _ ((Nat.factorization_le_iff_dvd L.factorial_ne_zero hw).mpr
    (Nat.factorial_dvd_descFactorial n L) p)
  by_contra! h
  let q := p ^ (L.factorial.factorization p + 1)
  have hdw : q ∣ n.descFactorial L := (hp.pow_dvd_iff_le_factorization hw).mpr h
  have hz := (ZMod.natCast_eq_zero_iff _ q).mpr hdw
  rw [window_mod hfix hn] at hz
  have hu : IsUnit ((-1 : ZMod q)^L) := isUnit_one.neg.pow L
  have hdf : q ∣ L.factorial := (ZMod.natCast_eq_zero_iff _ q).mp (hu.mul_right_eq_zero.mp hz)
  have := (hp.pow_dvd_iff_le_factorization L.factorial_ne_zero).mp hdf
  omega

theorem window_smooth {n L K B : ℕ} (hn : L ≤ n) (hsize : L.factorial ^ K ≤ B)
    (hfix : L.factorial ^ 2 ∣ n + 1)
    (hterm : ∀ i < L, ∀ p e : ℕ, p.Prime → L ≤ p → 0 < e → p ^ e ∣ n-i → (p ^ e)^K ≤ B)
    {p e : ℕ} (hp : p.Prime) (he : 0 < e) (hd : p ^ e ∣ n.descFactorial L) :
    (p ^ e)^K ≤ B := by
  by_cases hL : L ≤ p
  · obtain ⟨hi, hpow⟩ := (prime_power_localizes hn hL hp he).mp hd
    exact hterm _ hi p e hp hL he hpow
  · have hpd : p ∣ L.factorial := Nat.dvd_factorial hp.pos (by omega)
    have ha : 1 ≤ L.factorial.factorization p :=
      (hp.pow_dvd_iff_le_factorization L.factorial_ne_zero).mp (by simpa using hpd)
    have halign : p ^ (L.factorial.factorization p + 1) ∣ n+1 := by
      apply dvd_trans _ hfix
      apply (hp.pow_dvd_iff_le_factorization (pow_ne_zero _ L.factorial_ne_zero)).mpr
      simp [Nat.factorization_pow]
      omega
    have hv := (hp.pow_dvd_iff_le_factorization (Nat.descFactorial_pos.mpr hn).ne').mp hd
    rw [small_valuation hn hp halign] at hv
    have hdf := (hp.pow_dvd_iff_le_factorization L.factorial_ne_zero).mpr hv
    exact (Nat.pow_le_pow_left (Nat.le_of_dvd L.factorial_pos hdf) K).trans hsize

end Erdos396Window
