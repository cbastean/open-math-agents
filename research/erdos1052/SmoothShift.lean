import Mathlib

/-!
# Odd factors of a binary seed's successor and the smooth order quotient

The half-order argument in the first lemma follows @sobrien032's merged
reduction in Left to Solve PR #41929.
-/

namespace SmoothShift

private theorem half_order_divisors {a q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hseed : q ∣ 2^a+1) :
    let d := orderOf (2 : ZMod q) / 2
    d ∣ a ∧ d ∣ q-1 := by
  let : Fact q.Prime := ⟨hq⟩
  let k := orderOf (2 : ZMod q)
  have htwo : (2 : ZMod q) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)
  have hz : (2 : ZMod q)^a = -1 := by
    have h := (ZMod.natCast_eq_zero_iff (2^a+1) q).mpr hseed
    push_cast at h
    linear_combination h
  have hmul : k ∣ 2*a := orderOf_dvd_of_pow_eq_one (by
    rw [Nat.mul_comm 2 a, pow_mul, hz]
    norm_num)
  have hnd : ¬k ∣ a := by
    intro h
    have h1 := hz.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h)
    apply htwo
    linear_combination -h1
  have heven : Even k := by
    by_contra hn
    have hc := Nat.coprime_two_right.mpr (Nat.not_even_iff_odd.mp hn)
    exact hnd (hc.dvd_of_dvd_mul_left hmul)
  have hsplit : k = 2*(k/2) := by obtain ⟨j,hj⟩ := heven; omega
  have hqord : k ∣ q-1 := ZMod.orderOf_dvd_card_sub_one htwo
  constructor
  · change k/2 ∣ a
    rw [hsplit] at hmul
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) hmul
  · exact (show k/2 ∣ k from ⟨2, by simpa only [Nat.mul_comm (k/2) 2] using hsplit⟩).trans hqord

/-- Removing the seed's half-order from the exponent preserves its gcd with any
odd divisor of the successor, with all prime multiplicities. -/
theorem gcd_shift_quotient {a q g : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hseed : q ∣ 2^a+1) (hg : Odd g) (hshift : g ∣ q+1) :
    g.gcd a = g.gcd (a/(orderOf (2 : ZMod q)/2)) := by
  let d := orderOf (2 : ZMod q) / 2
  obtain ⟨hda,hdq⟩ := half_order_divisors hq hq2 hseed
  change d ∣ a at hda
  change d ∣ q-1 at hdq
  have hc : g.Coprime d := by
    have hG := Nat.gcd_dvd_left g d
    have hD := Nat.gcd_dvd_right g d
    have hh := Nat.dvd_sub (hG.trans hshift) (hD.trans hdq)
    have hq1 := hq.one_lt
    rw [show q+1-(q-1) = 2 by omega] at hh
    apply ((Nat.dvd_prime Nat.prime_two).mp hh).resolve_right
    intro he
    rw [he] at hG
    exact (Nat.prime_two.coprime_iff_not_dvd.mp hg.coprime_two_left) hG
  calc g.gcd a = g.gcd (d*(a/d)) := congrArg (Nat.gcd g) (Nat.mul_div_cancel' hda).symm
       _ = g.gcd (a/d) := hc.symm.gcd_mul_left_cancel_right _

/-- Under the smoothness condition in H2, every odd prime child above M is
coprime to the full exponent a. -/
theorem large_child_coprime {M a q p : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hseed : q ∣ 2^a+1)
    (smooth : ∀ ell : ℕ, ell.Prime → ell ∣ a/(orderOf (2 : ZMod q)/2) → ell ≤ M)
    (hp : p.Prime) (hp2 : p ≠ 2) (hshift : p ∣ q+1) (hlarge : M < p) :
    p.Coprime a := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hpa
  have heq := gcd_shift_quotient hq hq2 hseed (hp.odd_of_ne_two hp2) hshift
  rw [Nat.gcd_eq_left hpa] at heq
  have hpd := Nat.gcd_dvd_right p (a/(orderOf (2 : ZMod q)/2))
  rw [← heq] at hpd
  exact (Nat.not_le_of_lt hlarge) (smooth p hp hpd)

end SmoothShift
