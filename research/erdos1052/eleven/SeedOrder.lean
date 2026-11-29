import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-! A prime in a plus-one seed, other than a divisor of the basic quadratic
seed, has a prime divisor of the half-exponent in its multiplicative order. -/

namespace ElevenSeedOrder

theorem order_factor {p b s : ℕ} (hp : p.Prime) (hp2 : 2<p)
    (h : p ∣ b^(2*s)+1) (hb : ¬p ∣ b^2+1) :
    ∃ r : ℕ, r.Prime ∧ r ∣ s ∧ 4*r ∣ p-1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact (2<p) := ⟨hp2⟩
  let z : ZMod p := b
  have hz : z^(2*s) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa [z] using (ZMod.natCast_eq_zero_iff _ p).mpr h
  have hbasic : z^2 ≠ -1 := by
    intro he
    apply hb
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    push_cast
    change z^2+1=0
    rw [he,neg_add_cancel]
  have hs : 0<s := by
    by_contra! h
    obtain rfl : s=0 := by omega
    exact ZMod.neg_one_ne_one (by simpa using hz.symm)
  have hnz : z≠0 := by intro he; simp [he,hs.ne'] at hz
  have hf := ZMod.pow_card_sub_one_eq_one hnz
  have hs2 : (z^s)^2 = -1 := by simpa [←pow_mul,Nat.mul_comm] using hz
  have ho4 : orderOf (z^s) ∣ 4 := orderOf_dvd_of_pow_eq_one (by
    rw [show 4=2*2 by decide,pow_mul,hs2]; norm_num)
  have ho2 : ¬orderOf (z^s) ∣ 2 := by
    intro htwo
    exact ZMod.neg_one_ne_one (hs2.symm.trans (orderOf_dvd_iff_pow_eq_one.mp htwo))
  have hoeq : orderOf (z^s)=4 := by
    have hle := Nat.le_of_dvd (by decide : 0<4) ho4
    generalize orderOf (z^s) = v at *
    interval_cases v <;> norm_num at *
  have four : 4 ∣ p-1 := hoeq ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (pow_ne_zero s hnz))
  obtain ⟨u,hu⟩ := four
  have ds : orderOf (z^4) ∣ s := by
    apply orderOf_dvd_of_pow_eq_one
    rw [←pow_mul,show 4*s=(2*s)*2 by ring,pow_mul,hz]; norm_num
  have du : orderOf (z^4) ∣ u := orderOf_dvd_of_pow_eq_one (by rwa [←pow_mul,←hu])
  have hone : orderOf (z^4)≠1 := by
    intro hh
    have sq4 := orderOf_eq_one_iff.mp hh
    rw [show 4=2*2 by decide,pow_mul,sq_eq_one_iff] at sq4
    rcases sq4 with plus | neg
    · rw [pow_mul,plus,one_pow] at hz
      exact ZMod.neg_one_ne_one hz.symm
    · exact hbasic neg
  obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd hone
  exact ⟨r,hr,hd.trans ds,hu ▸ Nat.mul_dvd_mul_left 4 (hd.trans du)⟩

/-- Remove factors coprime to the half-exponent from the Fermat period.
An odd remaining exponent `v` detects every prime seed for that base. -/
theorem short_test {p b s u v : ℕ} (hp : p.Prime) (hp2 : 2<p)
    (h : p ∣ b^(2*s)+1) (hperiod : p-1=u*v) (hcop : s.Coprime u) (hv : Odd v) :
    p ∣ b^(2*v)+1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact (2<p) := ⟨hp2⟩
  let z : ZMod p := b
  have hz : z^(2*s) = -1 := eq_neg_of_add_eq_zero_left (by
    simpa [z] using (ZMod.natCast_eq_zero_iff _ p).mpr h)
  have hs : 0<s := by
    by_contra! h
    obtain rfl : s=0 := by omega
    exact ZMod.neg_one_ne_one (by simpa using hz.symm)
  have hnz : z≠0 := by intro he; simp [he,hs.ne'] at hz
  have hf := ZMod.pow_card_sub_one_eq_one hnz
  let y := z^(2*v)
  have hs' : y^s = -1 := by
    calc _ = (z^(2*s))^v := by simp only [y,←pow_mul]; congr 1; ring
         _ = _ := by rw [hz,hv.neg_one_pow]
  have hd1 : orderOf (y^2) ∣ s := orderOf_dvd_of_pow_eq_one (by
    rw [←pow_mul,Nat.mul_comm 2 s,pow_mul,hs']; norm_num)
  have hd2 : orderOf (y^2) ∣ u := orderOf_dvd_of_pow_eq_one (by
    calc _ = (z^(p-1))^4 := by simp only [y,←pow_mul,hperiod]; congr 1; ring
         _ = _ := by rw [hf,one_pow])
  have eq : y^2 = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hd1 hd2))
  have neg : y = -1 := (sq_eq_one_iff.mp eq).resolve_left (by
    intro h1; rw [h1,one_pow] at hs'; exact ZMod.neg_one_ne_one hs'.symm)
  apply (ZMod.natCast_eq_zero_iff _ p).mp
  push_cast
  change y+1=0
  rw [neg,neg_add_cancel]

end ElevenSeedOrder
