import Mathlib

/-!
# Incomplete root intervals for Erdős #396

Along a root class of a monomial, the number of second-digit carries on any
finite interval is a difference of two floor sums. The normalization and
reciprocity lemmas evaluate those sums by reducing the modulus. A separate
Fermat-quotient identity computes the digit at a single root. The estimates
needed across different primes for the full problem remain open.
-/

/- First-order expansion along a monomial root in an arbitrary parameter block. -/

namespace BW396

theorem positive_power_expansion (r x d : ℕ) :
    ∃ k : ℕ, (r+x)^(d+1) = r^(d+1) + (d+1)*r^d*x + x^2*k := by
  induction d with
  | zero =>
    exact ⟨0, by simp⟩
  | succ d ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨(d+1)*r^d+k*(r+x), ?_⟩
    rw [pow_succ (r+x) (d+1),hk]
    simp only [pow_succ]
    ring

theorem monomial_root_linearization {p c r D j b : ℕ} (t : ℕ)
    (hroot : c*r^D = j+p*b) :
    ∃ k : ℕ, c*(r+p*t)^D = j+p*(b+(c*D*r^(D-1))*t)+p^2*k := by
  cases D with
  | zero =>
    refine ⟨0, ?_⟩
    simpa using hroot
  | succ d =>
    obtain ⟨k,hk⟩ := positive_power_expansion r (p*t) d
    refine ⟨c*t^2*k, ?_⟩
    rw [hk]
    calc
      _ = c*r^(d+1) + p*((c*(d+1)*r^d)*t) + p^2*(c*t^2*k) := by ring
      _ = _ := by rw [hroot]; simp only [Nat.succ_sub_one]; ring

end BW396

/- Count carries at the second base-p digit on any incomplete interval of lifted roots. -/

namespace BW396

open Finset

theorem second_carry {p i v k : ℕ} (hp : 0 < p) (hi : 2*i < p) :
    (p^2 ≤ 2*((i+p*v+p^2*k) % p^2)) ↔ p ≤ 2*(v % p) := by
  have hr := Nat.mod_lt v hp
  have hdec := Nat.mod_add_div v p
  have hsplit : i+p*v+p^2*k = (i+p*(v%p))+p^2*(v/p+k) := by
    calc
      _ = i+p*(v%p+p*(v/p))+p^2*k := by rw [hdec]
      _ = _ := by ring
  have hlt : i+p*(v%p) < p^2 := by
    calc
      _ < p*((v%p)+1) := by rw [Nat.mul_add_one]; omega
      _ ≤ p*p := Nat.mul_le_mul_left _ hr
      _ = _ := by ring
  rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  constructor
  · intro h
    by_contra! hs
    have hmul := Nat.mul_le_mul_left p (show 2*(v%p)+1 ≤ p by omega)
    nlinarith only [hi, hmul, h]
  · intro h
    have hm := Nat.mul_le_mul_left p h
    nlinarith only [hm, Nat.zero_le i]

def floorSum (H p a b : ℕ) := ∑ t ∈ range H, (a*t+b)/p

theorem floor_shift {p h v : ℕ} (hp : p=2*h+1) :
    (v+h)/p = v/p + (if p ≤ 2*(v%p) then 1 else 0) := by
  have hp0 : 0<p := by omega
  rw [Nat.add_div hp0, Nat.mod_eq_of_lt (show h < p by omega),
    Nat.div_eq_of_lt (show h < p by omega), Nat.add_zero]
  by_cases e : p ≤ 2*(v%p)
  · rw [if_pos e, if_pos (show p ≤ v%p+h by omega)]
  · rw [if_neg e, if_neg (show ¬p ≤ v%p+h by omega)]

theorem count_affine {p h : ℕ} (hp : p=2*h+1) (a b S H : ℕ) :
    ((range H).filter (fun t => p ≤ 2*((b+a*(S+t))%p))).card +
      floorSum H p a (b+a*S) = floorSum H p a (b+a*S+h) := by
  simp only [floorSum, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  have e := floor_shift (v := b+a*(S+t)) hp
  rw [show a*t+(b+a*S+h) = b+a*(S+t)+h by ring,
      show a*t+(b+a*S) = b+a*(S+t) by ring, e, Nat.add_comm]

end BW396

namespace BW396
open Finset

theorem div_as_rows (m w Y : ℕ) (hm : 0 < m) (hY : w/m ≤ Y) :
    w/m = ∑ j ∈ range Y, if m*(j+1) ≤ w then 1 else 0 := by
  have rows : (range Y).filter (fun j => m*(j+1) ≤ w) = range (w/m) := by
    ext j
    simp only [mem_filter, mem_range]
    rw [Nat.mul_comm m, ← Nat.le_div_iff_mul_le hm]
    omega
  rw [← Finset.sum_filter, rows]
  simp

theorem floorSum_normalize {H m a b : ℕ} (hm : 0 < m) :
    floorSum H m a b = floorSum H m (a%m) (b%m) +
      (a/m)*(∑ i ∈ range H, i) + H*(b/m) := by
  have term (i : ℕ) : (a*i+b)/m = ((a%m)*i+b%m)/m + (a/m)*i + b/m := by
    have e : a*i+b = (a%m*i+b%m) + m*((a/m)*i+b/m) := by
      calc _ = (a%m+m*(a/m))*i+(b%m+m*(b/m)) := by rw [Nat.mod_add_div, Nat.mod_add_div]
           _ = _ := by ring
    rw [e, Nat.add_mul_div_left _ _ hm]
    omega
  simp only [floorSum, term, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, Nat.cast_id]

/-- Swapping the two indices in the rectangle gives one Euclidean step for any interval length. -/
theorem floorSum_reciprocity {H m a b : ℕ} (hm : 0 < m) (ha : 0 < a) (hb : b < m) :
    floorSum H m a b = floorSum ((a*H+b)/m) a m ((a*H+b)%m) := by
  let Y := (a*H+b)/m
  let R := (a*H+b)%m
  have hid : R+m*Y = a*H+b := Nat.mod_add_div _ _
  have hrow {i : ℕ} (hi : i < H) : (a*i+b)/m ≤ Y := Nat.div_le_div_right
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi.le) _)
  have hcol {j : ℕ} (hj : j < Y) : (m*j+R)/a ≤ H := by
    have hh := Nat.mul_le_mul_left m (show j+1 ≤ Y by omega)
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul ha).mpr
    nlinarith only [hh,hid,hb,ha]
  have point {i j : ℕ} (hi : i < H) (hj : j < Y) :
      m*(j+1) ≤ a*i+b ↔ a*((H-1-i)+1) ≤ m*(Y-1-j)+R := by
    have ei : (H-1-i)+1+i = H := by omega
    have ej : (Y-1-j)+(j+1) = Y := by omega
    have fi := congrArg (a*·) ei
    have fj := congrArg (m*·) ej
    constructor <;> intro h <;> nlinarith only [fi,fj,hid,h]
  change (∑ i ∈ range H, (a*i+b)/m) = ∑ j ∈ range Y, (m*j+R)/a
  calc
    _ = ∑ i ∈ range H, ∑ j ∈ range Y, if m*(j+1) ≤ a*i+b then 1 else 0 :=
      sum_congr rfl (fun i hi => div_as_rows _ _ _ hm (hrow (mem_range.mp hi)))
    _ = ∑ j ∈ range Y, ∑ i ∈ range H, if a*((H-1-i)+1) ≤ m*(Y-1-j)+R then 1 else 0 := by
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro j hj
      apply sum_congr rfl
      intro i hi
      simp only [point (mem_range.mp hi) (mem_range.mp hj)]
    _ = ∑ j ∈ range Y, (m*(Y-1-j)+R)/a := by
      apply sum_congr rfl
      intro j hj
      change (∑ i ∈ range H, (fun v => if a*(v+1) ≤ m*(Y-1-j)+R then 1 else 0) (H-1-i)) = _
      exact (Finset.sum_range_reflect (fun v => if a*(v+1) ≤ m*(Y-1-j)+R then 1 else 0) H).trans
        (div_as_rows _ _ _ ha (hcol (show Y-1-j < Y by have := mem_range.mp hj; omega))).symm
    _ = _ := Finset.sum_range_reflect (fun j => (m*j+R)/a) Y

end BW396

namespace BW396
open Finset

/-- Count the carries across p² exactly, including an arbitrary partial block at either end. -/
theorem monomial_incomplete {p h c r D i b : ℕ} (hp : p=2*h+1) (hi : 2*i<p)
    (hroot : c*r^D = (i+1)+p*b) (S H : ℕ) :
    ((range H).filter (fun t =>
      p^2 ≤ 2*((c*(r+p*(S+t))^D-1) % p^2))).card +
      floorSum H p (c*D*r^(D-1)) (b+(c*D*r^(D-1))*S) =
      floorSum H p (c*D*r^(D-1)) (b+(c*D*r^(D-1))*S+h) := by
  let a := c*D*r^(D-1)
  have he (t : ℕ) : p^2 ≤ 2*((c*(r+p*(S+t))^D-1) % p^2) ↔ p ≤ 2*((b+a*(S+t))%p) := by
    obtain ⟨k,hk⟩ := monomial_root_linearization (S+t) hroot
    change c*(r+p*(S+t))^D = i+1+p*(b+a*(S+t))+p^2*k at hk
    rw [show c*(r+p*(S+t))^D-1 = i+p*(b+a*(S+t))+p^2*k by omega]
    exact second_carry (by omega) hi
  have hf : (range H).filter (fun t => p^2 ≤ 2*((c*(r+p*(S+t))^D-1)%p^2)) =
      (range H).filter (fun t => p ≤ 2*((b+a*(S+t))%p)) := by
    ext t
    simp only [mem_filter,he]
  rw [hf]
  exact count_affine hp a b S H

/-- Every position counted above contributes a factor p to the central binomial coefficient. -/
theorem prime_dvd_of_second_carry {n p : ℕ} (hp : p.Prime) (hc : p^2 ≤ 2*(n % p^2)) :
    p ∣ n.centralBinom := by
  have hd : 1 ≤ n.centralBinom.factorization p := by
    rw [Nat.centralBinom, two_mul, Nat.factorization_choose' hp (show Nat.log p (n+n) <
      Nat.log p (n+n)+3 by omega)]
    apply Finset.card_pos.mpr
    exact ⟨2, mem_filter.mpr ⟨mem_Ico.mpr ⟨by decide,by omega⟩, by simpa only [two_mul] using hc⟩⟩
  exact Nat.dvd_of_factorization_pos (by omega)

end BW396

/- Fermat quotients recover the second base-p digit at a monomial root. -/

namespace BW396

def fermatQ (p x : ℕ) : ℕ := (x^(p-1)-1)/p

theorem fermatQ_decomp {p x : ℕ} (hp : p.Prime) (hx : ¬p ∣ x) :
    x^(p-1) = 1+p*fermatQ p x := by
  have hcop := (hp.coprime_iff_not_dvd.mpr hx).symm
  have hmod := Nat.ModEq.pow_totient hcop
  rw [Nat.totient_prime hp] at hmod
  have hd := hmod.symm.dvd'
  have hpos : 0 < x := Nat.pos_of_ne_zero (fun h => hx (h ▸ dvd_zero p))
  have hpw : 0 < x^(p-1) := pow_pos hpos _
  unfold fermatQ
  rw [Nat.mul_div_cancel' hd]
  omega

theorem fermatQ_monomial_digit {p c u j D H : ℕ} (hp : p.Prime)
    (hc : ¬p ∣ c) (hu : ¬p ∣ u) (hj : ¬p ∣ j) (hroot : c*u^D = j+p*H) :
    (H : ZMod p) = (j : ZMod p) *
      ((fermatQ p j : ZMod p) - fermatQ p c - (D : ZMod p)*fermatQ p u) := by
  let e := p-1
  let C := fermatQ p c
  let U := fermatQ p u
  let J := fermatQ p j
  have hC : c^e = 1+p*C := fermatQ_decomp hp hc
  have hU : u^e = 1+p*U := fermatQ_decomp hp hu
  have hJ : j^e = 1+p*J := fermatQ_decomp hp hj
  have hexpand (r t d : ℕ) : ∃ k : ℕ,
      (r+p*t)^d = r^d+p*(d*r^(d-1)*t)+p^2*k := by
    obtain ⟨k,hk⟩ := monomial_root_linearization (p := p) (c := 1) (r := r)
      (D := d) (j := r^d) (b := 0) t (by simp)
    exact ⟨k, by simpa using hk⟩
  obtain ⟨k,hk⟩ := hexpand 1 U D
  simp only [one_pow, mul_one] at hk
  obtain ⟨l,hl⟩ := hexpand j H e
  have left : (c*u^D)^e = 1+p*(C+D*U+p*(k+C*(D*U+p*k))) := by
    rw [mul_pow,← pow_mul, Nat.mul_comm D e, pow_mul, hC,hU,hk]
    ring
  have right : (c*u^D)^e = 1+p*(J+e*j^(e-1)*H+p*l) := by
    rw [hroot,hl,hJ]
    ring
  have hcancel := Nat.eq_of_mul_eq_mul_left hp.pos (Nat.add_left_cancel (left.symm.trans right))
  have hz := congrArg (fun z : ℕ => (z : ZMod p)) hcancel
  push_cast at hz
  simp only [ZMod.natCast_self, zero_mul, add_zero] at hz
  have hpow := congrArg (fun z : ℕ => (z : ZMod p)) hJ
  push_cast at hpow
  simp only [ZMod.natCast_self, zero_mul, add_zero] at hpow
  have he : 0 < e := Nat.sub_pos_of_lt hp.one_lt
  have hecast : (e : ZMod p) = -1 := by
    dsimp [e]
    rw [Nat.cast_sub (by have := hp.two_le; omega), ZMod.natCast_self]
    simp
  have hpop : (j : ZMod p)*(j : ZMod p)^(e-1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel he]
    exact hpow
  rw [hecast] at hz
  change (H : ZMod p) = (j : ZMod p) * ((J : ZMod p) - C - (D : ZMod p)*U)
  linear_combination (j : ZMod p)*hz - (H : ZMod p)*hpop

end BW396

namespace BW396

/-- A root in the upper half of the Fermat-quotient digit has exactly one factor p
at the given offset, and the central binomial coefficient supplies it. -/
theorem fermatQ_certificate {p c u i D H : ℕ} (hp : p.Prime) (hi : 2*i < p)
    (hc : ¬p ∣ c) (hu : ¬p ∣ u) (hj : ¬p ∣ i+1) (hroot : c*u^D = (i+1)+p*H)
    (hhalf : p ≤ 2 * (((i+1 : ℕ) : ZMod p) *
      ((fermatQ p (i+1) : ZMod p) - fermatQ p c - (D : ZMod p)*fermatQ p u)).val) :
    p ∣ (c*u^D-1).centralBinom ∧ p ∣ (c*u^D-1-i) ∧ ¬p^2 ∣ (c*u^D-1-i) := by
  have e := fermatQ_monomial_digit hp hc hu hj hroot
  rw [← e, ZMod.val_natCast] at hhalf
  have hn : c*u^D-1 = i+p*H := by omega
  have hdiff : c*u^D-1-i = p*H := by omega
  refine ⟨prime_dvd_of_second_carry hp ?_, hdiff ▸ dvd_mul_right _ _, ?_⟩
  · rw [hn]
    simpa using (second_carry (v := H) (k := 0) hp.pos hi).mpr hhalf
  · rw [hdiff,pow_two]
    intro h
    have he := Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mul_dvd_mul_left hp.pos h)
    rw [he] at hhalf
    have := hp.pos
    omega

end BW396
