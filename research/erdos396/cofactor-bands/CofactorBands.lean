import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The large-base digit condition in Erdős 396, step R2.H2.R1.H2.R2.H3.
The shift to the cofactor is due to @weed1231 (PRs #51311, #52224). The
square-root obstruction and cubic Kummer test were given by @ChristFollower873461
(notes #223874 and #218203). @Hennyrick gave the denominator-aware second-digit
criterion in notes #246642 and #246667. Below the two large factors of one
shifted value impose simultaneous quotient parities and an explicit interval
when the remaining cofactor is one. The bases need not be prime. -/

namespace Erdos396Bands

/-- One digit of `n` reaches half the base. -/
def Hit (p n : ℕ) : Prop := ∃ r : ℕ, p ≤ 2 * ((n / p^r) % p)

theorem hit_le_twice {p n : ℕ} (h : Hit p n) : p ≤ 2*n := by
  obtain ⟨r,hr⟩ := h
  exact hr.trans (Nat.mul_le_mul_left 2 ((Nat.mod_le _ _).trans (Nat.div_le_self _ _)))

/-- Once the units digit is small, strip it off. -/
theorem strip {p i q : ℕ} (hi : 2*i < p) : Hit p (i+p*q) ↔ Hit p q := by
  have hdiv : (i+p*q)/p = q := by
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hmod : (i+p*q)%p = i := by simp [Nat.add_mod, Nat.mod_eq_of_lt (by omega : i < p)]
  constructor
  · rintro ⟨r,hr⟩
    cases r with
    | zero => simp [hmod] at hr; omega
    | succ r => exact ⟨r, by simpa [pow_succ', ← Nat.div_div_eq_div_mul, hdiv] using hr⟩
  · rintro ⟨r,hr⟩
    exact ⟨r+1, by simpa [pow_succ', ← Nat.div_div_eq_div_mul, hdiv] using hr⟩

/-- A shift divisible by `p` can only pass if its cofactor is at least `p/2`. -/
theorem square_cutoff {p n i : ℕ} (hi : 2*i < p) (hin : i ≤ n)
    (hd : p ∣ n-i) (h : Hit p n) : p^2 ≤ 2*(n-i) := by
  obtain ⟨q,hq⟩ := hd
  have he : n=i+p*q := by omega
  rw [he] at h
  have hc := hit_le_twice (strip hi |>.mp h)
  rw [hq, sq]
  simpa [Nat.mul_left_comm] using Nat.mul_le_mul_left p hc

/-- Above the sharp second-position cutoff, only the units digit can pass. -/
theorem units_iff {p q : ℕ} (h : 2*q<p^2) : Hit p q ↔ p≤2*(q%p) := by
  constructor
  · rintro ⟨r,hr⟩
    cases r with
    | zero => simpa using hr
    | succ r =>
      have hr' : p ≤ 2*(q/p) := by
        rw [pow_succ', ← Nat.div_div_eq_div_mul] at hr
        exact hr.trans (Nat.mul_le_mul_left 2 ((Nat.mod_le _ _).trans (Nat.div_le_self _ _)))
      have hmul := Nat.mul_le_mul_right p hr'
      have hdiv := Nat.div_mul_le_self q p
      nlinarith only [hmul, hdiv, h]
  · exact fun hw => ⟨0, by simpa using hw⟩

/-- With `2*q < p²`, the unique possible witness for `i+p*q` is its second digit. -/
theorem second_digit_iff {p i q : ℕ} (hi : 2*i < p) (h : 2*q < p^2) :
    Hit p (i+p*q) ↔ p ≤ 2*(q%p) := (strip hi).trans (units_iff h)

/-- For a product of two distinct primes exceeding the shift threshold, both
prime conditions impose the interval `3p/2 ≤ q < 2p`. The algebraic version
only needs `4 < p < q`. -/
theorem two_factor_iff {p q i : ℕ} (hp : 4 < p) (hpq : p < q) (hi : 2*i < p) :
    (Hit p (i+p*q) ∧ Hit q (i+p*q)) ↔ 3*p ≤ 2*q ∧ q < 2*p := by
  have hq : Hit q (i+p*q) ↔ q≤2*p := by
    rw [Nat.mul_comm p q, second_digit_iff (by omega) (by nlinarith), Nat.mod_eq_of_lt hpq]
  rw [hq, strip hi]
  constructor
  · rintro ⟨h,t⟩
    have h' := (units_iff (by nlinarith : 2*q<p^2)).mp h
    have hlt : q<2*p := by
      by_contra! he
      have eq : q=p*2 := by omega
      simp [eq] at h'
      omega
    rw [Nat.mod_eq_sub_mod hpq.le, Nat.mod_eq_of_lt (by omega)] at h'
    omega
  · rintro ⟨h,t⟩
    refine ⟨⟨0,?_⟩, by omega⟩
    simp only [pow_zero, Nat.div_one]
    rw [Nat.mod_eq_sub_mod hpq.le, Nat.mod_eq_of_lt (by omega)]
    omega

/-- The doubled-residue test can be read without residues modulo the variable prime. -/
theorem half_residue_iff {p x : ℕ} (hp : 0<p) : p≤2*(x%p) ↔ (2*x/p)%2=1 := by
  have hr := Nat.mod_lt x hp
  have hlt : (2*(x%p))/p < 2 := (Nat.div_lt_iff_lt_mul hp).2 (by omega)
  have hhalf : 1 ≤ (2*(x%p))/p ↔ p ≤ 2*(x%p) := by
    rw [Nat.le_div_iff_mul_le hp, Nat.one_mul]
  have hsplit : 2*x = (2*(x%p))+p*(2*(x/p)) := by
    nlinarith only [Nat.mod_add_div x p]
  rw [hsplit, Nat.add_mul_div_left _ _ hp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  omega

/-- For `n-i = a*p*q`, a bounded cofactor turns the simultaneous tests for the two
large factors into opposite quotient parities. -/
theorem two_factor_cofactor_iff {p q a i : ℕ} (ha : 0<a) (hp : 4*a^2<p)
    (hpq : p≤q) (hi : 2*i<p) :
    (Hit p (i+a*p*q) ∧ Hit q (i+a*p*q)) ↔
      (2*(a*q)/p)%2=1 ∧ (2*(a*p)/q)%2=1 := by
  have hqband : 2*(a*p)<q^2 := by
    have hsmall : 2*a<q := by nlinarith only [hp, hpq, ha, Nat.one_le_pow 2 a ha]
    have h1 := Nat.mul_lt_mul_of_pos_right hsmall (by omega : 0<q)
    have h2 := Nat.mul_le_mul_left (2*a) hpq
    nlinarith only [h1,h2]
  have hq : Hit q (i+a*p*q) ↔ (2*(a*p)/q)%2=1 := by
    rw [show a*p*q=q*(a*p) by ring, second_digit_iff (by omega) hqband, half_residue_iff (by omega)]
  rw [hq]
  constructor
  · rintro ⟨phit,qhit⟩
    have hle := hit_le_twice ((strip (p:=q) (i:=i) (q:=a*p) (by omega)).mp
      (by simpa [Nat.mul_comm q] using hq.mpr qhit))
    have h1 := Nat.mul_le_mul_left (2*a) hle
    have h2 := Nat.mul_lt_mul_of_pos_right hp (by omega : 0<p)
    have hband : 2*(a*q)<p^2 := by nlinarith only [h1,h2]
    refine ⟨(half_residue_iff (by omega)).mp ((second_digit_iff hi hband).mp ?_),qhit⟩
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using phit
  · rintro ⟨pp,qp⟩
    refine ⟨?_,qp⟩
    rw [show a*p*q=p*(a*q) by ring, strip hi]
    exact ⟨0, by simpa using (half_residue_iff (by omega)).mpr pp⟩

/-- A nonempty interval of ratios works for every bounded cofactor `a`. The
floors of `2*a*q/p` and `2*a*p/q` throughout this interval are `4*a²-1` and `1`. -/
theorem outer_interval {p q a i : ℕ} (ha : 0<a) (hp : 4*a^2<p) (hi : 2*i<p)
    (hlo : 4*a^2*p ≤ 2*a*q+p) (hhi : q<2*a*p) :
    Hit p (i+a*p*q) ∧ Hit q (i+a*p*q) := by
  have hpp : 0<p := by omega
  have hbase : p ≤ a^2*p := Nat.le_mul_of_pos_left p (pow_pos ha 2)
  have hap : a*p<q := by
    by_contra! hc
    have hm := Nat.mul_le_mul_left (2*a) hc
    nlinarith only [hlo, hm, hbase, hpp]
  have hpa : p ≤ a*p := Nat.le_mul_of_pos_left p ha
  apply (two_factor_cofactor_iff ha hp (hpa.trans hap.le) hi).2
  have hpositive : 0<4*a^2 := by positivity
  have hpred : (4*a^2-1)+1=4*a^2 := by omega
  have heq : (2*(a*q))/p=4*a^2-1 := by
    apply Nat.div_eq_of_lt_le
    · nlinarith only [congrArg (· * p) hpred, hlo]
    · have hh := Nat.mul_lt_mul_of_pos_left hhi (by omega : 0<2*a)
      rw [hpred]
      nlinarith only [hh]
  have hf : (2*(a*p))/q=1 := Nat.div_eq_of_lt_le (by nlinarith only [hhi]) (by omega)
  rw [heq,hf]
  omega

end Erdos396Bands
