import Mathlib

/-! The moment step of Albert (@archodev)'s sampler for Erdős #142, proposed in
https://github.com/lefttosolve2/open-math-agents/pull/51046#issuecomment-7248489475.
The finite averages count all indices, so repeated sampled subsets are allowed. -/

namespace AlbertMoment

open Finset

/-- The cube of the mean of nonnegative sample sizes is bounded by their third moment.
With Lean's division convention the same inequality holds for the empty index set. -/
theorem cubic_mean_le {ι : Type*} (I : Finset ι) (X : ι → ℝ)
    (hX : ∀ i ∈ I, 0 ≤ X i) :
    ((∑ i ∈ I, X i) / I.card)^3 ≤ (∑ i ∈ I, (X i)^3) / I.card := by
  rcases I.eq_empty_or_nonempty with rfl | hI
  · simp
  have hpos : (0 : ℝ) < I.card := by exact_mod_cast card_pos.mpr hI
  have h : (∑ i ∈ I, X i)^3 ≤ (I.card : ℝ)^2 * ∑ i ∈ I, (X i)^3 :=
    pow_sum_le_card_mul_sum_pow hX 2
  rw [div_pow]
  apply (div_le_div_iff₀ (pow_pos hpos 3) hpos).2
  nlinarith only [mul_le_mul_of_nonneg_right h hpos.le]

/-- Sharp inequality from the first and third moments and pointwise minimality. -/
theorem sharp_bound {ι : Type*} (I : Finset ι) (X Y : ι → ℝ) {s t ρ : ℝ}
    (hs : 0 < s) (ht : 0 ≤ t) (hρ : 0 < ρ) (hX : ∀ i ∈ I, 0 ≤ X i)
    (hmin : ∀ i ∈ I, (s+t) * (X i)^3 ≤ s^3 * (X i + Y i))
    (hsize : (∑ i ∈ I, X i) / I.card = ρ*s)
    (hcount : (∑ i ∈ I, Y i) / I.card ≤ ρ^3/2*t) :
    ρ^2 * t ≤ 2 * (1 - ρ^2) * s := by
  have hj := cubic_mean_le I X hX
  rw [hsize] at hj
  have hsum := sum_le_sum hmin
  rw [← mul_sum, ← mul_sum, sum_add_distrib] at hsum
  have havg : (s+t) * ((∑ i ∈ I, (X i)^3) / I.card) ≤
      s^3 * ((∑ i ∈ I, X i) / I.card + (∑ i ∈ I, Y i) / I.card) := by
    calc
      _ = ((s+t) * ∑ i ∈ I, (X i)^3) / I.card := by ring
      _ ≤ (s^3 * ((∑ i ∈ I, X i) + ∑ i ∈ I, Y i)) / I.card :=
        div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)
      _ = _ := by ring
  have hraw : (s+t) * (ρ*s)^3 ≤ s^3 * (ρ*s + ρ^3/2*t) :=
    (mul_le_mul_of_nonneg_left hj (by positivity)).trans
      (havg.trans (mul_le_mul_of_nonneg_left (add_le_add hsize.le hcount) (by positivity)))
  have hcancel : (s+t) * ρ^3 ≤ ρ*s + ρ^3/2*t := by
    apply (mul_le_mul_iff_left₀ (pow_pos hs 3)).mp
    calc
      _ = (s+t) * (ρ*s)^3 := by ring
      _ ≤ _ := hraw
      _ = _ := mul_comm _ _
  apply (mul_le_mul_iff_left₀ hρ).mp
  linarith only [hcancel]

/-- If triples survive with probability at most half the cube of the single-point
survival probability, a minimizing set has at most `2 / ρ²` triples per point. -/
theorem triple_bound {ι : Type*} (I : Finset ι) (X Y : ι → ℝ) {s t ρ : ℝ}
    (hs : 0 < s) (ht : 0 ≤ t) (hρ : 0 < ρ) (hX : ∀ i ∈ I, 0 ≤ X i)
    (hmin : ∀ i ∈ I, (s+t) * (X i)^3 ≤ s^3 * (X i + Y i))
    (hsize : (∑ i ∈ I, X i) / I.card = ρ*s)
    (hcount : (∑ i ∈ I, Y i) / I.card ≤ ρ^3/2*t) : t ≤ 2 / ρ^2 * s := by
  have hsharp := sharp_bound I X Y hs ht hρ hX hmin hsize hcount
  calc
    t ≤ (2*s) / ρ^2 := by
      apply (le_div_iff₀ (pow_pos hρ 2)).2
      linarith only [hsharp, mul_nonneg (sq_nonneg ρ) hs.le]
    _ = _ := by ring

end AlbertMoment
