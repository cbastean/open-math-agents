import Mathlib

/-! A quadratic dyadic budget for the Mersenne primes in a stripped unitary balance. -/
namespace StrippedMersenneBudget
open Finset
open scoped Classical

theorem square_le_prime_sum (E : Finset ℕ) (hp : ∀ s ∈ E, s.Prime) (hne : E.Nonempty) :
    E.card ^ 2 + 1 ≤ ∑ s ∈ E, s := by
  induction E using Finset.induction_on_max with
  | empty => simp at hne
  | insert b U hlt ih =>
    have hpb := hp b (mem_insert_self ..)
    have hpu (s) (hs : s ∈ U) := hp s (mem_insert_of_mem hs)
    have hb : b ∉ U := fun h => Nat.lt_irrefl _ (hlt b h)
    rw [card_insert_of_notMem hb, sum_insert hb]
    rcases U.eq_empty_or_nonempty with rfl | hU
    · simpa using hpb.two_le
    have hprev := ih hpu hU
    obtain ⟨u,hu⟩ := hU
    have hbu := hlt u hu
    have htwo := (hpu u hu).two_le
    obtain ⟨t,ht⟩ := hpb.odd_of_ne_two (by omega)
    have hc : U.card ≤ t := by
      rw [← card_range t]
      apply Finset.card_le_card_of_injOn (fun s : ℕ => (s-1)/2)
      · intro s hs
        have := hlt s hs
        apply mem_range.mpr
        change (s - 1) / 2 < t
        omega
      · intro i hi j hj hij
        change (i-1)/2 = (j-1)/2 at hij
        have hic := (hpu i hi).eq_two_or_odd
        have hjc := (hpu j hj).eq_two_or_odd
        have hil := (hpu i hi).two_le
        have hjl := (hpu j hj).two_le
        omega
    nlinarith

/-- Every odd prime outside M still consumes at least one power of two. -/
theorem mersenne_budget {a d k : ℕ} {T M : Finset ℕ} (hd : Odd d)
    (hp : ∀ p ∈ T, p.Prime ∧ p ≠ 2) (hMT : M ⊆ T)
    (hM : ∀ p ∈ M, ∃ s : ℕ, p+1 = 2^s) (hne : M.Nonempty)
    (hbal : (2^a+1)*(∏ p ∈ T, (1+p)) = 2^(a+1-k)*d*(∏ p ∈ T, p)) :
    M.card^2 + 1 + (T.card - M.card) ≤ a+1-k := by
  let e (p : ℕ) := Nat.log 2 (p+1)
  have hpow (p) (h : p ∈ M) : 2^(e p) = p+1 := by
    obtain ⟨s,hs⟩ := hM p h
    simp [e, hs, Nat.log_pow (by decide : 1 < 2)]
  have hinj : Set.InjOn e (M : Set ℕ) := by
    intro i hi j hj hij
    have hh := congrArg (fun v : ℕ => 2^v) hij
    simpa [hpow i hi, hpow j hj] using hh
  have hprime (s) (hs : s ∈ M.image e) : s.Prime := by
    obtain ⟨p,hpM,rfl⟩ := mem_image.mp hs
    apply Nat.Prime.of_mersenne
    simpa [mersenne, hpow p hpM] using (hp p (hMT hpM)).1
  have hsum := square_le_prime_sum (M.image e) hprime (hne.image e)
  rw [card_image_of_injOn hinj, sum_image hinj] at hsum
  let N := (∑ p ∈ M, e p) + (T \ M).card
  have hdiv : 2^N ∣ ∏ p ∈ T, (1+p) := by
    have hsplit : (∏ p ∈ M, (1+p)) * (∏ p ∈ T \ M, (1+p)) = ∏ p ∈ T, (1+p) :=
      (mul_comm _ _).trans (Finset.prod_sdiff hMT)
    rw [show N = _ + _ from rfl, pow_add, ← Finset.prod_pow_eq_pow_sum M e 2,
      ← hsplit]
    apply Nat.mul_dvd_mul
    · apply Finset.prod_dvd_prod_of_dvd
      intro p h
      rw [hpow p h, Nat.add_comm]
    · rw [← Finset.prod_const]
      apply Finset.prod_dvd_prod_of_dvd
      intro p h
      obtain ⟨v,hv⟩ := (hp p (Finset.mem_sdiff.mp h).1).1.odd_of_ne_two (hp p (Finset.mem_sdiff.mp h).1).2
      exact ⟨v+1, by omega⟩
  have hcop : Nat.Coprime 2 (d*(∏ p ∈ T, p)) := hd.coprime_two_left.mul_right <|
    Nat.coprime_prod_right_iff.mpr (fun p h => ((hp p h).1.odd_of_ne_two (hp p h).2).coprime_two_left)
  have hfull := dvd_mul_of_dvd_right hdiv (2^a+1)
  rw [hbal, Nat.mul_assoc] at hfull
  have hn := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (2:ℕ))).mp <|
    (hcop.pow_left N).dvd_of_dvd_mul_right hfull
  change (∑ p ∈ M, e p) + (T \ M).card ≤ a+1-k at hn
  rw [card_sdiff_of_subset hMT] at hn
  omega

end StrippedMersenneBudget
