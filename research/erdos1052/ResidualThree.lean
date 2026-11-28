import Mathlib

/-! The remaining 3-adic budget after the Fermat prime, 5, and 11 have been removed. -/

namespace E5Residual
open Finset

/-- The upstream bound outside F is at most four. Both 5+1 and 11+1 have valuation one. -/
theorem budget {P F : Finset ℕ} (h5 : 5 ∈ P \ F) (h11 : 11 ∈ P \ F)
    (hrem : (∑ p ∈ P \ F, padicValNat 3 (p+1)) ≤ 4) :
    (∑ p ∈ (P \ F) \ {5,11}, padicValNat 3 (p+1)) ≤ 2 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have v3 (k : ℕ) (hk : ¬3 ∣ k) : padicValNat 3 (3*k) = 1 := by
    have hk0 : k ≠ 0 := fun h => hk (h ▸ dvd_zero 3)
    rw [padicValNat.mul (by decide) hk0, padicValNat.self (by decide),
      padicValNat.eq_zero_of_not_dvd hk, add_zero]
  have hsub : ({5,11} : Finset ℕ) ⊆ P \ F := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption
  have hc : (∑ p ∈ ({5,11} : Finset ℕ), padicValNat 3 (p+1)) = 2 := by
    rw [sum_pair (by decide : (5:ℕ) ≠ 11)]
    change padicValNat 3 (3*2) + padicValNat 3 (3*4) = 2
    rw [v3 2 (by decide), v3 4 (by decide)]
  have hs := sum_sdiff hsub (f := fun p => padicValNat 3 (p+1))
  omega

/-- With budget two, a valuation-two prime is the unique payer. Otherwise at most
two primes pay, each with valuation exactly one. -/
theorem classification {T : Finset ℕ} (ht : (∑ p ∈ T, padicValNat 3 (p+1)) ≤ 2) :
    (∃ p ∈ T, padicValNat 3 (p+1) = 2 ∧ ∀ q ∈ T, q ≠ p → ¬3 ∣ q+1) ∨
    ((T.filter (fun p => 3 ∣ p+1)).card ≤ 2 ∧
      ∀ p ∈ T, 3 ∣ p+1 → padicValNat 3 (p+1) = 1) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let v := fun p : ℕ => padicValNat 3 (p+1)
  have hv (p : ℕ) (hd : 3 ∣ p+1) : 1 ≤ v p := one_le_padicValNat_of_dvd (by omega) hd
  by_cases hex : ∃ p ∈ T, 2 ≤ v p
  · obtain ⟨p,hp,h2⟩ := hex
    have hsplit := add_sum_erase T v hp
    have ht' : (∑ q ∈ T, v q) ≤ 2 := ht
    have he : v p = 2 := by omega
    have hz : (∑ q ∈ T.erase p, v q) = 0 := by omega
    refine Or.inl ⟨p,hp,he,?_⟩
    intro q hq hne hd
    have hle := single_le_sum (s := T.erase p) (f := v) (fun i _ => Nat.zero_le (v i))
      (mem_erase.mpr ⟨hne,hq⟩)
    have hpos := hv q hd
    omega
  · right
    have hone (p) (hp : p ∈ T) (hd : 3 ∣ p+1) : v p = 1 := by
      have h1 := hv p hd
      have h2 : ¬2 ≤ v p := fun h => hex ⟨p,hp,h⟩
      omega
    refine ⟨?_, hone⟩
    let A := T.filter (fun p => 3 ∣ p+1)
    calc A.card = ∑ p ∈ A, (1:ℕ) := by simp
         _ ≤ ∑ p ∈ A, v p := sum_le_sum (fun p hp => hv p (mem_filter.mp hp).2)
         _ ≤ ∑ p ∈ T, v p := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
         _ ≤ 2 := ht

end E5Residual
