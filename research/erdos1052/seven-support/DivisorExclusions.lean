import E7Restricted

/-! Small necessary divisors in the exponent-seven unitary-perfect case. -/

namespace DivisorExclusions

open FrontierChecker

def keep (L : List ℕ) (p : ℕ) : Bool := PrimeFilter.passes p && !L.contains p

theorem some_dvd (L : List ℕ) {fuel n : ℕ}
    (checked : valid (keep L) fuel root = true)
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (he : n.factorization 3=7) (ha : 262 ≤ padicValNat 2 n)
    (h16 : padicValNat 2 n % 16=8) : ∃p∈L,p∣n := by
  by_contra none
  apply E7Restricted.impossible_of_checked_for checked hn hu he ha h16
  intro p hd hp gt hl
  have a : PrimeFilter.passes p = true := PrimeFilter.passes_of_prime hp gt (by simpa [locked] using hl)
  have b : p ∉ L := fun h => none ⟨p,h,hd⟩
  simp [keep,a,b]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem without_five : valid (keep [5]) 10 root = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem without_seven : valid (keep [7]) 10 root = true := by decide +kernel

theorem five_seven {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (he : n.factorization 3=7) (ha : 262 ≤ padicValNat 2 n)
    (h16 : padicValNat 2 n % 16=8) : 5∣n ∧ 7∣n := by
  exact ⟨by simpa using some_dvd [5] without_five hn hu he ha h16,
    by simpa using some_dvd [7] without_seven hn hu he ha h16⟩

end DivisorExclusions

#print axioms DivisorExclusions.five_seven
