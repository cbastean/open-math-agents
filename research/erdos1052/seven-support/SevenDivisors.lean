import RequireThirtyOne

/-! Three forced divisors for the exponent-seven residue class. -/

namespace SevenDivisors

theorem forced {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (he : n.factorization 3=7) (ha : 262 ≤ padicValNat 2 n)
    (h16 : padicValNat 2 n % 16=8) : 5∣n ∧ 7∣n ∧ 31∣n := by
  obtain ⟨h5,h7⟩ := DivisorExclusions.five_seven hn hu he ha h16
  exact ⟨h5,h7,by simpa using DivisorExclusions.some_dvd [31] RequireThirtyOne.exhaustive hn hu he ha h16⟩

end SevenDivisors

#print axioms SevenDivisors.forced
