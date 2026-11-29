import Family
import Certificate

/-! The generalized exponent exclusion for unitary perfect numbers. -/

theorem E5HighFamily.no_high_exponent {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (he : n.factorization 3 = 5) :
    ¬2^20 ∣ padicValNat 2 n :=
  E5HighFamily.from_frontier OMA.FermatSupport46.Support.support_impossible h hiff he

#print axioms E5HighFamily.no_high_exponent
