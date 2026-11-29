import PartThirteen015
import PartNineteen029
import SevenDivisors
import SevenLocked
import Abundance
import Trapped

/-! Forced prime divisors, an excluded divisor, and a mixed supplier in the
seven-exponent branch. The finite certificates replay the absences of 13
and 19 separately. -/
namespace SevenMore

set_option maxRecDepth 4096 in
theorem forced {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (he : n.factorization 3=7) (ha : 262 ≤ padicValNat 2 n)
    (h16 : padicValNat 2 n % 16=8) :
    5∣n ∧ 7∣n ∧ 13∣n ∧ 19∣n ∧ 31∣n ∧ ¬17∣n := by
  obtain ⟨h5,h7,h31⟩ := SevenDivisors.forced hn hu he ha h16
  have h13 : 13∣n := by simpa using DivisorExclusions.some_dvd [13] RequireThirteen.exhaustive hn hu he ha h16
  have h19 : 19∣n := by simpa using DivisorExclusions.some_dvd [19] RequireNineteen.exhaustive hn hu he ha h16
  refine ⟨h5,h7,h13,h19,h31,?_⟩
  intro h17
  have locked := SevenLocked.forced hn hu he ha h16
  apply SevenAbundance.exclude hn hu
  intro p h
  have disj : ∀p∈SevenAbundance.forbidden,p∈SevenLocked.base ∨ p∈({5,7,13,17,19,31} : Finset ℕ) := by decide +kernel
  rcases disj p h with base | extra
  · exact locked base
  · simp only [Finset.mem_insert,Finset.mem_singleton] at extra
    rcases extra with rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact Nat.mem_primeFactors.mpr ⟨by decide,by assumption,hn.2.ne'⟩

theorem supplied {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (he : n.factorization 3=7) (ha : 262 ≤ padicValNat 2 n)
    (h16 : padicValNat 2 n % 16=8) :
    ∃x∈n.primeFactors, SevenTrapped.trapped x ∧ ∃q∈n.primeFactors, ∃p∈n.primeFactors,
      p ≠ x ∧ 2 < p ∧ 2*x*p ∣ q+1 ∧ 6*x ≤ q+1 := by
  have h13 := (forced hn hu he ha h16).2.2.1
  apply SevenTrapped.mixed_factor hn hu he
  · rw [Nat.factorization_def n Nat.prime_two]; omega
  · exact ⟨13,Nat.mem_primeFactors.mpr ⟨by decide,h13,hn.2.ne'⟩,by decide⟩

end SevenMore
#print axioms SevenMore.forced
#print axioms SevenMore.supplied
