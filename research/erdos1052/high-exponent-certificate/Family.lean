import E5Sources
import E5Seeds
import SearchBase
import Remaining

/-! The exponent-five branch cannot have binary exponent divisible by 2^20
once the finite abundance-window certificate is available. -/

namespace E5HighFamily

open OMA.FermatSupport46.Support
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one prime_dvd_prime_pow two_dvd_of_isUnitaryPerfect)

theorem from_frontier
    (exhausted : ∀ {m : ℕ} {P : Finset ℕ}, Ctx P m →
      (∀ p ∈ x0, p ∈ P) → (∀ p ∈ y0, p ∉ P) → False)
    {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (he : n.factorization 3 = 5)
    (hd : 2^20 ∣ padicValNat 2 n) : False := by
  classical
  let m := padicValNat 2 n
  have hmpos : 0 < m :=
    one_le_padicValNat_of_dvd h.2.ne' (two_dvd_of_isUnitaryPerfect h)
  have hm : 47 ≤ m :=
    (by decide : 47 ≤ 2^20).trans (Nat.le_of_dvd hmpos hd)
  have hn0 := h.2.ne'
  have hsimple (r : ℕ) (hr : r ∈ n.primeFactors) (hr2 : r ≠ 2) (hr3 : r ≠ 3) :
      n.factorization r = 1 := by
    have hp := Nat.prime_of_mem_primeFactors hr
    have hpos := hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬2 ≤ n.factorization r :=
      fun e => hr3 ((hiff r).mp ⟨hp,hr2,(hp.pow_dvd_iff_le_factorization hn0).mpr e⟩)
    omega
  have hp3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three,Nat.dvd_of_factorization_pos (by omega),hn0⟩
  obtain ⟨hP,E⟩ := kernel_balance_one h hp3 (by decide) hsimple
  let P := (n.primeFactors.erase 2).filter (fun p => ¬p ∈ ({3}:Finset ℕ))
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hP
  rw [he, Nat.factorization_def n Nat.prime_two] at E
  change (2^m+1)*(1+3^5)*(∏ p ∈ P, (p+1)) = 2^(m+1)*3^5*(∏ p ∈ P, p) at E
  have h3P : 3 ∉ P := by simp [P]
  have put {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) (d : p ∣ n) : p ∈ P := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
      ⟨h2,Nat.mem_primeFactors.mpr ⟨hp,d,hn0⟩⟩,Finset.notMem_singleton.mpr h3⟩
  have h11 : 11 ∈ P := put (by decide) (by decide) (by decide)
    (E5SmallSources.forced_eleven_and_exactly_one h hiff he hd).1
  have h13 : 13 ∈ P := put (by decide) (by decide) (by decide)
    (E5Support.forced_thirteen h hiff he hd)
  have h19 : 19 ∈ P := put (by decide) (by decide) (by decide)
    (E5Support19.forced_nineteen h hiff he hd)
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^5 → c ∈ ({3}:Finset ℕ) :=
    prime_dvd_prime_pow (by decide)
  obtain ⟨step,_,_,_,_,_,core,_⟩ := facts hP hK E
  have h5 := step 5 (by decide) (by decide) (by decide) 19 h19 (by decide)
  have h7 := step 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
  have h61 := core 61 (by decide) (by decide) (by decide) (by decide)
  have h31 := step 31 (by decide) (by decide) (by decide) 61 h61 (by decide)
  obtain ⟨r,hr,h3r,hrseed,hrbig⟩ := large_seed_of_twenty
    F20Range.prime_ge F24Range.fermat_prime_ge hmpos hd hP E
    (fun h33 => HighSeed.exists_large hmpos h33 h13 hP E)
  let Q := P.erase r
  have B := OMA.FermatSupport46.erase_seed hP h3P E hr hrseed h3r hrbig hm
  have C : Ctx Q m := ⟨B.prime,B.upper,B.lower,B.closed,B.unique,B.square,B.no61,B.budget⟩
  apply exhausted C
  · intro p hp
    have choices : p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=19 ∨ p=31 ∨ p=61 := by
      simpa [x0] using hp
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      apply Finset.mem_erase.mpr <;> constructor <;> omega
  · intro p hp
    have e : p=3 := by simpa [y0] using hp
    subst p
    exact fun hp' => h3P (Finset.mem_of_mem_erase hp')

end E5HighFamily
