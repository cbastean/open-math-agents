import SeedGap
import TwoSeeds

/-! Both exceptional components in the repeated-11 case force a simple
prime at least 43999. A shared prime is impossible by the balance identity. -/

namespace ElevenTwoSeeds
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem large_pair {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=11)
    (h6 : 6≤n.factorization 11) (he : n.factorization 11 % 4=2)
    (hm : padicValNat 2 n % 4=2) (h20 : padicValNat 2 n % 20≠10)
    (h28 : padicValNat 2 n % 28≠14) (h7 : 7∣n) (h13 : ¬13∣n)
    (hs : ∀ k ∈ ([3,5,7] : List ℕ), ¬k∣n.factorization 11/2) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ 43999≤p ∧ 43999≤q ∧
      p∣n ∧ q∣n ∧ n.factorization p=1 ∧ n.factorization q=1 ∧
      p∣(2^padicValNat 2 n+1)/5 ∧ q∣(1+11^n.factorization 11)/122 := by
  classical
  let m := padicValNat 2 n
  let e := n.factorization 11
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r∈({11}:Finset ℕ))
  have d11 := (dvd_pow_self 11 two_ne_zero).trans ((hS 11).mpr rfl).2.2
  have pf11 : 11∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,d11,hn.2.ne'⟩
  have simple : ∀ r ∈ n.primeFactors, r≠2 → r≠11 → n.factorization r=1 := by
    intro r hr h2 h11
    have pr := Nat.prime_of_mem_primeFactors hr
    have pos := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra h
    exact h11 ((hS r).mp ⟨pr,h2,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  obtain ⟨good,E⟩ := kernel_balance_one hn pf11 (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at E
  change (2^m+1)*(1+11^e)*∏ p ∈ P,(p+1) = 2^(m+1)*11^e*∏ p ∈ P,p at E
  change ∀ p ∈ P, p.Prime ∧ p≠2 at good
  have pf {r : ℕ} (h : r∈P) := Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1
  obtain ⟨next,bin,_,_,_,_,oddSeed,_⟩ := facts good
    (prime_dvd_prime_pow (z:=11) (e:=e) (by decide)) E
  have f5 := bin 5 (by decide) (by decide) (by decide) (five_dvd_two_pow_add_one hm)
  have f3 := next 3 (by decide) (by decide) (by decide) 5 f5 (by decide)
  have f61 := oddSeed 61 (by decide) (by decide) (by decide)
    ((by decide : 61 ∣ 1+11^2).trans (one_add_pow_dvd_of_odd_mul he))
  have sub : ({3,5,7,11,61}:Finset ℕ) ⊆ n.primeFactors := by
    intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl
    exacts [pf f3,pf f5,Nat.mem_primeFactors.mpr ⟨by decide,h7,hn.2.ne'⟩,pf11,pf f61]
  have size := Finset.card_le_card sub
  have five : ({3,5,7,11,61}:Finset ℕ).card=5 := by decide
  have limit : n.primeFactors.card ≤ m+2 := OMA.R_Erdos1052_erdos_1052_R1.card_primeFactors_le hn
  have modm : m%4=2 := hm
  obtain ⟨p,hp,q,hq,neq,p5,q61,dp,dq⟩ := witnesses good E (by omega) h6 hm he
  have lp : 43999≤p := by
    by_contra! below
    have sp := ElevenSeedGap.small_seeds hn hS h6 he hm h20 h28 h7 h13 hs (good p hp).1 (good p hp).2 below
    exact p5 (sp.1 (dp.trans (Nat.div_dvd_of_dvd (five_dvd_two_pow_add_one hm))))
  have lq : 43999≤q := by
    by_contra! below
    have d122 : 122 ∣ 1+11^e := (by decide : 122 ∣ 1+11^2).trans (one_add_pow_dvd_of_odd_mul he)
    have sq := ElevenSeedGap.small_seeds hn hS h6 he hm h20 h28 h7 h13 hs (good q hq).1 (good q hq).2 below
    exact q61 (sq.2 (by simpa [e,add_comm] using dq.trans (Nat.div_dvd_of_dvd d122)))
  exact ⟨p,q,(good p hp).1,(good q hq).1,neq,lp,lq,Nat.dvd_of_mem_primeFactors (pf hp),
    Nat.dvd_of_mem_primeFactors (pf hq),simple p (pf hp) (by omega) (by omega),
    simple q (pf hq) (by omega) (by omega),dp,dq⟩

end ElevenTwoSeeds

#print axioms ElevenTwoSeeds.large_pair
