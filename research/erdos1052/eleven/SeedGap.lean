import SeedOrder
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3

/-! Small odd seed primes in the branch with unique repeated odd prime 11.
Use @AlfredMelson's 47-candidate list and 7-donor alternative from PR #42452.
The period calculation needs only the exclusions of 3, 5 and 7 on each
half-exponent. These are contained in the original hypotheses or follow from
the exclusion of 13. The extra entry 11 handles the
exceptional repeated prime, which does not belong to the simple-prime set. -/

namespace ElevenSeedGap

set_option maxRecDepth 12000

open ElevenSeedOrder

private def periods : List (ℕ × ℕ) := [
  (3,1),(5,1),(7,1),(11,1),(31,1),(43,1),(61,1),(127,1),(223,37),(241,1),
  (307,17),(601,1),(613,17),(967,23),(1201,1),(1231,41),(1693,47),(1777,37),(1783,11),
  (1933,23),(3121,13),(3373,281),(3583,199),(4297,179),(4903,817),(5323,887),
  (5503,131),(8191,13),(8581,143),(9631,107),(9811,109),(12487,2081),(13537,47),
  (16381,13),(17191,191),(19231,641),(24877,691),(24967,1387),(27061,451),(27073,47),
  (27103,4517),(28447,4741),(28663,4777),(30271,1009),(34327,1907),(34381,191),
  (38431,61),(38461,641)]

private theorem checked_periods : ∀ row ∈ periods,
    let p := row.1
    let v := row.2
    let u := (p-1)/v
    p-1=u*v ∧ u ∣ 210^16 ∧ v%2=1 ∧
      (p ∣ 2^(2*v)+1 → p=5 ∨ p=3373) ∧ (p ∣ 11^(2*v)+1 → p=61 ∨ p=1693) := by decide +kernel

private theorem coprime210 {s : ℕ} (h2 : ¬2∣s) (h3 : ¬3∣s) (h5 : ¬5∣s) (h7 : ¬7∣s) :
    s.Coprime 210 := by
  have part {p : ℕ} (hp : p.Prime) (h : ¬p∣s) := (hp.coprime_iff_not_dvd.mpr h).symm
  exact (((part (by decide) h2).mul_right (part (by decide) h3)).mul_right
    (part (by decide) h5)).mul_right (part (by decide) h7)

private theorem two_tests {p m e : ℕ} (hp : p.Prime) (hp2 : 2<p)
    (member : p ∈ periods.map Prod.fst) (hm : m%4=2) (he : e%4=2)
    (hmr : (m/2).Coprime 210) (her : (e/2).Coprime 210) :
    (p∣2^m+1 → p=5 ∨ p=3373) ∧ (p∣11^e+1 → p=61 ∨ p=1693) := by
  obtain ⟨⟨q,v⟩,hv,rfl⟩ := List.mem_map.mp member
  obtain ⟨prod,div,odd,p2,p11⟩ := checked_periods _ hv
  constructor
  · intro h
    apply p2
    exact short_test hp hp2 (by rwa [show 2*(m/2)=m by omega]) prod
      ((hmr.pow_right 16).coprime_dvd_right div) (Nat.odd_iff.mpr odd)
  · intro h
    apply p11
    exact short_test hp hp2 (by rwa [show 2*(e/2)=e by omega]) prod
      ((her.pow_right 16).coprime_dvd_right div) (Nat.odd_iff.mpr odd)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (kernel_balance_one facts prime_dvd_prime_pow one_add_pow_dvd_of_odd_mul five_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3
  (global_candidates source_rules forced_donor)

/-- Every odd prime below 43999 in the binary seed is 5; every such prime
in the 11-seed is 61. -/
theorem small_seeds {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=11)
    (h6 : 6≤n.factorization 11) (he : n.factorization 11 % 4=2)
    (hm : padicValNat 2 n % 4=2) (h20 : padicValNat 2 n % 20≠10)
    (h28 : padicValNat 2 n % 28≠14) (h7 : 7∣n) (h13 : ¬13∣n)
    (hs : ∀ k ∈ ([3,5,7] : List ℕ), ¬k∣n.factorization 11/2)
    {p : ℕ} (hp : p.Prime) (hp2 : p≠2) (hbound : p<43999) :
    (p ∣ 2^padicValNat 2 n+1 → p=5) ∧ (p ∣ 11^n.factorization 11+1 → p=61) := by
  classical
  let m := padicValNat 2 n
  let e := n.factorization 11
  let P := (n.primeFactors.erase 2).filter (fun q => ¬q∈({11}:Finset ℕ))
  have h11n := (dvd_pow_self 11 two_ne_zero).trans ((hS 11).mpr rfl).2.2
  have h11 : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,h11n,hn.2.ne'⟩
  have simpP : ∀ r ∈ n.primeFactors, r≠2 → r≠11 → n.factorization r=1 := by
    intro r hr hr2 hr11
    have pr := Nat.prime_of_mem_primeFactors hr
    have pos := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra! hne
    exact hr11 ((hS r).mp ⟨pr,hr2,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  obtain ⟨good,E⟩ := kernel_balance_one hn h11 (by decide) simpP
  rw [Nat.factorization_def n Nat.prime_two] at E
  change (2^m+1)*(1+11^e)*∏ q ∈ P,(q+1) = 2^(m+1)*11^e*∏ q ∈ P,q at E
  change ∀ q ∈ P, q.Prime ∧ q≠2 at good
  have prime_mem {q : ℕ} (hq : q∈P) := Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1
  have no11 : 11∉P := fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self _)
  have no13 : 13∉P := fun h => h13 (Nat.dvd_of_mem_primeFactors (prime_mem h))
  obtain ⟨next,seed,uniq,_,_,_,seed11,_⟩ := facts good (prime_dvd_prime_pow (z:=11) (e:=e) (by decide)) E
  have m4 : m%4=2 := hm
  have e4 : e%4=2 := he
  have m20 : m%20≠10 := h20
  have m28 : m%28≠14 := h28
  have no3 : ¬3∣m/2 := by
    intro hd
    have d13 : 13∣2^m+1 := by
      rw [add_comm]
      exact (show 13∣1+2^6 by decide).trans (one_add_pow_dvd_of_odd_mul (by omega))
    exact no13 (seed 13 (by decide) (by decide) (by decide) d13)
  have hmr : (m/2).Coprime 210 := coprime210 (by omega) no3 (by omega) (by omega)
  have her : (e/2).Coprime 210 := coprime210 (by omega) (hs 3 (by simp)) (hs 5 (by simp)) (hs 7 (by simp))
  have h12 : 12 ≤ m := by
    by_contra! small
    have low {v : ℕ} (v4 : v%4=2) (v20 : v%20≠10) (v3 : ¬3∣v/2) (hl : v<12) : v=2 := by
      interval_cases v <;> norm_num at *
    have meq := low m4 m20 no3 small
    have f5 := seed 5 (by decide) (by decide) (by decide) (five_dvd_two_pow_add_one m4)
    have f3 := next 3 (by decide) (by decide) (by decide) 5 f5 (by decide)
    have f61 := seed11 61 (by decide) (by decide) (by decide)
      ((by decide : 61∣1+11^2).trans (one_add_pow_dvd_of_odd_mul e4))
    have cl : ({3,5,7,11,61}:Finset ℕ) ⊆ n.primeFactors := by
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl
      exacts [prime_mem f3,prime_mem f5,Nat.mem_primeFactors.mpr ⟨by decide,h7,hn.2.ne'⟩,h11,prime_mem f61]
    have enough := Finset.card_le_card cl
    have size : ({3,5,7,11,61}:Finset ℕ).card=5 := by decide
    have limit : n.primeFactors.card ≤ m+2 := OMA.R_Erdos1052_erdos_1052_R1.card_primeFactors_le hn
    omega
  have hin {q} (hq : q∈P) (hqbound : q<43999) : q ∈ periods.map Prod.fst := by
    have cl := global_candidates good no11 no13 (source_rules good E hm he) q hq hqbound
    exact (by decide : ∀ t ∈ ([3,5,7,31,43,61,127,223,241,307,601,613,967,1201,1231,1693,1777,
      1783,1933,3121,3373,3583,4297,4903,5323,5503,8191,8581,9631,9811,12487,13537,
      16381,17191,19231,24877,24967,27061,27073,27103,28447,28663,30271,34327,34381,
      38431,38461]:List ℕ), t ∈ periods.map Prod.fst) q cl
  have reserved {q : ℕ} (ne223 : q ≠ 223) (ne307 : q ≠ 307) (div : 7∣q+1) : q∉P := by
    intro hq
    obtain ⟨_,src,_⟩ := forced_donor hn hS h6 he hm h12 h13
    have inP (t : ℕ) (pr : t.Prime) (hd : t∣n) (h2 : t≠2) (h11 : t≠11) : t∈P :=
      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2,Nat.mem_primeFactors.mpr ⟨pr,hd,hn.2.ne'⟩⟩,
        by simpa using h11⟩
    rcases src with d | d
    · exact ne223 (uniq 7 (by decide) (by decide) (by decide) q hq 223
        (inP 223 (by decide) d (by decide) (by decide)) div (by decide))
    · exact ne307 (uniq 7 (by decide) (by decide) (by decide) q hq 307
        (inP 307 (by decide) d (by decide) (by decide)) div (by decide))
  have hgt : 2<p := by have := hp.two_le; omega
  by_cases exc : p=11
  · subst p
    obtain ⟨h2,h11⟩ := two_tests hp hgt (by decide) hm he hmr her
    exact ⟨fun h => by rcases h2 h with h|h <;> omega, fun h => by rcases h11 h with h|h <;> omega⟩
  have nz : p∉({11}:Finset ℕ) := by simpa using exc
  constructor
  · intro h
    have member := seed p hp hp2 nz h
    obtain good | bad := (two_tests hp hgt (hin member hbound) hm he hmr her).1 h
    · exact good
    · exact (reserved (q:=3373) (by decide) (by decide) (by decide) (bad ▸ member)).elim
  · intro h
    have member := seed11 p hp hp2 nz (by simpa [add_comm] using h)
    obtain good | bad := (two_tests hp hgt (hin member hbound) hm he hmr her).2 h
    · exact good
    · exact (reserved (q:=1693) (by decide) (by decide) (by decide) (bad ▸ member)).elim

end ElevenSeedGap
