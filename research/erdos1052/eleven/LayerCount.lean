import PairedSeeds
import CyclotomicSeeds

/-!
# Counting large simple prime factors of both exceptional components

The index 2 accounts for 5 in the binary component and 122 in the
11-component. Each remaining cyclotomic factor contributes its least prime
factor. Two such contributions, even in different components, cannot agree:
their square would divide the left side of the unitary-perfect balance.
-/
namespace ElevenLayerCount
open Finset ElevenCyclotomicSeeds OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

private theorem square_of_two_factors {ι : Type*} [DecidableEq ι] {F : Finset ι}
    (v : ι → ℕ) {i j : ι} (hi : i ∈ F) (hj : j ∈ F) (hne : i ≠ j)
    {p : ℕ} (hpi : p ∣ v i) (hpj : p ∣ v j) : p*p ∣ ∏ z ∈ F, v z := by
  rw [← mul_prod_erase F v hi]
  exact Nat.mul_dvd_mul hpi (hpj.trans (dvd_prod_of_mem v (mem_erase.mpr ⟨hne.symm,hj⟩)))

/-- Every layer beyond the two baseline factors has a different large
simple prime. The count includes factors from both exceptional components. -/
theorem large_simple_count {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=11)
    (h6 : 6≤n.factorization 11) (he : n.factorization 11 % 4=2)
    (hm : padicValNat 2 n % 4=2) (h20 : padicValNat 2 n % 20≠10)
    (h28 : padicValNat 2 n % 28≠14) (h7 : 7∣n) (h13 : ¬13∣n)
    (hs : ∀ k ∈ ([3,5,7] : List ℕ), ¬k∣n.factorization 11/2) :
    (padicValNat 2 n / 2).divisors.card + (n.factorization 11 / 2).divisors.card - 2 ≤
      (n.primeFactors.filter (fun p => 43999 ≤ p ∧ n.factorization p=1)).card := by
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
  let A := 2^m+1
  let B := 1+11^e
  change A*B*∏ p ∈ P,(p+1) = 2^(m+1)*11^e*∏ p ∈ P,p at E
  change ∀ p ∈ P, p.Prime ∧ p≠2 at good
  have hm4 : m%4=2 := hm
  have he4 : e%4=2 := he
  have hme : m=2*(m/2) := by omega
  have hee : e=2*(e/2) := by omega
  have pr11 : Nat.Prime 11 := by decide
  have hK := prime_dvd_prime_pow (z:=11) (e:=e) pr11
  have no11 : ¬11 ∣ A*B := by
    intro hd
    rcases pr11.dvd_mul.mp hd with ha|hb
    · change 11 ∣ 2^m+1 at ha
      rw [hme, Nat.mul_comm 2 (m/2), pow_mul] at ha
      have no : ∀ j : Fin 11, (j.val^2+1)%11 ≠ 0 := by decide
      exact no ⟨2^(m/2)%11, Nat.mod_lt _ (by decide)⟩
        ((((Nat.mod_modEq (2^(m/2)) 11).pow 2).add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr ha))
    · change 11 ∣ 1+11^e at hb
      have hd := dvd_pow_self 11 (show e≠0 by omega)
      omega
  have noSquare {p : ℕ} (hp : p.Prime) (h11 : p≠11) : ¬p*p ∣ A*B := by
    by_cases h2 : p=2
    · subst p
      have h4 : 4∣2^m := (Nat.pow_dvd_pow 2 (show 2 ≤ m by omega) : 2^2∣2^m)
      have ha : A%4=1 := by dsimp [A]; omega
      have hb : B%4=2 := by
        have hz := ((show 11^2 ≡ 1 [MOD 4] by decide).pow (e/2)).add_left 1
        dsimp [B]
        rw [hee,pow_mul]
        calc (1+(11^2)^(e/2))%4 = (1+(1:ℕ)^(e/2))%4 := hz
             _ = 2 := by rw [one_pow]; decide
      change ¬4 ∣ A*B
      rw [Nat.dvd_iff_mod_eq_zero,Nat.mul_mod,ha,hb]
      decide
    · exact fun hd => S_sq good hK E hp h2 (fun h => h11 (mem_singleton.mp h)) (hd.mul_right _)
  let F := (indices (m/2)).disjSum (indices (e/2))
  let R := ((indices (m/2)).erase 2).disjSum ((indices (e/2)).erase 2)
  let v : ℕ ⊕ ℕ → ℕ := Sum.elim (value 4) (value 121)
  obtain ⟨ca,ia,va,pa,prodA⟩ := factorization (b:=4) (s:=m/2) (by decide) ⟨m/4,by omega⟩
  obtain ⟨cb,ib,vb,pb,prodB⟩ := factorization (b:=121) (s:=e/2) (by decide) ⟨e/4,by omega⟩
  have total : (∏ z ∈ F, v z) = A*B := by
    rw [show (∏ z ∈ F, v z) =
      (∏ d ∈ indices (m/2), value 4 d)*(∏ d ∈ indices (e/2), value 121 d) from
        prod_disjSum _ _ _,prodA,prodB]
    dsimp [A,B]
    rw [show (4:ℕ)=2^2 by decide,show (121:ℕ)=11^2 by decide,←pow_mul,←pow_mul,←hme,←hee]
    ac_rfl
  have full {i} (hi : i∈R) : i∈F := by
    cases i with
    | inl d => exact inl_mem_disjSum.mpr (mem_of_mem_erase (inl_mem_disjSum.mp hi))
    | inr d => exact inr_mem_disjSum.mpr (mem_of_mem_erase (inr_mem_disjSum.mp hi))
  let seed (i : ℕ ⊕ ℕ) := (v i).minFac
  have prime {i} (hi : i∈R) : (seed i).Prime := by
    apply Nat.minFac_prime
    cases i with
    | inl d => exact (pa d (inl_mem_disjSum.mp (full hi))).ne'
    | inr d => exact (pb d (inr_mem_disjSum.mp (full hi))).ne'
  have divides (i) : seed i ∣ v i := Nat.minFac_dvd _
  have whole {i} (hi : i∈R) : seed i ∣ A*B := total ▸ (divides i).trans (dvd_prod_of_mem v (full hi))
  have avoid11 {i} (hi : i∈R) : seed i ≠ 11 := fun h => no11 (h ▸ whole hi)
  have collision {i j} (hi : i∈R) (hj : j∈F) (hne : i≠j) : ¬seed i ∣ v j := by
    intro hd
    apply noSquare (prime hi) (avoid11 hi)
    rw [←total]
    exact square_of_two_factors v (full hi) hj hne (divides i) hd
  have skipA {i} (hi : i∈R) : i≠Sum.inl 2 := by
    rintro rfl
    exact notMem_erase 2 _ (inl_mem_disjSum.mp hi)
  have skipB {i} (hi : i∈R) : i≠Sum.inr 2 := by
    rintro rfl
    exact notMem_erase 2 _ (inr_mem_disjSum.mp hi)
  have absentA {i} (hi : i∈R) : ¬seed i ∣ 5 := by
    have hx := collision hi (j:=Sum.inl 2) (inl_mem_disjSum.mpr ia) (skipA hi)
    simpa [v,va] using hx
  have absentB {i} (hi : i∈R) : ¬seed i ∣ 122 := by
    have hx := collision hi (j:=Sum.inr 2) (inr_mem_disjSum.mpr ib) (skipB hi)
    simpa [v,vb] using hx
  have into (i) (hi : i∈R) : seed i ∈ n.primeFactors.filter (fun p => 43999≤p ∧ n.factorization p=1) := by
    have hp := prime hi
    have h2 : seed i≠2 := fun h => absentB hi (h ▸ (by decide : 2 ∣ 122))
    have h11 := avoid11 hi
    have inP := S_mem good hK E hp h2 (fun h => h11 (mem_singleton.mp h)) ((whole hi).mul_right _)
    have hfac := mem_of_mem_erase (mem_filter.mp (show seed i∈P from inP)).1
    refine mem_filter.mpr ⟨hfac,?_,simple _ hfac h2 h11⟩
    by_contra! small
    have test := ElevenSeedGap.small_seeds hn hS h6 he hm h20 h28 h7 h13 hs hp h2 small
    rcases hp.dvd_mul.mp (whole hi) with hA|hB
    · apply absentA hi
      rw [test.1 hA]
    · have eq := test.2 (by simpa [B,e,add_comm] using hB)
      exact absentB hi (eq ▸ (by decide : 61 ∣ 122))
  have inject : Set.InjOn seed R := by
    intro i hi j hj heq
    by_contra hne
    exact collision hi (full hj) hne (heq ▸ divides j)
  have count := card_le_card_of_injOn seed into inject
  have exactCard : R.card = (m/2).divisors.card+(e/2).divisors.card-2 := by
    rw [show R.card = ((indices (m/2)).erase 2).card+((indices (e/2)).erase 2).card from
      card_disjSum ..]
    have ha := card_erase_add_one ia
    have hb := card_erase_add_one ib
    omega
  exact exactCard ▸ count

end ElevenLayerCount

#print axioms ElevenLayerCount.large_simple_count
