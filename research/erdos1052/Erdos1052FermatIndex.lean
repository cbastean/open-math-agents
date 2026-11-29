import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Fermat

/-!
The repeated-core notation is from @ChristFollower873461's reduction 45238.
The factorization and the small-support classification use the public R2 reduction.
@CodeWhale44's independent PR 50607 proves saturation and the high/fixed split under the
assigned side conditions. The results below remove these conditions and show that the
sibling base-gcd bound already settles the high-level requirement.
-/
namespace FermatIndex

open OMA.R_Erdos1052_erdos_1052_R2

def base (a : ℕ) := 2 ^ (2 ^ a.factorization 2) + 1
def repeated (n : ℕ) := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
def core (n : ℕ) := ∏ p ∈ repeated n, p ^ n.factorization p
def support (a : ℕ) := (ordCompl[2] a).primeFactors.filter (fun p => p ∣ base a)
def part (a : ℕ) := ∏ p ∈ support a, p ^ (ordCompl[2] a).factorization p
def target (n : ℕ) :=
  let a := n.factorization 2
  ∏ p ∈ (core n).primeFactors.filter (fun p => p ∣ base a),
    p ^ min ((core n).factorization p) ((ordCompl[2] a).factorization p)

private theorem seed_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < n.factorization 2) : 2 ^ n.factorization 2 + 1 ∣ n := by
  have hmem := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,Nat.dvd_of_factorization_pos ha.ne',hn.2.ne'⟩
  have hdiv := Finset.dvd_prod_of_mem (fun p : ℕ => 1 + p ^ n.factorization p) hmem
  have htotal := (sum_udiv_of_isUnitaryPerfect hn).2
  rw [sum_udiv_eq_prod hn.2.ne'] at htotal
  rw [htotal, add_comm] at hdiv
  have hv := dvd_pow_self 2 ha.ne'
  have hodd : Odd (2 ^ n.factorization 2 + 1) := by rw [Nat.odd_iff]; omega
  exact (Nat.coprime_two_right.mpr hodd).dvd_of_dvd_mul_left hdiv

theorem seed_valuation {a p : ℕ} (ha : 0 < a) (hp : p.Prime) (hd : p ∣ base a) :
    (2^a+1).factorization p = (base a).factorization p + (ordCompl[2] a).factorization p := by
  let x := 2^(2^a.factorization 2)
  have hx : Even x := even_two.pow_of_ne_zero (pow_ne_zero _ (by decide))
  have hp2 := hx.add_one.ne_two_of_dvd_nat hd
  change p ∣ x+1 at hd
  have hnd : ¬p ∣ x := fun h => hp.not_dvd_one (by simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub hd h)
  let : Fact p.Prime := ⟨hp⟩
  have ho : Odd (ordCompl[2] a) := Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two ha.ne')
  have h := padicValNat.pow_add_pow (x:=x) (y:=1) (hp.odd_of_ne_two hp2) hd hnd ho
  have hpow : x^(ordCompl[2] a) = 2^a := by
    dsimp [x]
    rw [← pow_mul,Nat.ordProj_mul_ordCompl_eq_self]
  rw [one_pow,hpow] at h
  simpa only [Nat.factorization_def _ hp,base,x] using h

theorem support_repeated {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < n.factorization 2) (hm : p ∈ support (n.factorization 2)) :
    p ∈ repeated n ∧ (ordCompl[2] (n.factorization 2)).factorization p < n.factorization p := by
  obtain ⟨hpm,hF⟩ := Finset.mem_filter.mp hm
  have hp := Nat.prime_of_mem_primeFactors hpm
  have hpm' := Nat.dvd_of_mem_primeFactors hpm
  have vm := hp.factorization_pos_of_dvd (Nat.ordCompl_pos 2 ha.ne').ne' hpm'
  have vF := hp.factorization_pos_of_dvd (show base (n.factorization 2) ≠ 0 from Nat.succ_ne_zero _) hF
  have hseed := (Nat.factorization_le_iff_dvd (by positivity) hn.2.ne').mpr (seed_dvd hn ha) p
  rw [seed_valuation ha hp hF] at hseed
  have v : 0 < n.factorization p := by omega
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact Nat.not_dvd_ordCompl Nat.prime_two ha.ne' hpm'
  exact ⟨Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨hp,Nat.dvd_of_factorization_pos v.ne',hn.2.ne'⟩,hp2,by omega⟩,by omega⟩

theorem target_eq_part {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < n.factorization 2) : target n = part (n.factorization 2) := by
  let a := n.factorization 2
  let C := (core n).primeFactors.filter (fun p => p ∣ base a)
  have hR : repeated n ⊆ n.primeFactors := Finset.filter_subset _ _
  have hpr : (core n).primeFactors = repeated n := primeFactors_ppart hR
  have hfac (p : ℕ) (h : p ∈ repeated n) : (core n).factorization p = n.factorization p := by
    change (∏ q ∈ repeated n,q^n.factorization q).factorization p = _
    rw [factorization_ppart hR,if_pos h]
  have sub : support a ⊆ C := by
    intro p hp
    obtain ⟨hrep,-⟩ := support_repeated hn ha hp
    exact Finset.mem_filter.mpr ⟨hpr.symm ▸ hrep,(Finset.mem_filter.mp hp).2⟩
  change (∏ p ∈ C,p^min ((core n).factorization p) ((ordCompl[2] a).factorization p)) = _
  rw [← Finset.prod_subset sub (f := fun p => p ^ min ((core n).factorization p)
    ((ordCompl[2] a).factorization p)) (by
    intro p hp hnot
    have hz : (ordCompl[2] a).factorization p = 0 := by
      by_contra h
      have hmem : p ∈ (ordCompl[2] a).primeFactors := by
        rw [← Nat.support_factorization,Finsupp.mem_support_iff]
        exact h
      exact hnot (Finset.mem_filter.mpr ⟨hmem,(Finset.mem_filter.mp hp).2⟩)
    simp [hz])]
  apply Finset.prod_congr rfl
  intro p hp
  obtain ⟨hm,hlt⟩ := support_repeated hn ha hp
  rw [hfac p hm,min_eq_right hlt.le]

theorem part_dvd_index (a : ℕ) : part a ∣ ordCompl[2] a := by
  by_cases h : ordCompl[2] a = 0
  · simp [h]
  have hs : support a ⊆ (ordCompl[2] a).primeFactors := Finset.filter_subset _ _
  exact (mem_udiv.mp (ppart_mem_udiv h hs)).1

theorem uniform_iff :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1.H1 ↔
    ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → part (n.factorization 2) ≤ B := by
  constructor
  · rintro ⟨B,hB⟩
    refine ⟨max 1 B,fun n hn => ?_⟩
    by_cases ha : n.factorization 2 < 5
    · rcases small_two_exponent hn ha with rfl | rfl | rfl
      all_goals exact (show part _ ≤ 1 by decide +kernel).trans (le_max_left ..)
    have ha' : 0 < n.factorization 2 := by omega
    by_cases hm : 1 < ordCompl[2] (n.factorization 2)
    · rw [← target_eq_part hn ha']
      by_cases hR : (repeated n).Nonempty
      · exact (hB n hn (many_simple_primes hn (by omega)) hR (by omega) hm).trans (le_max_right ..)
      · have he := Finset.not_nonempty_iff_eq_empty.mp hR
        simp [target,core,he]
    · exact ((Nat.le_of_dvd (Nat.ordCompl_pos 2 ha'.ne') (part_dvd_index _)).trans
        (show ordCompl[2] (n.factorization 2) ≤ 1 by omega)).trans (le_max_left ..)
  · rintro ⟨B,hB⟩
    refine ⟨B,?_⟩
    intro n hn
    dsimp only
    intro _ _ ha _
    change target n ≤ B
    rw [target_eq_part hn (by omega)]
    exact hB n hn

private theorem positive_two_exponent {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    0 < n.factorization 2 := by
  by_contra! h
  rcases small_two_exponent hn (by omega) with rfl | rfl | rfl <;> revert h <;> decide +kernel

theorem index_val {a p : ℕ} (h : p ≠ 2) :
    (ordCompl[2] a).factorization p = a.factorization p := by
  rw [Nat.factorization_ordCompl,Finsupp.erase_ne h]

private theorem prime_ne_two {a p : ℕ} (h : p ∣ base a) : p ≠ 2 :=
  (even_two.pow_of_ne_zero (pow_ne_zero _ (by decide))).add_one.ne_two_of_dvd_nat h

theorem support_iff {a p : ℕ} (ha : 0 < a) (hp : p.Prime) (hF : p ∣ base a) :
    p ∈ support a ↔ p ∣ a := by
  constructor
  · intro h
    exact (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h).1).trans (Nat.ordCompl_dvd ..)
  · intro h
    have v := hp.factorization_pos_of_dvd ha.ne' h
    rw [← index_val (prime_ne_two hF)] at v
    exact Finset.mem_filter.mpr ⟨by
      rw [← Nat.support_factorization,Finsupp.mem_support_iff]
      exact v.ne',hF⟩

theorem power_le_part {a p : ℕ} (h : p ∈ support a) :
    p ^ a.factorization p ≤ part a := by
  have hF := (Finset.mem_filter.mp h).2
  rw [← index_val (prime_ne_two hF)]
  exact Nat.le_of_dvd (Finset.prod_pos fun q hq =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos _)
    (Finset.dvd_prod_of_mem (fun q : ℕ => q^(ordCompl[2] a).factorization q) h)

/-- Sufficiently high base Fermat levels never share a prime with an attainable index. -/
def HighLevels : Prop := ∃ T : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  let a := n.factorization 2
  T < a.factorization 2 → (base a).Coprime a

/-- For each fixed prime, one prime power is excluded throughout its Fermat level. -/
def FixedPrime : Prop := ∀ p : ℕ, ∃ k : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  let a := n.factorization 2
  p.Prime → p ∣ base a → ¬ p^(k+1) ∣ a

private theorem level_lt_prime {a p : ℕ} (hp : p.Prime) (hF : p ∣ base a) :
    a.factorization 2 < p := by
  obtain ⟨j,hj⟩ := Nat.pow_pow_add_primeFactors_one_lt hp (prime_ne_two hF) hF
  change p = j * 2^(a.factorization 2+1) + 1 at hj
  have hjpos : 0 < j := by
    by_contra! hz
    exact hp.ne_one (by simpa [Nat.eq_zero_of_le_zero hz] using hj)
  have hpbig := Nat.le_mul_of_pos_left (2^(a.factorization 2+1)) hjpos
  have hb : a.factorization 2+1 < (2:ℕ)^(a.factorization 2+1) := Nat.lt_pow_self (by decide)
  omega

theorem reductions_iff :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1.H1 ↔ HighLevels ∧ FixedPrime := by
  rw [uniform_iff]
  constructor
  · rintro ⟨B,hB⟩
    constructor
    · refine ⟨B,fun n hn ht => ?_⟩
      let a := n.factorization 2
      change B < a.factorization 2 at ht
      have ha : 0 < a := positive_two_exponent hn
      apply Nat.coprime_of_dvd
      intro p hp hF hpa
      have hs := (support_iff ha hp hF).mpr hpa
      have hs' := (power_le_part hs).trans (hB n hn)
      have hpb : p ≤ B := (Nat.le_self_pow (hp.factorization_pos_of_dvd ha.ne' hpa).ne' p).trans hs'
      have hpbig : a.factorization 2 < p := level_lt_prime hp hF
      omega
    · intro p
      refine ⟨B,fun n hn hp hF hd => ?_⟩
      have ha := positive_two_exponent hn
      have hpa := (dvd_pow_self p (Nat.succ_ne_zero B)).trans hd
      have hs := (support_iff ha hp hF).mpr hpa
      have hk := (hp.pow_dvd_iff_le_factorization ha.ne').mp hd
      have lower := Nat.pow_le_pow_right hp.pos hk
      have upper := (power_le_part hs).trans (hB n hn)
      have hh : B+1 < p^(B+1) := Nat.lt_pow_self hp.one_lt
      omega
  · rintro ⟨⟨T,hT⟩,fixed⟩
    unfold FixedPrime at fixed
    choose k hk using fixed
    let P := Finset.range (2^(2^T)+2)
    refine ⟨∏ p ∈ P,(p+1)^(k p),fun n hn => ?_⟩
    let a := n.factorization 2
    have ha : 0 < a := positive_two_exponent hn
    have hsmall {p : ℕ} (hs : p ∈ support a) : a.factorization 2 ≤ T := by
      by_contra! ht
      obtain ⟨hm,hF⟩ := Finset.mem_filter.mp hs
      have hp := Nat.prime_of_mem_primeFactors hm
      exact hp.not_dvd_one (by
        have d := Nat.dvd_gcd hF ((support_iff ha hp hF).mp hs)
        rwa [(hT n hn ht).gcd_eq_one] at d)
    have hsub : support a ⊆ P := by
      intro p hs
      have hd := (Finset.mem_filter.mp hs).2
      have hp := Nat.le_of_dvd (show 0 < base a from Nat.succ_pos _) hd
      have hbase := Nat.pow_le_pow_right (by decide : 0 < 2)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (hsmall hs))
      apply Finset.mem_range.mpr
      dsimp [base] at hp
      omega
    calc
      part a ≤ ∏ p ∈ support a,(p+1)^(k p) := by
        apply Finset.prod_le_prod (fun _ _ => by positivity)
        intro p hs
        obtain ⟨hm,hF⟩ := Finset.mem_filter.mp hs
        have hp := Nat.prime_of_mem_primeFactors hm
        have hv : a.factorization p ≤ k p := by
          have hno := hk p n hn hp hF
          rw [hp.pow_dvd_iff_le_factorization ha.ne'] at hno
          omega
        rw [index_val (prime_ne_two hF)]
        exact (Nat.pow_le_pow_right hp.pos hv).trans (Nat.pow_le_pow_left (by omega) _)
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le hsub (fun _ _ => Nat.zero_le _)
        (fun p _ _ => Nat.one_le_pow _ _ (by omega))

theorem high_of_base_gcd (bound : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2.H1) :
    HighLevels := by
  obtain ⟨A,hA⟩ := bound
  refine ⟨max 4 A,fun n hn ht => ?_⟩
  let a := n.factorization 2
  change max 4 A < a.factorization 2 at ht
  have ha : 0 < a := positive_two_exponent hn
  have ht' : a.factorization 2 < 2^a.factorization 2 := Nat.lt_pow_self (by decide)
  have had : 2^a.factorization 2 ≤ a := Nat.le_of_dvd ha (Nat.ordProj_dvd _ _)
  apply Nat.coprime_of_dvd
  intro p hp hF hpa
  have hsup := (support_iff ha hp hF).mpr hpa
  have hrep := (support_repeated hn ha hsup).1
  have hcore : p ∣ core n := by
    apply Nat.dvd_of_mem_primeFactors
    rw [core,primeFactors_ppart (show repeated n ⊆ n.primeFactors from Finset.filter_subset _ _)]
    exact hrep
  have hub : Nat.gcd (core n) (base a) ≤ A := hA n hn (many_simple_primes hn (by change 5 ≤ a; omega))
    ⟨p,hrep⟩ (by change 4 ≤ a; omega) (by change 1 ≤ a.factorization 2; omega)
  have hle := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right (core n) (show 0 < base a from Nat.succ_pos _))
    (Nat.dvd_gcd hcore hF)
  have lower : a.factorization 2 < p := level_lt_prime hp hF
  omega

/-- Once the sibling's base gcd bound is available, only the fixed-prime exclusions remain. -/
theorem fixed_iff_of_base_gcd (h : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2.H1) :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1.H1 ↔ FixedPrime := by
  rw [reductions_iff]
  exact and_iff_right (high_of_base_gcd h)

end FermatIndex

#print axioms FermatIndex.seed_valuation
#print axioms FermatIndex.support_repeated
#print axioms FermatIndex.target_eq_part
#print axioms FermatIndex.part_dvd_index
#print axioms FermatIndex.uniform_iff
#print axioms FermatIndex.support_iff
#print axioms FermatIndex.power_le_part
#print axioms FermatIndex.reductions_iff
#print axioms FermatIndex.high_of_base_gcd
#print axioms FermatIndex.fixed_iff_of_base_gcd
