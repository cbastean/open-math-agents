import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3

/-!
# Fermat-seed overlap in the admissible branch of Erdős 1052

For admissible repeated odd primes, a pure power-of-two exponent a and v3(n)=1,
the Fermat seed cannot be coprime to all odd-component unitary sums. For a at
least 30 a repeated odd prime 2 modulo 3 occurs to odd multiplicity in both
the seed and an odd component sum. The proof combines a small simple supplier
of 3 with the order of 2 at Fermat divisors. The smaller exponents give the
prime seeds 17, 257 and 65537, which cannot supply the required square alone.

The weight certificate is specialized from the merged R1.H2.R1.H2.R1
reduction by @adammcarter (PR 1159). The Fermat order calculation is from the parent by @Narden91,
and the mod-3 parity lemma follows the merged argument by @Rickxscz.

Credit: @cbastean.
-/
namespace UnitaryFermatOverlap
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main

/- The next weight certificate is adapted from the merged sibling R1.H2.R1.H2.R1. -/

theorem case_parent_ge59 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKK : K ≤ K' ∧
      (K' : ℚ) / K * ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 10 ≤ m)
    (h59 : ∀ p ∈ P, 3 ∣ p + 1 → 59 ≤ p) : False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (60 / 58) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (60 / 58) := by rw [hβ]; norm_num
  have b7 : β 7 = 4 / 3 := by rw [hβ]; norm_num
  have b31 : β 31 = 16 / 15 := by rw [hβ]; norm_num
  have b127 : β 127 = 64 / 63 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 => by
      rw [hβ, if_neg e3]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    rw [bd p e3]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master hP hN hK hKK E hm β hB ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      have hge := h59 p hp hd
      rw [b3]
      exact step_ge (t := 59) (by norm_num) hge (hB p hp).2 (by norm_num)
    exact absurd (bd c e3) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num



theorem bound_without_small_three_supplier {n : ℕ} {N : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hΛ : ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
    (hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ N → n.factorization r = 1)
    (hcore : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ n → p ∉ N → 3 ∣ p + 1 → 59 ≤ p) :
    padicValNat 2 n ≤ 9 := by
  by_contra hcon
  have hn0 : n ≠ 0 := h.2.ne'
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  rw [← hfac] at hcon
  have hm : 10 ≤ n.factorization 2 := by omega
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have E := kernel_balance h h2 hs
  have hP : ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), p.Prime ∧ p ≠ 2 :=
    fun p hp => by
      have h1 := (Finset.mem_filter.mp hp).1
      exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase h1), Finset.ne_of_mem_erase h1⟩
  have hMmem : ∀ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N),
      z.Prime ∧ z ∈ N ∧ 1 ≤ n.factorization z := fun z hz => by
    obtain ⟨h1, hzN⟩ := Finset.mem_filter.mp hz
    have hzpf := Finset.mem_of_mem_erase h1
    exact ⟨Nat.prime_of_mem_primeFactors hzpf, hzN,
      (Nat.prime_of_mem_primeFactors hzpf).factorization_pos_of_dvd hn0
        (Nat.dvd_of_mem_primeFactors hzpf)⟩
  have hK : ∀ c : ℕ, c.Prime →
      c ∣ ∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), z ^ n.factorization z →
      c ∈ N := fun c hc hd => by
    obtain ⟨z, hz, hcz⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hd
    obtain ⟨hzp, hzN, _⟩ := hMmem z hz
    rw [(Nat.prime_dvd_prime_iff_eq hc hzp).mp (hc.dvd_of_dvd_pow hcz)]
    exact hzN
  have hK1 : ∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), z ^ n.factorization z ≤
      ∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), (1 + z ^ n.factorization z) :=
    Finset.prod_le_prod' fun z _ => Nat.le_add_left _ _
  have hs0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
  have hNq : ∀ z ∈ N, (N.card : ℚ) + 3 ≤ z := fun z hz => by exact_mod_cast (hN z hz).2.2
  have hK2 : ((∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N),
        (1 + z ^ n.factorization z) : ℕ) : ℚ) /
      ((∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), z ^ n.factorization z : ℕ) : ℚ) *
      ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 := by
    have hΛ0 : (0 : ℚ) ≤ ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) :=
      Finset.prod_nonneg fun z hz => by
        have := hNq z hz
        exact div_nonneg (by linarith) (by linarith)
    have hratio : ((∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N),
          (1 + z ^ n.factorization z) : ℕ) : ℚ) /
        ((∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), z ^ n.factorization z : ℕ) : ℚ) ≤
        ∏ z ∈ N, (1 + 1 / (z : ℚ)) := by
      push_cast
      rw [← Finset.prod_div_distrib]
      refine (Finset.prod_le_prod (fun z hz => ?_) (fun z hz => ?_)).trans
        (Finset.prod_le_prod_of_subset_of_one_le (fun z hz => (hMmem z hz).2.1)
          (fun z _ => by positivity)
          (fun z _ _ => by
            have : (0 : ℚ) ≤ 1 / (z : ℚ) := by positivity
            linarith))
      · positivity
      · obtain ⟨hzp, hzN, he⟩ := hMmem z hz
        have hz1 : (1 : ℚ) ≤ z := by exact_mod_cast hzp.one_lt.le
        have hpow : (z : ℚ) ≤ (z : ℚ) ^ n.factorization z := by
          calc (z : ℚ) = (z : ℚ) ^ 1 := (pow_one _).symm
            _ ≤ (z : ℚ) ^ n.factorization z := pow_le_pow_right₀ hz1 he
        have hzpos : (0 : ℚ) < z := by linarith
        rw [div_le_iff₀ (by linarith)]
        have : 1 / (z : ℚ) * (z : ℚ) ^ n.factorization z ≥ 1 := by
          rw [ge_iff_le, one_div, ← div_eq_inv_mul, le_div_iff₀ hzpos]
          linarith
        nlinarith
    calc _ ≤ (∏ z ∈ N, (1 + 1 / (z : ℚ))) * ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 2 - (N.card : ℚ))) :=
          mul_le_mul_of_nonneg_right hratio hΛ0
      _ = ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun z hz => ?_
          have := hNq z hz
          have hzpos : (z : ℚ) ≠ 0 := by linarith
          have hden : (z : ℚ) - 2 - (N.card : ℚ) ≠ 0 := by linarith
          field_simp
      _ ≤ 2101 / 2097 := hΛ
  have hmemP : ∀ q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N),
      q.Prime ∧ q ∣ n ∧ q ∉ N := fun q hq => by
    obtain ⟨h1, hqN⟩ := Finset.mem_filter.mp hq
    have hq' := Finset.mem_of_mem_erase h1
    exact ⟨Nat.prime_of_mem_primeFactors hq', Nat.dvd_of_mem_primeFactors hq', hqN⟩
  exact case_parent_ge59 hP hN hK ⟨hK1,hK2⟩ E hm (fun p hp hd =>
    hcore p (hmemP p hp).1 (hP p hp).2 (hmemP p hp).2.1 (hmemP p hp).2.2 hd)

/- The order calculation below follows the supplied parent by @Narden91. -/

private lemma pow_two_order_dvd_pred {z r : ℕ} (hz : z.Prime) (hz2 : z ≠ 2)
    {x : ZMod z} (hx : x ^ (2 ^ r) = -1) :
    2 ^ (r + 1) ∣ z - 1 := by
  let : Fact z.Prime := ⟨hz⟩
  have hneg1 : (-1 : ZMod z) ≠ 1 := by
    intro h
    have h2zero : (2 : ZMod z) = 0 := by linear_combination -h
    have hzdvd : z ∣ 2 := (ZMod.natCast_eq_zero_iff 2 z).mp (by simpa using h2zero)
    exact hz2 (((Nat.dvd_prime Nat.prime_two).mp hzdvd).resolve_left hz.ne_one)
  have hxpow : x ^ (2 ^ (r + 1)) = 1 := by
    rw [pow_succ, pow_mul, hx]
    norm_num
  have hord_dvd : orderOf x ∣ 2 ^ (r + 1) := orderOf_dvd_of_pow_eq_one hxpow
  obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hord_dvd
  have hj_eq_top : j = r + 1 := by
    by_contra hne
    have hj_le_r : j ≤ r := by omega
    have hdvd_r : orderOf x ∣ 2 ^ r := by
      rw [hj_eq]
      exact Nat.pow_dvd_pow 2 hj_le_r
    have hx1 : x ^ (2 ^ r) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd_r
    exact hneg1 (hx.symm.trans hx1)
  have hord_eq : orderOf x = 2 ^ (r + 1) := by rw [hj_eq, hj_eq_top]
  have hx_ne : x ≠ 0 := by
    intro h0
    rw [h0, zero_pow (pow_ne_zero r two_ne_zero)] at hx
    have h1 : (1 : ZMod z) = 0 := by linear_combination hx
    exact one_ne_zero h1
  let u : (ZMod z)ˣ := Units.mk0 x hx_ne
  have hu_pow : u ^ (z - 1) = 1 := by
    ext
    change x ^ (z - 1) = 1
    exact ZMod.pow_card_sub_one_eq_one hx_ne
  have hu_ord_dvd : orderOf u ∣ z - 1 := orderOf_dvd_of_pow_eq_one hu_pow
  have hu_ord_eq : orderOf u = orderOf x := by
    simpa [u] using (orderOf_units (y := u)).symm
  rw [hu_ord_eq, hord_eq] at hu_ord_dvd
  exact hu_ord_dvd



private lemma two_mul_pow_dvd_pred_of_fermat {z s : ℕ} (hz : z.Prime) (hz2 : z ≠ 2)
    (hdvd : z ∣ 2 ^ (2 ^ s) + 1) : 2 * 2 ^ s ∣ z - 1 := by
  let : Fact z.Prime := ⟨hz⟩
  have hcast : (2 : ZMod z) ^ (2 ^ s) = -1 := by
    have h0 : ((2 ^ (2 ^ s) + 1 : ℕ) : ZMod z) = 0 := (ZMod.natCast_eq_zero_iff _ z).mpr hdvd
    push_cast at h0
    linear_combination h0
  have h := pow_two_order_dvd_pred hz hz2 (r := s) hcast
  rwa [pow_succ, mul_comm] at h



/- Odd valuation witness from the merged sibling by @Rickxscz. -/

theorem odd_factor_two_mod_three {M : ℕ} (hM : M % 3 = 2) :
    ∃ z ∈ M.primeFactors, z % 3 = 2 ∧ Odd (M.factorization z) := by
  have hM0 : M ≠ 0 := by omega
  by_contra hnone
  push Not at hnone
  have hmod1 : (∏ p ∈ M.primeFactors, p ^ M.factorization p) % 3 = 1 := by
    have key : ∀ s : Finset ℕ, (∀ p ∈ s, p ^ M.factorization p % 3 = 1) →
        (∏ p ∈ s, p ^ M.factorization p) % 3 = 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hs
        rw [Finset.prod_insert ha, Nat.mul_mod, hs a (Finset.mem_insert_self a s),
          ih (fun p hp => hs p (Finset.mem_insert_of_mem hp))]
    apply key
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hp3 : p % 3 ≠ 0 := by
      intro h0
      have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
      have : 3 ∣ M := h3p.trans hpd
      omega
    rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with h1 | h2
    · rw [Nat.pow_mod, h1, one_pow]; rfl
    · have hev : Even (M.factorization p) := Nat.not_odd_iff_even.mp (hnone p hp h2)
      obtain ⟨k, hk⟩ := hev
      rw [hk, show k + k = 2 * k by ring, pow_mul, Nat.pow_mod, Nat.pow_mod p 2 3, h2]
      norm_num
  rw [prod_primeFactors_pow_self hM0] at hmod1
  omega


theorem divisor_order {a p : ℕ} (ha : 0<a) (hc : ordCompl[2] a = 1)
    (hp : p.Prime) (hd : p ∣ 2^a+1) : 2*a ∣ p-1 := by
  have hpow := Nat.ordProj_mul_ordCompl_eq_self a 2
  rw [hc, mul_one] at hpow
  have hp2 : p≠2 := by
    rintro rfl
    have ha2 := dvd_pow_self 2 ha.ne'
    exact (by decide : ¬2 ∣ 1) ((Nat.dvd_add_right ha2).mp hd)
  exact hpow ▸ two_mul_pow_dvd_pred_of_fermat hp hp2 (hpow.symm ▸ hd)

theorem distinct_three_sources_impossible {n s z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hv : n.factorization 3=1) (hs : s ∈ n.primeFactors) (hz : z ∈ n.primeFactors) (hne : s≠z)
    (hsd : 3 ∣ 1+s^n.factorization s) (hzd : 3 ∣ 1+z^n.factorization z) : False := by
  let F := fun i : ℕ => 1+i^n.factorization i
  have hdiv : 3^2 ∣ ∏ i ∈ n.primeFactors, F i := by
    rw [pow_two, ← Finset.mul_prod_erase n.primeFactors F hs]
    exact Nat.mul_dvd_mul hsd (hzd.trans (Finset.dvd_prod_of_mem F (mem_erase.mpr ⟨hne.symm,hz⟩)))
  change 3^2 ∣ ∏ i ∈ n.primeFactors, (1+i^n.factorization i) at hdiv
  rw [prod_eq_two_mul h] at hdiv
  have hn := (show Nat.Coprime (3^2) 2 by decide).dvd_of_dvd_mul_left hdiv
  have := (Nat.prime_three.pow_dvd_iff_le_factorization h.2.ne').mp hn
  omega

theorem shared_odd_source {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hN : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hΛ : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097)
    (ha : 30 ≤ padicValNat 2 n) (h4 : 4 ∣ padicValNat 2 n)
    (hc : ordCompl[2] (padicValNat 2 n) = 1) (hv : n.factorization 3=1) :
    ∃ z ∈ S, z%3=2 ∧ 2*padicValNat 2 n ∣ z-1 ∧
      Odd ((2^padicValNat 2 n + 1).factorization z) ∧
      ∃ r ∈ n.primeFactors, r≠2 ∧ r≠z ∧ Odd ((1+r^n.factorization r).factorization z) := by
  classical
  let a := padicValNat 2 n
  let F := fun r : ℕ => 1+r^n.factorization r
  have h2e : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have h2n : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    Nat.dvd_of_factorization_pos (by rw [h2e]; exact (show 0<a by dsimp [a]; omega).ne'),h.2.ne'⟩
  have hsimp (r : ℕ) (hr : r ∈ n.primeFactors) (hr2 : r≠2) (hrS : r∉S) : n.factorization r=1 := by
    have hpr := Nat.prime_of_mem_primeFactors hr
    have hpos := hpr.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra hneq
    exact hrS ((hS r).mpr ⟨hpr,hr2,(hpr.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)⟩)
  have hsmall : ∃ s : ℕ, s.Prime ∧ s≠2 ∧ s ∣ n ∧ s ∉ S ∧ 3 ∣ s+1 ∧ s<59 := by
    by_contra hnone
    push Not at hnone
    have := bound_without_small_three_supplier h
      (fun z hz => ⟨((hS z).mp hz).1,hN z hz⟩) hΛ hsimp hnone
    omega
  obtain ⟨s,hsp,hs2,hsn,hsS,hs3,hs59⟩ := hsmall
  have hsm := Nat.mem_primeFactors.mpr ⟨hsp,hsn,h.2.ne'⟩
  have hf3 : (2^a+1)%3=2 := by
    obtain ⟨k,hk⟩ := h4
    change a=4*k at hk
    rw [hk, pow_mul, Nat.add_mod, Nat.pow_mod]
    norm_num
  obtain ⟨z,hzm,hz3,hzo⟩ := odd_factor_two_mod_three hf3
  have hz := Nat.prime_of_mem_primeFactors hzm
  have hzd := Nat.dvd_of_mem_primeFactors hzm
  have hzord := divisor_order (a:=a) (by dsimp [a]; omega) hc hz hzd
  have hzbig := Nat.le_of_dvd (by have := hz.two_le; omega : 0<z-1) hzord
  have hz2 : z≠2 := by dsimp [a] at hzbig; omega
  have hsz : s≠z := by dsimp [a] at hzbig; omega
  have hsrc : z ∣ F 2 := by simpa only [F,h2e, Nat.add_comm] using hzd
  have hzn : z ∣ n := by
    have hd := hsrc.trans (Finset.dvd_prod_of_mem F h2n)
    change z ∣ ∏ r ∈ n.primeFactors, (1+r^n.factorization r) at hd
    rw [prod_eq_two_mul h] at hd
    exact (hz.dvd_mul.mp hd).resolve_left (fun ht => hz2 ((Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp ht))
  have hzp := Nat.mem_primeFactors.mpr ⟨hz,hzn,h.2.ne'⟩
  have hze : Even (n.factorization z) := by
    by_contra hno
    have ho := Nat.not_even_iff_odd.mp hno
    have hmod : 3 ∣ 1+z^n.factorization z := by
      obtain ⟨k,hk⟩ := ho
      apply Nat.dvd_of_mod_eq_zero
      rw [hk,pow_succ,pow_mul,Nat.add_mod,Nat.mul_mod,Nat.pow_mod,Nat.pow_mod z 2 3,hz3]
      norm_num
    exact distinct_three_sources_impossible h hv hsm hzp hsz
      (by simpa only [hsimp s hsm hs2 hsS,pow_one,Nat.add_comm] using hs3) hmod
  have hzS : z ∈ S := by
    have hpos := hz.factorization_pos_of_dvd h.2.ne' hzn
    have := Nat.even_iff.mp hze
    exact (hS z).mpr ⟨hz,hz2,(hz.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)⟩
  have hsum : (F 2).factorization z + ∑ r ∈ n.primeFactors.erase 2, (F r).factorization z = n.factorization z := by
    rw [Finset.add_sum_erase n.primeFactors (fun r => (F r).factorization z) h2n,
      ← Nat.factorization_prod_apply (g := F) (fun r _ => by dsimp [F]; omega)]
    change (∏ r ∈ n.primeFactors, (1+r^n.factorization r)).factorization z=_
    rw [prod_eq_two_mul h,Nat.factorization_mul (by decide) h.2.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (fun ht => hz2 ((Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp ht)),zero_add]
  have hf2 : F 2 = 2^a+1 := by dsimp [F]; rw [h2e,Nat.add_comm]
  have hother : ∃ r ∈ n.primeFactors.erase 2, Odd ((F r).factorization z) := by
    by_contra hnone
    push Not at hnone
    have hev := Finset.even_sum (fun r => (F r).factorization z) (fun r hr => Nat.not_odd_iff_even.mp (hnone r hr))
    rw [hf2] at hsum
    have := Nat.even_iff.mp hev
    have := Nat.even_iff.mp hze
    have := Nat.odd_iff.mp hzo
    omega
  obtain ⟨r,hr,hor⟩ := hother
  have hd := Nat.dvd_of_factorization_pos (show (F r).factorization z≠0 by have := Nat.odd_iff.mp hor; omega)
  have hrz : r≠z := by
    rintro rfl
    have he := hz.factorization_pos_of_dvd h.2.ne' hzn
    exact hz.not_dvd_one ((Nat.dvd_add_left (dvd_pow_self _ he.ne')).mp hd)
  exact ⟨z,hzS,hz3,hzord,hzo,r,mem_of_mem_erase hr,ne_of_mem_erase hr,hrz,hor⟩

theorem coprime_seed_bound {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hN : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hΛ : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097)
    (h4 : 4 ∣ padicValNat 2 n) (hc : ordCompl[2] (padicValNat 2 n) = 1)
    (hv : n.factorization 3=1)
    (hcop : (2^padicValNat 2 n + 1).Coprime (∏ r ∈ n.primeFactors.erase 2, (1+r^n.factorization r))) :
    padicValNat 2 n ≤ 29 := by
  by_contra! ha
  obtain ⟨z,hz,-,-,hseed,r,hr,hr2,-,hodd⟩ := shared_odd_source h hS hN hΛ ha h4 hc hv
  have hd := Nat.dvd_gcd (Nat.dvd_of_factorization_pos hseed.pos.ne')
      ((Nat.dvd_of_factorization_pos hodd.pos.ne').trans (Finset.dvd_prod_of_mem
        (fun i => 1+i^n.factorization i) (mem_erase.mpr ⟨hr2,hr⟩)))
  rw [hcop] at hd
  exact ((hS z).mp hz).1.not_dvd_one hd

/-- The coprime branch is empty even at the remaining small powers of two.
For a=4,8,16 the seed itself is prime, inconsistent with an isolated repeated divisor. -/
theorem seed_must_intersect {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hN : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hΛ : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097)
    (hmin : 4 ≤ padicValNat 2 n)
    (h4 : 4 ∣ padicValNat 2 n) (hc : ordCompl[2] (padicValNat 2 n) = 1)
    (hv : n.factorization 3=1)
    (hex : ∃ z ∈ S, z ∣ 2^padicValNat 2 n+1) :
    ¬(2^padicValNat 2 n + 1).Coprime (∏ r ∈ n.primeFactors.erase 2, (1+r^n.factorization r)) := by
  intro hcop
  let a := padicValNat 2 n
  have hsmall : a ≤ 29 := coprime_seed_bound h hS hN hΛ h4 hc hv hcop
  have hpow := Nat.ordProj_mul_ordCompl_eq_self a 2
  change ordCompl[2] a = 1 at hc
  rw [hc,mul_one] at hpow
  change 2^(a.factorization 2)=a at hpow
  have hlt : a.factorization 2 < 5 := by
    by_contra! he
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) he
    rw [hpow] at hh
    norm_num at hh
    omega
  have hprime : (2^a+1).Prime := by
    change 4 ≤ a at hmin
    obtain ⟨s,hs⟩ : ∃ s < 5, 2^s=a := ⟨_,hlt,hpow⟩
    obtain ⟨hs,ha⟩ := hs
    interval_cases s <;> norm_num at ha <;> rw [← ha] at hmin ⊢ <;> norm_num at *
  obtain ⟨z,hzS,hzd⟩ := hex
  obtain ⟨hz,hz2,hsq⟩ := (hS z).mp hzS
  have heq : z=2^a+1 := (Nat.prime_dvd_prime_iff_eq hz hprime).mp hzd
  have h2e : n.factorization 2=a := Nat.factorization_def n Nat.prime_two
  have h2n : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,Nat.dvd_of_factorization_pos
    (by rw [h2e]; change padicValNat 2 n ≠ 0; omega),h.2.ne'⟩
  have hbal := prod_eq_two_mul h
  rw [← Finset.mul_prod_erase _ (fun r => 1+r^n.factorization r) h2n,h2e,
    Nat.add_comm 1 (2^a), ← heq] at hbal
  have hmul : z^2 ∣ z * ∏ r ∈ n.primeFactors.erase 2, (1+r^n.factorization r) :=
    hbal ▸ hsq.trans (dvd_mul_left _ _)
  have hcopz : z.Coprime (∏ r ∈ n.primeFactors.erase 2, (1+r^n.factorization r)) := heq ▸ hcop
  have hd := (hcopz.pow_left 2).dvd_of_dvd_mul_right hmul
  have hle := Nat.le_of_dvd hz.pos hd
  have := hz.two_le
  nlinarith


end UnitaryFermatOverlap

