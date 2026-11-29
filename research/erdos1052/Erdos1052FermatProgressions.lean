import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1
import Mathlib.NumberTheory.Fermat
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic

/-!
The Fermat-pair interpretation comes from @596050's event note 216974.
The congruence and squarefree arguments follow @ayutaz's note 227555.
The successor square obstruction is the diagonal case of the merged sibling
R2.H2.R2.H2.R1, which credits @aroth01 (notes 77035 and 77475).
-/
namespace FermatTransfer

open OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1

abbrev Balance (a c : ℕ) (S : Finset ℕ) : Prop :=
  (∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q)) *
    (∏ q ∈ S, (1+q)) = (2*(2^a*c))*(∏ q ∈ S, q)

lemma squarefree_support {S : Finset ℕ} (h : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro x hx y hy hne
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (h x hx) (h y hy)).mpr hne)
  · exact fun p hp => (h p hp).squarefree

lemma seed_dvd_core_product {a c : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hc : Odd c) (bal : Balance a c S) :
    2^a+1 ∣ c * ∏ p ∈ S, p :=
  (dvd_mul_right _ _).trans
    (OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility ha hc S bal)

lemma seed_prime_mem {a c p : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hS : ∀ r ∈ S, r.Prime) (bal : Balance a c S) (hp : p.Prime)
    (hpc : ¬ p ∣ c) (hd : p ∣ 2^a+1) : p ∈ S := by
  have hprod := (hp.dvd_mul.mp (hd.trans (seed_dvd_core_product ha hc bal))).resolve_left hpc
  obtain ⟨r,hr,hpr⟩ := (hp.prime.dvd_finsetProd_iff (fun r : ℕ => r)).mp hprod
  rwa [(Nat.prime_dvd_prime_iff_eq hp (hS r hr)).mp hpr]

theorem square_in_fermat_successor_dvd_core {a c q : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hc : Odd c) (hS : ∀ r ∈ S, r.Prime) (bal : Balance a c S)
    (hF : (2 ^ (2 ^ padicValNat 2 a) + 1).Prime)
    (hFc : c < 2 ^ (2 ^ padicValNat 2 a) + 1)
    (hq : q.Prime) (hq2 : q ≠ 2)
    (hsq : q^2 ∣ (2 ^ (2 ^ padicValNat 2 a) + 1) + 1) : q ∣ c := by
  let F := 2 ^ (2 ^ padicValNat 2 a) + 1
  have hmem : F ∈ S := seed_prime_mem ha hc hS bal hF
    (fun h => hFc.not_ge (Nat.le_of_dvd hc.pos h)) (base_seed_dvd ha)
  have hleft : q*q ∣ (2*(2^a*c))*(∏ r ∈ S, r) := by
    rw [← bal]
    apply dvd_mul_of_dvd_right
    exact (show q*q ∣ 1+F by simpa only [F, pow_two, Nat.add_comm 1] using hsq).trans
      (Finset.dvd_prod_of_mem (fun r : ℕ => 1+r) hmem)
  have hbase := (squarefree_support hS).dvd_of_squarefree_of_mul_dvd_mul_left hleft
  have hnot2 : ¬ q ∣ 2 := fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  exact (hq.dvd_mul.mp ((hq.dvd_mul.mp hbase).resolve_left hnot2)).resolve_left
    (fun h => hnot2 (hq.dvd_of_dvd_pow h))

lemma seed_factor_large {a p : ℕ} (ha : 0 < a) (hp : p.Prime) (h : p ∣ 2 ^ a + 1) :
    2 ^ (padicValNat 2 a + 1) + 1 ≤ p := by
  have hp2 := (even_two.pow_of_ne_zero ha.ne').add_one.ne_two_of_dvd_nat h
  have hd : p ∣ (2 ^ Nat.divMaxPow a 2) ^ (2 ^ padicValNat 2 a) + 1 := by
    rw [← pow_mul, mul_comm, Nat.pow_padicValNat_mul_divMaxPow]
    exact h
  obtain ⟨k, hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hp hp2 hd
  have hkpos : 0 < k := by
    by_contra! hz
    have : k = 0 := by omega
    exact hp.ne_one (by simpa [this] using hk)
  rw [hk]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ hkpos) _

/-- Every repeated odd prime power in the successor is absorbed in full by the fixed core. -/
theorem power_in_fermat_successor_dvd_core {a c q k : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hc : Odd c) (hS : ∀ r ∈ S, r.Prime ∧ ¬ r ∣ 2^a*c)
    (bal : Balance a c S) (hF : (2 ^ (2 ^ padicValNat 2 a) + 1).Prime)
    (hFc : c < 2 ^ (2 ^ padicValNat 2 a) + 1)
    (hq : q.Prime) (hq2 : q ≠ 2) (hk : 2 ≤ k)
    (hpow : q^k ∣ (2 ^ (2 ^ padicValNat 2 a) + 1) + 1) : q^k ∣ c := by
  let F := 2^(2^padicValNat 2 a)+1
  have hmem : F ∈ S := seed_prime_mem ha hc (fun r hr => (hS r hr).1) bal hF
    (fun h => hFc.not_ge (Nat.le_of_dvd hc.pos h)) (base_seed_dvd ha)
  have hqc := square_in_fermat_successor_dvd_core ha hc (fun r hr => (hS r hr).1)
    bal hF hFc hq hq2 ((pow_dvd_pow q hk).trans hpow)
  have hcop : q.Coprime (∏ r ∈ S, r) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro r hr
    apply (Nat.coprime_primes hq (hS r hr).1).mpr
    rintro rfl
    exact (hS q hr).2 (dvd_mul_of_dvd_right hqc _)
  have hdiv : q^k ∣ 2^(a+1) * c * (∏ r ∈ S, r) := by
    rw [show 2^(a+1)*c = 2*(2^a*c) by rw [pow_succ]; ac_rfl, ← bal]
    apply dvd_mul_of_dvd_right
    exact (show q^k ∣ 1+F by simpa only [F, Nat.add_comm 1] using hpow).trans
      (Finset.dvd_prod_of_mem (fun r : ℕ => 1+r) hmem)
  have hodd := (Nat.coprime_primes hq Nat.prime_two).mpr hq2
  exact ((hodd.pow_right (a+1)).pow_left k).dvd_of_dvd_mul_left
    ((hcop.pow_left k).dvd_of_dvd_mul_right hdiv)

lemma prime_seed_of_pair_bound {a c D : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hS : ∀ r ∈ S, r.Prime) (bal : Balance a c S)
    (hdepth : max c D < 2^(padicValNat 2 a+1)+1)
    (pairs : ∀ p ∈ S, ∀ r ∈ S, p ≠ r → p ∣ 2^(2^padicValNat 2 a)+1 →
      r ∣ 2^a+1 → min p r ≤ D) : (2^a+1).Prime := by
  let F := 2^(2^padicValNat 2 a)+1
  have hF : 1 < F := by dsimp [F]; have := Nat.two_pow_pos (2 ^ padicValNat 2 a); omega
  let p := F.minFac
  have hpp : p.Prime := Nat.minFac_prime hF.ne'
  have hpF : p ∣ F := Nat.minFac_dvd _
  have hpseed : p ∣ 2^a+1 := hpF.trans (base_seed_dvd ha)
  have hlarge {r : ℕ} (hr : r.Prime) (hdiv : r ∣ 2^a+1) : max c D < r :=
    hdepth.trans_le (seed_factor_large ha hr hdiv)
  have hout {r : ℕ} (hr : r.Prime) (hdiv : r ∣ 2^a+1) : ¬ r ∣ c :=
    fun h => (lt_of_le_of_lt (Nat.le_max_left _ _) (hlarge hr hdiv)).not_ge (Nat.le_of_dvd hc.pos h)
  have hmem {r : ℕ} (hr : r.Prime) (hdiv : r ∣ 2^a+1) : r ∈ S :=
    seed_prime_mem ha hc hS bal hr (hout hr hdiv) hdiv
  have hcop : (2^a+1).Coprime c := Nat.coprime_of_dvd fun r hr hd => hout hr hd
  have hsq := (squarefree_support hS).squarefree_of_dvd
    (hcop.dvd_of_dvd_mul_left (seed_dvd_core_product ha hc bal))
  have huniq : (2^a+1).primeFactors = {p} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨Nat.mem_primeFactors.mpr ⟨hpp, hpseed, Nat.succ_ne_zero _⟩, ?_⟩
    intro r hr
    obtain ⟨hrp, hrd, _⟩ := Nat.mem_primeFactors.mp hr
    by_contra hne
    have hsmall := pairs p (hmem hpp hpseed) r (hmem hrp hrd) (Ne.symm hne) hpF hrd
    have hD := Nat.le_max_right c D
    have h1 := hlarge hpp hpseed
    have h2 := hlarge hrp hrd
    omega
  have hprod := Nat.prod_primeFactors_of_squarefree hsq
  rw [huniq, Finset.prod_singleton] at hprod
  exact hprod ▸ hpp

/-- Every sufficiently large support at sufficiently large depth has a single prime seed. -/
def EventualFermat : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ K T : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      5 ≤ a → 4 ≤ S.card → K < S.card → T < padicValNat 2 a → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) → Balance a c S →
      a = 2^padicValNat 2 a ∧ (2^(2^padicValNat 2 a)+1).Prime

theorem target_iff_eventual_fermat : H1 ↔ EventualFermat := by
  constructor
  · intro h c hc hpower
    obtain ⟨K,T,D,hbound⟩ := h c hc hpower
    refine ⟨K, max T (max c D), ?_⟩
    intro a S b u ha hcard hK ht hinter hS bal
    have hT : T < padicValNat 2 a := lt_of_le_of_lt (Nat.le_max_left _ _) ht
    have hcut : max c D < padicValNat 2 a := lt_of_le_of_lt (Nat.le_max_right _ _) ht
    have hd : max c D < 2^(padicValNat 2 a+1)+1 := by
      have hh : padicValNat 2 a+1 < 2^(padicValNat 2 a+1) := Nat.lt_two_pow_self
      omega
    have hp := prime_seed_of_pair_bound (by omega) hc (fun r hr => (hS r hr).1) bal hd
      (hbound a S ha hcard hK hT hinter hS bal)
    obtain ⟨s, hs⟩ := Nat.pow_of_pow_add_prime (by decide : 1 < 2) (by omega : a ≠ 0) hp
    have hdy : a = 2^padicValNat 2 a := by rw [hs, padicValNat.prime_pow]
    exact ⟨hdy, hdy ▸ hp⟩
  · intro h c hc hpower
    obtain ⟨K,T,hbound⟩ := h c hc hpower
    refine ⟨K,T,0,?_⟩
    intro a S b u ha hcard hK ht hinter hS bal p hp r hr hne hpF hrseed
    obtain ⟨hdy,hF⟩ := hbound a S ha hcard hK ht hinter hS bal
    have pF := (Nat.prime_dvd_prime_iff_eq (hS p hp).1 hF).mp hpF
    have hrF : r ∣ 2^(2^padicValNat 2 a)+1 := by
      convert hrseed using 1
      rw [← hdy]
    have rF := (Nat.prime_dvd_prime_iff_eq (hS r hr).1 hF).mp hrF
    exact (hne (pF.trans rF.symm)).elim

end FermatTransfer

/- Prime powers dividing the successors of Fermat numbers on common progressions. -/
namespace FermatPeriods

theorem power_divides_odd_shift {q : ℕ} (hq : q.Prime) (hr : q % 8 = 3) (k : ℕ) :
    Odd (q/2*q^k) ∧ q^(k+1) ∣ 2^(q/2*q^k)+1 := by
  have hp2 : q ≠ 2 := by omega
  have ho := hq.odd_of_ne_two hp2
  have hhalf : Odd (q/2) := by rw [Nat.odd_iff]; omega
  have : Fact q.Prime := ⟨hq⟩
  have hleg : legendreSym q 2 = -1 := by
    rw [legendreSym.at_two hp2, ZMod.χ₈_nat_eq_if_mod_eight]
    simp [hr, show q % 2 ≠ 0 by omega]
  have hmod := legendreSym.eq_pow q (2:ℤ)
  rw [hleg] at hmod
  have hd : q ∣ 2^(q/2)+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast at hmod ⊢
    rw [← hmod]
    simp
  have hnot : ¬ q ∣ 2^(q/2) := by
    intro h
    exact hq.not_dvd_one ((Nat.dvd_add_iff_right h).mpr hd)
  have hv := padicValNat.pow_add_pow ho hd hnot (ho.pow (n := k))
  simp only [one_pow, ← pow_mul, ← Nat.factorization_def _ hq,
    Nat.factorization_pow_self hq] at hv
  have hpos : 0 < (2^(q/2)+1).factorization q :=
    hq.factorization_pos_of_dvd (by positivity) hd
  exact ⟨hhalf.mul ho.pow, (hq.pow_dvd_iff_le_factorization (by positivity)).mpr (by omega)⟩

theorem transfer {m d s : ℕ} (hs : s ≠ 0) (hm : m ∣ 2^d+1) (hd : d ∣ 2^s-1) :
    m ∣ Nat.fermatNumber s+1 := by
  obtain ⟨j,hj⟩ := hd
  have hpow : 0 < (2:ℕ)^s := by positivity
  have hp : Even ((2:ℕ)^s) := (by decide : Even (2:ℕ)).pow_of_ne_zero hs
  have hodd : Odd (2^s-1) := by rw [Nat.odd_iff]; rw [Nat.even_iff] at hp; omega
  have hjodd : Odd j := (Nat.odd_mul.mp (hj ▸ hodd)).2
  have hsmall := hjodd.nat_add_dvd_pow_add_pow (2^d) 1
  simp only [one_pow, ← pow_mul, ← hj] at hsmall
  have hfactor : Nat.fermatNumber s+1 = (2^(2^s-1)+1)*2 := by
    have heq : (2:ℕ)^s-1+1 = 2^s := by omega
    calc
      Nat.fermatNumber s+1 = 2^(2^s-1+1)+1+1 := by rw [heq]; rfl
      _ = _ := by rw [pow_succ]; omega
  rw [hfactor]
  exact dvd_mul_of_dvd_left (hm.trans hsmall) _

/-- Any finite list of prescribed powers of primes congruent to 3 modulo 8
    divides Fermat successors simultaneously on a full progression of positive levels. -/
theorem simultaneous (Q : Finset ℕ) (k : ℕ → ℕ)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q % 8 = 3) :
    ∃ L : ℕ, 0 < L ∧ ∀ s : ℕ, 0 < s → L ∣ s →
      ∀ q ∈ Q, q^(k q + 1) ∣ Nat.fermatNumber s + 1 := by
  let D := ∏ q ∈ Q, (q/2*q^(k q))
  have hD : Odd D := by
    dsimp [D]
    exact Finset.prod_induction _ _ (fun _ _ ha hb => ha.mul hb) (by decide : Odd (1:ℕ)) fun q hq =>
      (power_divides_odd_shift (hQ q hq).1 (hQ q hq).2 (k q)).1
  refine ⟨D.totient, Nat.totient_pos.mpr hD.pos, ?_⟩
  intro s hs hm q hq
  have hf := Nat.ModEq.pow_totient hD.coprime_two_right.symm
  obtain ⟨t,ht⟩ := hm
  have hmod := hf.pow t
  rw [← pow_mul, ← ht, one_pow] at hmod
  have hd : q/2*q^(k q) ∣ D := Finset.dvd_prod_of_mem _ hq
  apply transfer hs.ne' (power_divides_odd_shift (hQ q hq).1 (hQ q hq).2 (k q)).2
  exact hd.trans hmod.symm.dvd'

/-- A square obstruction with a prime exceeding any fixed core. -/
theorem fresh_square_progression (c : ℕ) :
    ∃ q L : ℕ, c < q ∧ q.Prime ∧ q % 8 = 3 ∧ 0 < L ∧
      ∀ s : ℕ, 0 < s → L ∣ s → q^2 ∣ Nat.fermatNumber s+1 := by
  obtain ⟨q,hc,hq,hr⟩ := Nat.forall_exists_prime_gt_and_modEq c (q := 8) (a := 3)
    (by decide) (by decide)
  have heq : q % 8 = 3 := hr
  obtain ⟨L,hL,hall⟩ := simultaneous {q} (fun _ => 1) (by simpa using And.intro hq heq)
  exact ⟨q,L,hc,hq,heq,hL,fun s hs hd => hall s hs hd q (by simp)⟩

end FermatPeriods

/- The exact multiplicity of three in the successor of a Fermat number. -/
namespace FermatThree

theorem valuation (s : ℕ) (hs : 0 < s) :
    padicValNat 3 (Nat.fermatNumber s + 1) =
      if Even s then 2 + padicValNat 3 s else 1 := by
  have pos : 1 < (2:ℕ)^s := Nat.one_lt_pow hs.ne' (by decide)
  have e : Even ((2:ℕ)^s) := (by decide : Even (2:ℕ)).pow_of_ne_zero hs.ne'
  have od : Odd (2^s-1) := by rw [Nat.odd_iff]; rw [Nat.even_iff] at e; omega
  have hfactor : Nat.fermatNumber s+1 = (2^(2^s-1)+1)*2 := by
    have key : (2:ℕ)^s-1+1 = 2^s := by omega
    calc
      Nat.fermatNumber s+1 = 2^(2^s-1+1)+1+1 := by rw [key]; rfl
      _ = _ := by rw [pow_succ]; omega
  have hlte := padicValNat.pow_add_pow (p := 3) (x := 2) (y := 1)
    (by decide) (by decide) (by decide) od
  have hv2 : padicValNat 3 2 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have hv3 := padicValNat.self (by decide : 1 < 3)
  rw [hfactor, padicValNat.mul (by positivity) (by decide), hv2, add_zero]
  simp only [one_pow, show (2:ℕ)+1=3 by decide, hv3] at hlte
  rw [hlte]
  split_ifs with he
  · obtain ⟨j,hj⟩ := he
    have hsj : s = 2*j := by omega
    have hjpos : j ≠ 0 := by omega
    have hv := padicValNat.pow_sub_pow (p := 3) (x := 4) (y := 1)
      (by decide) (by decide) (by decide) (by decide) hjpos
    simp only [one_pow, show (4:ℕ)-1=3 by decide, hv3] at hv
    rw [hsj, pow_mul, show (2:ℕ)^2 = 4 by decide, hv, padicValNat.mul (by decide) hjpos,
      hv2]
    omega
  · have hodd := Nat.not_even_iff_odd.mp he
    have hnot : ¬ 3 ∣ 2^s-1 := by
      have hplus : 3 ∣ 2^s+1 := by simpa using hodd.nat_add_dvd_pow_add_pow 2 1
      omega
    rw [padicValNat.eq_zero_of_not_dvd hnot]

end FermatThree

namespace FermatCore

/-- For each fixed odd core, infinitely many levels have a prime-square
    obstruction to the Fermat factor being prime in any balanced completion. -/
theorem forbidden_progression (c : ℕ) :
    ∃ q L : ℕ, c < q ∧ q.Prime ∧ q % 8 = 3 ∧ 0 < L ∧
      ∀ (a : ℕ) (S : Finset ℕ), 0 < a → Odd c →
        (∀ r ∈ S, r.Prime) → FermatTransfer.Balance a c S →
        0 < padicValNat 2 a → L ∣ padicValNat 2 a →
        c < Nat.fermatNumber (padicValNat 2 a) →
        ¬ (Nat.fermatNumber (padicValNat 2 a)).Prime := by
  obtain ⟨q,L,hc,hq,hr,hL,hdiv⟩ := FermatPeriods.fresh_square_progression c
  refine ⟨q,L,hc,hq,hr,hL,?_⟩
  intro a S ha hcodd hS bal hs hm hbig hp
  have h := FermatTransfer.square_in_fermat_successor_dvd_core ha hcodd hS bal hp hbig
    hq (by omega) (hdiv _ hs hm)
  exact hc.not_ge (Nat.le_of_dvd hcodd.pos h)

/-- For even positive level s, a contributing prime Fermat number forces
    the entire power 3^(2+v₃(s)) into the fixed odd core. -/
theorem three_power_in_core {a c : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hS : ∀ r ∈ S, r.Prime ∧ ¬ r ∣ 2^a*c) (bal : FermatTransfer.Balance a c S)
    (hs : 0 < padicValNat 2 a) (he : Even (padicValNat 2 a))
    (hF : (Nat.fermatNumber (padicValNat 2 a)).Prime)
    (hbig : c < Nat.fermatNumber (padicValNat 2 a)) : 3^(2+padicValNat 3 (padicValNat 2 a)) ∣ c := by
  have hval := FermatThree.valuation _ hs
  rw [if_pos he] at hval
  have hd := Nat.ordProj_dvd (Nat.fermatNumber (padicValNat 2 a)+1) 3
  change 3^((Nat.fermatNumber (padicValNat 2 a)+1).factorization 3) ∣ _ at hd
  rw [Nat.factorization_def _ Nat.prime_three,hval] at hd
  exact FermatTransfer.power_in_fermat_successor_dvd_core ha hc hS bal hF hbig
    Nat.prime_three (by decide) (by omega) hd

end FermatCore
