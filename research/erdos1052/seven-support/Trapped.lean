import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.Fermat

/-! A prime component forced by the residue class 13 modulo 15.
The unitary product identity is from @adammcarter's reduction. -/
namespace SevenTrapped
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

def trapped (x : ℕ) : Prop := x % 15 = 13 ∧ x % 8 ≠ 1
instance (x : ℕ) : Decidable (trapped x) := by unfold trapped; infer_instance

private theorem pow_cycle (j : ℕ) : 2^j ≡ 2^(j%4) [MOD 15] := by
  have h : (2:ℕ)^4 ≡ 1 [MOD 15] := by decide
  have h' := (h.pow (j/4)).mul_right (2^(j%4))
  rw [one_pow,one_mul,←pow_mul,←pow_add,Nat.div_add_mod] at h'
  exact h'

theorem pure_successor {x q j : ℕ} (hx : trapped x) (hq : q.Prime)
    (hgt : x < q) (eq : q+1 = 2^j*x) : trapped q := by
  obtain ⟨hx15,_⟩ := hx
  have hxlo : 13 ≤ x := by omega
  have h3 : ¬3 ∣ q := fun h => (show q ≠ 3 by omega)
    ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hq).mp h).symm
  have h5 : ¬5 ∣ q := fun h => (show q ≠ 5 by omega)
    ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hq).mp h).symm
  have hr := (pow_cycle j).mul (show x ≡ 13 [MOD 15] from hx15)
  rw [←eq] at hr
  change (q+1)%15 = (2^(j%4)*13)%15 at hr
  have hj : j%4 = 3 := by
    have hjlt := Nat.mod_lt j (by decide : 0<4)
    generalize j%4 = t at hjlt hr ⊢
    interval_cases t <;> norm_num at hr <;> omega
  rw [hj] at hr
  norm_num at hr
  have hd : 8 ∣ 2^j := Nat.pow_dvd_pow 2 (show 3 ≤ j by omega)
  have hd' : 8 ∣ q+1 := eq ▸ dvd_mul_of_dvd_left hd x
  exact ⟨by omega,by omega⟩

set_option maxRecDepth 4096 in
theorem mixed_supplier {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (he : n.factorization 3=7) (ha : 4 ∣ n.factorization 2)
    (hex : ∃p∈n.primeFactors,trapped p) :
    ∃x∈n.primeFactors, trapped x ∧ ∃q∈n.primeFactors, x<q ∧
      x∣q+1 ∧ ∀ j : ℕ, q+1 ≠ 2^j*x := by
  classical
  let T := n.primeFactors.filter trapped
  have hT : T.Nonempty := by obtain ⟨p,hm,hr⟩ := hex; exact ⟨p,Finset.mem_filter.mpr ⟨hm,hr⟩⟩
  let x := T.max' hT
  obtain ⟨hxmem,hxt⟩ := Finset.mem_filter.mp (T.max'_mem hT)
  change x∈n.primeFactors at hxmem
  change trapped x at hxt
  have hxp := Nat.prime_of_mem_primeFactors hxmem
  have hx15 := hxt.1
  have hxlo : 13 ≤ x := by omega
  have hx2 : x≠2 := by omega
  have hh := (sum_udiv_of_isUnitaryPerfect hn).2
  rw [sum_udiv_eq_prod hn.2.ne'] at hh
  have hd : x ∣ ∏p∈n.primeFactors, (1+p^n.factorization p) := by
    rw [hh]; exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hxmem) 2
  obtain ⟨q,hq,dq⟩ := (hxp.prime.dvd_finsetProd_iff _).mp hd
  have hqp := Nat.prime_of_mem_primeFactors hq
  have q2 : q ≠ 2 := by
    rintro rfl
    obtain ⟨k,hk⟩ := ha
    have hk' : n.factorization 2 = k*(2^2) := by omega
    have hseed : x ∣ (2^k)^(2^2)+1 := by
      rw [←pow_mul,←hk',Nat.add_comm]; exact dq
    obtain ⟨t,ht⟩ := Nat.pow_pow_add_primeFactors_one_lt hxp hx2 hseed
    norm_num at ht
    exact hxt.2 (by omega)
  have q3 : q ≠ 3 := by
    rintro rfl
    rw [he] at dq
    change x ∣ 2188 at dq
    have d : x ∣ 4 ∨ x ∣ 547 := hxp.dvd_mul.mp (show x ∣ 4*547 from dq)
    rcases d with d|d
    · have := Nat.le_of_dvd (by decide : 0<4) d; omega
    · have := (Nat.prime_dvd_prime_iff_eq hxp (by decide : Nat.Prime 547)).mp d; omega
  have v := hqp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hq)
  have simple : n.factorization q = 1 := by
    by_contra h
    exact q3 ((hu q).mp ⟨hqp,q2,(hqp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  have hdq : x∣q+1 := by simpa [simple,Nat.add_comm] using dq
  have hxodd := hxp.odd_of_ne_two hx2
  have hqodd := hqp.odd_of_ne_two q2
  rw [Nat.odd_iff] at hxodd hqodd
  have hle := Nat.le_of_dvd (Nat.succ_pos q) hdq
  have hgt : x<q := by
    by_contra! bad
    have : q+1=x ∨ q=x := by omega
    rcases this with h|h
    · omega
    · rw [h] at hdq
      have : x∣1 := by simpa using Nat.dvd_sub hdq (dvd_refl x)
      exact hxp.not_dvd_one this
  refine ⟨x,hxmem,hxt,q,hq,hgt,hdq,?_⟩
  intro j eq
  have ht : q ∈ T := Finset.mem_filter.mpr ⟨hq,pure_successor hxt hqp hgt eq⟩
  exact (not_le_of_gt hgt) (T.le_max' q ht)

theorem mixed_factor {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (he : n.factorization 3=7) (ha : 4 ∣ n.factorization 2)
    (hex : ∃p∈n.primeFactors,trapped p) :
    ∃x∈n.primeFactors, trapped x ∧ ∃q∈n.primeFactors, ∃p∈n.primeFactors,
      p ≠ x ∧ 2 < p ∧ 2*x*p ∣ q+1 ∧ 6*x ≤ q+1 := by
  obtain ⟨x,hx,hxt,q,hq,hgt,hxq,hmix⟩ := mixed_supplier hn hu he ha hex
  have hx15 := hxt.1
  have hxlo : 13 ≤ x := by omega
  have hxp := Nat.prime_of_mem_primeFactors hx
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hpos := hqp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hq)
  have hq1 : n.factorization q = 1 := by
    by_contra h
    have := (hu q).mp ⟨hqp,by omega,(hqp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
    omega
  have hsup : q+1 ∣ 2*n := by
    have hh := (sum_udiv_of_isUnitaryPerfect hn).2
    rw [sum_udiv_eq_prod hn.2.ne'] at hh
    rw [←hh]
    simpa [hq1,Nat.add_comm] using
      (Finset.dvd_prod_of_mem (fun t : ℕ => 1+t^n.factorization t) hq)
  have hxcp : x.Coprime 2 := (Nat.coprime_primes hxp Nat.prime_two).mpr (by omega)
  have hsq : ¬ x^2 ∣ q+1 := by
    intro h
    have := (hu x).mp ⟨hxp,by omega,(hxcp.pow_left 2).dvd_of_dvd_mul_left (h.trans hsup)⟩
    omega
  let k := (q+1).factorization 2
  let t := ordCompl[2] (q+1)
  have eq : 2^k*t=q+1 := Nat.ordProj_mul_ordCompl_eq_self _ _
  have hxtd : x ∣ t := (hxcp.pow_right k).dvd_of_dvd_mul_left (eq ▸ hxq)
  obtain ⟨b,hb⟩ := hxtd
  have hb1 : b≠1 := by
    rintro rfl
    exact hmix k (by simpa [hb] using eq.symm)
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hb1
  have hpt : p∣t := hb ▸ hd.trans (dvd_mul_left b x)
  have hp2 : p≠2 := by
    intro h
    have : 2∣t := h ▸ hpt
    exact Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero q) this
  have hnot : p≠x := by
    rintro rfl
    apply hsq
    rw [←eq,hb,pow_two]
    exact (Nat.mul_dvd_mul_left _ hd).trans (dvd_mul_left _ _)
  have hpq : p∣q+1 := eq ▸ hpt.trans (dvd_mul_left _ _)
  have hpd := (hp.dvd_mul.mp (hpq.trans hsup)).resolve_left (fun h => hp2
    ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  have hodd := hqp.odd_of_ne_two (show q≠2 by omega)
  rw [Nat.odd_iff] at hodd
  have hk : 1≤k := Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero q) |>.mp (by omega)
  have htwo : 2 ∣ 2^k := dvd_pow_self 2 (by omega)
  have htotal : 2*x*p ∣ q+1 := by
    rw [←eq,hb,Nat.mul_assoc]
    exact Nat.mul_dvd_mul htwo (Nat.mul_dvd_mul_left x hd)
  have hplo := hp.two_le
  have hl := Nat.le_of_dvd (Nat.succ_pos q) htotal
  have hg := Nat.mul_le_mul_left (2*x) (show 3 ≤ p by omega)
  exact ⟨x,hx,hxt,q,hq,p,Nat.mem_primeFactors.mpr ⟨hp,hpd,hn.2.ne'⟩,hnot,by omega,
    htotal,by omega⟩

end SevenTrapped

#print axioms SevenTrapped.mixed_supplier
#print axioms SevenTrapped.mixed_factor
