import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! Two primitive binary seed primes for each prime index in the odd-5 branch
of Erdős #1052. The Sophie Germain splitting of `2^(2*r)+1` was used for index
congruences by @leirosario97-debug (PR #39851). Here each of its two coprime
factors yields a prime of exact order `4*r`. -/

namespace FivePrimitivePair

private theorem no25 {r : ℕ} (hr : r.Prime) (h7 : 7≤r) : ¬25∣2^(2*r)+1 := by
  have hd : ¬5∣r := by intro h; have := (Nat.dvd_prime hr).mp h; omega
  have modpow : (4^r)%25=(4^(r%10))%25 := by
    conv_lhs => rw [← Nat.mod_add_div r 10,pow_add,pow_mul]
    simp [Nat.mul_mod,Nat.pow_mod]
  have odd := hr.eq_two_or_odd.resolve_left (by omega)
  intro h
  change 25 ∣ (2:ℕ)^(2*r)+1 at h
  rw [pow_mul] at h
  have hv : (4^(r%10)%25+1)%25=0 := by
    rw [←modpow]; simpa [Nat.add_mod] using Nat.mod_eq_zero_of_dvd h
  have hrs : r%10=1 ∨ r%10=3 ∨ r%10=7 ∨ r%10=9 := by omega
  rcases hrs with hh|hh|hh|hh <;> rw [hh] at hv <;> norm_num at hv

private theorem nonfive_factor {x : ℕ} (hx : 5<x) (hn : ¬25∣x) :
    ∃ p, p.Prime ∧ p∣x ∧ p≠5 := by
  by_cases h5 : 5∣x
  · obtain ⟨t,rfl⟩ := h5
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (n:=t) (by omega)
    refine ⟨p,hp,hd.trans (dvd_mul_left _ _),?_⟩
    rintro rfl
    exact hn (Nat.mul_dvd_mul_left 5 hd)
  · obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (n:=x) (by omega)
    exact ⟨p,hp,hd,fun eq => h5 (eq ▸ hd)⟩

/-- A nonbasic prime dividing the prime-index factor has exact order `4*r`. -/
theorem exact_order {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (h7 : 7≤r)
    (h5 : p≠5) (hd : p∣2^(2*r)+1) : orderOf (2 : ZMod p)=4*r := by
  have htwo : p≠2 := by
    rintro rfl
    have hp2 : 2∣(2:ℕ)^(2*r) := dvd_pow_self 2 (by omega)
    exact (by decide : ¬2∣1) ((Nat.dvd_add_right hp2).mp hd)
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact (2<p) := ⟨by have := hp.two_le; omega⟩
  let z : ZMod p := 2
  have hz : z^(2*r) = -1 := eq_neg_of_add_eq_zero_left (by
    simpa [z] using (ZMod.natCast_eq_zero_iff _ p).mpr hd)
  have hs2 : (z^r)^2 = -1 := by simpa [←pow_mul,Nat.mul_comm] using hz
  have ho4 : orderOf (z^r) ∣ 4 := orderOf_dvd_of_pow_eq_one (by
    rw [show 4=2*2 by decide,pow_mul,hs2]; norm_num)
  have ho2 : ¬orderOf (z^r) ∣ 2 := fun h =>
    ZMod.neg_one_ne_one (hs2.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
  have hoeq : orderOf (z^r)=4 := by
    have hle := Nat.le_of_dvd (by decide : 0<4) ho4
    generalize orderOf (z^r) = v at *
    interval_cases v <;> norm_num at *
  have hfour : 4 ∣ orderOf z := hoeq ▸ orderOf_pow_dvd r
  have power : (z^4)^r=1 := by
    rw [←pow_mul,show 4*r=(2*r)*2 by ring,pow_mul,hz]; norm_num
  have honer : orderOf (z^4)≠1 := by
    intro h1
    have heq := orderOf_eq_one_iff.mp h1
    rw [show 4=2*2 by decide,pow_mul,sq_eq_one_iff] at heq
    rcases heq with eq|eq
    · rw [pow_mul,eq,one_pow] at hz
      exact ZMod.neg_one_ne_one hz.symm
    · have hzero : (5:ZMod p)=0 := by
        calc (5:ZMod p)=z^2+1 := by norm_num [z]
             _ = 0 := by rw [eq,neg_add_cancel]
      have hdp : p∣5 := (ZMod.natCast_eq_zero_iff 5 p).mp (by simpa using hzero)
      exact h5 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hdp)
  have hro := (Nat.dvd_prime hr).mp (orderOf_dvd_of_pow_eq_one power)
  have hdvr : r∣orderOf z := (hro.resolve_left honer) ▸ orderOf_pow_dvd 4
  have cop := hr.coprime_iff_not_dvd.mpr (show ¬r∣4 by intro h; have := Nat.le_of_dvd (by decide : 0<4) h; omega)
  exact Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one (by rwa [pow_mul]))
    (cop.symm.mul_dvd_of_dvd_of_dvd hfour hdvr)

/-- Both Sophie Germain factors yield a different nonbasic prime. -/
theorem primitive_pair {r : ℕ} (hr : r.Prime) (h7 : 7≤r) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣2^(2*r)+1 ∧ q∣2^(2*r)+1 ∧
      orderOf (2 : ZMod p)=4*r ∧ orderOf (2 : ZMod q)=4*r := by
  obtain ⟨k,hk⟩ := hr.odd_of_ne_two (by omega)
  let x := 2^k
  have hk3 : 3≤k := by omega
  have hx : 8≤x := Nat.pow_le_pow_right (by decide : 0<2) hk3
  let y := x-1
  have hxy : x=y+1 := by dsimp [y]; omega
  let A := (y+1)^2+y^2
  let B := (y+1)^2+(y+2)^2
  have fac : 2^(2*r)+1=A*B := by
    rw [show 2*r=k*4+2 by omega,pow_add,pow_mul]
    change x^4*2^2+1=A*B
    rw [hxy]
    dsimp [A,B]; ring
  have a5 : 5<A := by dsimp [A]; nlinarith only [hx,hxy]
  have b5 : 5<B := by dsimp [B]; nlinarith only [hx,hxy]
  have ad : A∣2^(2*r)+1 := fac ▸ dvd_mul_right _ _
  have bd : B∣2^(2*r)+1 := fac ▸ dvd_mul_left _ _
  obtain ⟨p,hp,hpa,hp5⟩ := nonfive_factor a5 (fun d => no25 hr h7 (d.trans ad))
  obtain ⟨q,hq,hqb,hq5⟩ := nonfive_factor b5 (fun d => no25 hr h7 (d.trans bd))
  have diff : B=A+2^(k+2) := by
    rw [pow_add]
    change B=A+x*2^2
    rw [hxy]; dsimp [A,B]; ring
  have distinct : p≠q := by
    rintro rfl
    rw [diff] at hqb
    have hpow := (Nat.dvd_add_right hpa).mp hqb
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hpow)
    subst p
    have even : 2∣2^(2*r) := dvd_pow_self _ (by omega)
    exact (by decide : ¬2∣1) ((Nat.dvd_add_right even).mp (hpa.trans ad))
  exact ⟨p,q,hp,hq,distinct,hpa.trans ad,hqb.trans bd,exact_order hp hr h7 hp5 (hpa.trans ad),
    exact_order hq hr h7 hq5 (hqb.trans bd)⟩

private theorem residue_product {u : ℕ} (hu : u ≠ 0)
    (h : ∀ p, p.Prime → p∣u → p%8=1) : u%8=1 := by
  revert hu h
  induction u using induction_on_primes with
  | zero => simp
  | one => intro _ _; rfl
  | prime_mul p a hp ih =>
    intro hn h
    have ha := ih (right_ne_zero_of_mul hn) (fun q hq hd => h q hq (hd.trans (dvd_mul_left _ _)))
    have hp1 := h p hp (dvd_mul_right _ _)
    rw [Nat.mul_mod,hp1,ha]

theorem order_divides {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (h7 : 7≤r)
    (h5 : p≠5) (hd : p∣2^(2*r)+1) : 4*r∣p-1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hp2 : ¬p∣2 := by
    intro h
    have heq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
    subst p
    exact (by decide : ¬2∣1) ((Nat.dvd_add_right (dvd_pow_self 2 (by omega : 2*r≠0))).mp hd)
  have hz : (2 : ZMod p)≠0 := fun h => hp2 ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h))
  rw [←exact_order hp hr h7 h5 hd]
  exact ZMod.orderOf_dvd_card_sub_one hz

/-- Dividing the binary seed by its unique factor of 5 gives a number
congruent to 5 modulo 8, which needs a second prime of that class. -/
theorem colored_root {r : ℕ} (hr : r.Prime) (h7 : 7≤r) :
    ∃ p : ℕ, p.Prime ∧ p≠5 ∧ p∣2^(2*r)+1 ∧ p%8=5 := by
  have hf : 5∣2^(2*r)+1 := by
    rw [pow_mul]
    simpa using Odd.nat_add_dvd_pow_add_pow 4 1 (hr.odd_of_ne_two (by omega))
  obtain ⟨u,hu⟩ := hf
  have h8 : 8∣2^(2*r) := pow_dvd_pow 2 (by omega : 3≤2*r)
  have hm : (5*u)%8=1 := by rw [←hu,Nat.add_mod,Nat.mod_eq_zero_of_dvd h8]
  have h5u : ¬5∣u := fun h => no25 hr h7 (hu ▸ Nat.mul_dvd_mul_left 5 h)
  by_contra! H
  have hu1 : u%8=1 := residue_product (by intro h; simp [h] at hm) (by
    intro p hp hd
    have hp5 : p≠5 := fun eq => h5u (eq ▸ hd)
    have hpc : p∣2^(2*r)+1 := hu ▸ hd.trans (dvd_mul_left _ _)
    have hm4 : 4∣p-1 := (dvd_mul_right 4 r).trans (order_divides hp hr h7 hp5 hpc)
    have hn5 := H p hp hp5 hpc
    have hpos := hp.two_le
    omega)
  rw [Nat.mul_mod,hu1] at hm
  contradiction

/-- The two distinct order-4r roots can be chosen so that one is 5 modulo 8. -/
theorem pair_with_color {r : ℕ} (hr : r.Prime) (h7 : 7≤r) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣2^(2*r)+1 ∧ q∣2^(2*r)+1 ∧
      p%8=5 ∧ orderOf (2 : ZMod p)=4*r ∧ orderOf (2 : ZMod q)=4*r := by
  obtain ⟨p,hp,hp5,hpd,hp8⟩ := colored_root hr h7
  have hpord := exact_order hp hr h7 hp5 hpd
  obtain ⟨q,q',hq,hq',hne,hd,hd',ho,ho'⟩ := primitive_pair hr h7
  by_cases heq : p=q
  · subst q
    exact ⟨p,q',hp,hq',hne,hpd,hd',hp8,hpord,ho'⟩
  · exact ⟨p,q,hp,hq,heq,hpd,hd,hp8,hpord,ho⟩

end FivePrimitivePair
