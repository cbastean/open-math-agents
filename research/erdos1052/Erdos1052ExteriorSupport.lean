import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3
import Mathlib

/-! Necessary conditions in the 1783 branch of Erdős problem 1052.
The eight fixed odd primes come from the branch of @RubberDuckDebug316 (PR 41552).
We count further odd primes of exponent one and constrain the prime powers supplying 19, 991 and 1783. -/

/- Unique large suppliers of 19, 991 and 1783 in the thick family of PR 41552.
We use the accepted unitary product identity and its ancestor's lower bound
on repeated primes. Distinct terminals may draw on the same odd power. -/
namespace Terminal12

def terminals : Finset ℕ := {19,991,1783}
def core : Finset ℕ := {3,5,7,19,31,223,991,1783}

private theorem data :
    ∀ x ∈ terminals, x.Prime ∧ 2<x ∧ x<2100 ∧ x%4=3 ∧ ∀ p∈core, ¬x∣p+1 := by
  decide +kernel

def comp (n q : ℕ) := q^(n.factorization q)+1

private theorem balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏q∈n.primeFactors,comp n q)=2*n := by
  simpa only [comp, Nat.add_comm 1] using
    OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn

private theorem no_square {n x : ℕ} (hn : n≠0) (hx : x.Prime)
    (he : n.factorization x=1) : ¬x^2∣n := by
  intro h
  have := (hx.pow_dvd_iff_le_factorization hn).mp h
  omega

theorem supplier_unique {n x p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hx : x.Prime) (h2 : x≠2) (he : n.factorization x=1)
    (hp : p∈n.primeFactors) (hq : q∈n.primeFactors)
    (dp : x∣comp n p) (dq : x∣comp n q) : p=q := by
  by_contra ne
  have sub : ({p,q}:Finset ℕ) ⊆ n.primeFactors := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl <;> assumption
  have d := Finset.prod_dvd_prod_of_subset _ _ (comp n) sub
  rw [Finset.prod_insert (by simpa using ne),Finset.prod_singleton,balance hn] at d
  have dd : x^2∣2*n := by simpa only [sq] using (Nat.mul_dvd_mul dp dq).trans d
  have cp := ((Nat.coprime_primes hx Nat.prime_two).mpr h2).pow_left 2
  exact no_square hn.2.ne' hx he (cp.dvd_of_dvd_mul_left dd)

theorem no_component_square {n x q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hx : x.Prime) (h2 : x≠2) (he : n.factorization x=1) (hq : q∈n.primeFactors) :
    ¬x^2∣comp n q := by
  intro h
  have d := h.trans (Finset.dvd_prod_of_mem (comp n) hq)
  rw [balance hn] at d
  exact no_square hn.2.ne' hx he
    ((((Nat.coprime_primes hx Nat.prime_two).mpr h2).pow_left 2).dvd_of_dvd_mul_left d)

private theorem exponent_and_nonresidue {x q e : ℕ} (hx : x.Prime)
    (h4 : x%4=3) (hd : x∣q^e+1) :
    Odd e ∧ ¬∃ z : ZMod x,z^2=(q:ZMod x) := by
  let _ : Fact x.Prime := ⟨hx⟩
  have notSquare : ¬∃z : ZMod x,z^2=(-1) := fun h => by
    obtain ⟨z,hz⟩ := h
    exact ZMod.exists_sq_eq_neg_one_iff.mp (show IsSquare (-1:ZMod x) from
      ⟨z,by simpa only [sq] using hz.symm⟩) h4
  have hz := (ZMod.natCast_eq_zero_iff _ x).mpr hd
  push_cast at hz
  have heq : (q:ZMod x)^e = -1 := eq_neg_of_add_eq_zero_left hz
  constructor
  · apply Nat.not_even_iff_odd.mp
    rintro ⟨k,hk⟩
    apply notSquare
    refine ⟨(q:ZMod x)^k,?_⟩
    rw [←pow_mul,show k*2=e by omega,heq]
  · rintro ⟨z,hzq⟩
    apply notSquare
    refine ⟨z^e,?_⟩
    rw [←pow_mul,Nat.mul_comm, pow_mul,hzq,heq]

private theorem three_dvd_succ {j:ℕ} (h0 : j%3≠0) (h1 : j%3≠1) : 3∣j+1 := by omega

/-- Each terminal has exactly one supplying component. Its source is a new
large prime congruent to one modulo three, its exponent is odd, and the
source is a quadratic nonresidue modulo the terminal. -/
theorem terminal_suppliers {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hsize : ∀z∈S,128≤z ∧ S.card+3≤z)
    (hadm : (∏z∈S,(((z:ℚ)+1)/((z:ℚ)-2-S.card)))≤2101/2097)
    (ha : 4∣padicValNat 2 n) (d3 : 3∣n) (d5 : 5∣n)
    (d19 : 19∣n) (d991 : 991∣n) (d1783 : 1783∣n)
    (small : ∀q:ℕ,q.Prime → q∣n → q<1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783) :
    ∀x∈terminals, ∃q∈n.primeFactors, 1899≤q ∧ q%3=1 ∧ Odd (n.factorization q) ∧
      (¬∃z : ZMod x,z^2=(q:ZMod x)) ∧ x∣q^(n.factorization q)+1 ∧
      ¬x^2∣q^(n.factorization q)+1 ∧
      ∀t∈n.primeFactors,x∣t^(n.factorization t)+1 → t=q := by
  classical
  have floor := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100
    (fun z hz => ⟨((hS z).mp hz).1,(hsize z hz).1,(hsize z hz).2⟩) hadm
  have simple {p : ℕ} (pr : p.Prime) (p2 : p≠2) (dp : p∣n) (lt : p<2100) :
      n.factorization p=1 := by
    have pos := pr.factorization_pos_of_dvd hn.2.ne' dp
    by_contra! h
    have mem := (hS p).mpr ⟨pr,p2,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr
      (by omega : 2≤n.factorization p)⟩
    have := floor p mem
    omega
  have f3 := simple Nat.prime_three (by decide) d3 (by decide)
  have f5 := simple (by decide : Nat.Prime 5) (by decide) d5 (by decide)
  have m5 := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 5),d5,hn.2.ne'⟩
  have only3 {q} (hq : q∈n.primeFactors) (h : 3∣comp n q) : q=5 :=
    supplier_unique hn Nat.prime_three (by decide) f3 hq m5 h (by simp [comp,f5])
  intro x hx
  obtain ⟨xp,xg,xlt,x4,exclude⟩ := data x hx
  have dx : x∣n := by
    simp only [terminals,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  have fx := simple xp (Nat.ne_of_gt xg) dx xlt
  have dvdprod : x∣∏q∈n.primeFactors,comp n q := by
    rw [balance hn]
    exact dvd_mul_of_dvd_right dx 2
  obtain ⟨q,hq,div⟩ := (xp.prime.dvd_finsetProd_iff _).mp dvdprod
  have qp := Nat.prime_of_mem_primeFactors hq
  have qd := Nat.dvd_of_mem_primeFactors hq
  obtain ⟨odd,nonresidue⟩ := exponent_and_nonresidue xp x4 div
  have q2 : q≠2 := by
    intro eq
    have heven : Even (n.factorization 2) := by
      rw [Nat.factorization_def n Nat.prime_two,even_iff_two_dvd]
      exact (by decide : 2∣4).trans ha
    exact Nat.not_even_iff_odd.mpr (eq ▸ odd) heven
  have large : 1899≤q := by
    by_contra! lb
    have cases := (small q qp qd lb).resolve_left q2
    have qc : q∈core := by simpa only [core,Finset.mem_insert,Finset.mem_singleton] using cases
    have ex := exclude q qc
    exact ex (by simpa [comp,simple qp q2 qd (lt_trans lb (by decide))] using div)
  have q3 : q%3=1 := by
    have nz : q%3≠0 := fun h => by
      have qq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp (Nat.dvd_of_mod_eq_zero h)
      exact (by decide : ¬1899≤3) (by simpa only [←qq] using large)
    by_contra! h
    have dq : 3∣q+1 := three_dvd_succ nz h
    have dp : q+1 ∣ comp n q := by simpa [comp] using odd.nat_add_dvd_pow_add_pow (x:=q) (y:=1)
    have qq := only3 hq (dq.trans dp)
    exact (by decide : ¬1899≤5) (qq ▸ large)
  exact ⟨q,hq,large,q3,odd,nonresidue,div,no_component_square hn xp (Nat.ne_of_gt xg) fx hq,
    fun t ht hd => supplier_unique hn xp (Nat.ne_of_gt xg) fx ht hq hd div⟩

end Terminal12

/- Short Lucas primality certificates for the terminal examples. -/
namespace Terminal12Primes

/-- Binary exponentiation with primitive recursion on the number of exponent bits. -/
def powLoop (b m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, e =>
    let v := powLoop b m fuel (e / 2)
    let s := v*v % m
    if e%2 = 0 then s else s*b % m

theorem powLoop_spec (b m f e : ℕ) (h : e < 2^f) :
    powLoop b m f e = b^e % m := by
  induction f generalizing e with
  | zero =>
    have : e = 0 := by simpa using h
    simp [this,powLoop]
  | succ f ih =>
    have hl : e/2 < 2^f := by rw [pow_succ] at h; omega
    simp only [powLoop,ih _ hl,Nat.mod_mul_mod,Nat.mul_mod_mod]
    split <;> rename_i hh
    · have he : e = e/2+e/2 := by omega
      conv_rhs => rw [he,pow_add]
    · have he : e = (e/2+e/2)+1 := by omega
      conv_rhs => rw [he,pow_succ,pow_add]

def powMod (b e m : ℕ) : ℕ := powLoop b m (e.log2 + 1) e

theorem powMod_spec (b e m : ℕ) : powMod b e m = b^e % m :=
  powLoop_spec _ _ _ _ Nat.lt_log2_self


private theorem cast_powMod {n : ℕ} [NeZero n] (g e : ℕ) :
    (g : ZMod n)^e = ((powMod g e n : ℕ) : ZMod n) := by
  rw [powMod_spec]
  simp

private theorem lucas {n : ℕ} [NeZero n] (g : ℕ) (f : List ℕ)
    (prod : f.prod = n-1) (ps : ∀q∈f,q.Prime)
    (base : powMod g (n-1) n=1) (all : ∀q∈f,powMod g ((n-1)/q) n ≠ 1)
    (n1 : 1<n) : n.Prime := by
  let _ : Fact (1<n) := ⟨n1⟩
  apply lucas_primality n (g : ZMod n)
  · rw [cast_powMod,base,Nat.cast_one]
  · intro q qp dq
    rw [←prod] at dq
    obtain ⟨t,ht,dt⟩ := (Prime.dvd_prod_iff qp.prime).mp dq
    have qt := (Nat.prime_dvd_prime_iff_eq qp (ps t ht)).mp dt
    subst t
    rw [cast_powMod]
    intro h
    have ne := all q ht
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast,ZMod.val_one] at hv
    have lt : powMod g ((n-1)/q) n < n := by
      rw [powMod_spec]
      exact Nat.mod_lt _ (by omega)
    rw [Nat.mod_eq_of_lt lt] at hv
    exact ne hv

theorem prime1321 : Nat.Prime 1321 := by
  apply lucas 13 [2,2,2,3,5,11] (by decide)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide

theorem prime2089 : Nat.Prime 2089 := by
  apply lucas 7 [2,2,2,3,3,29] (by decide)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide

theorem prime4903 : Nat.Prime 4903 := by
  apply lucas 3 [2,3,19,43] (by decide)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide

theorem prime7927 : Nat.Prime 7927 := by
  apply lucas 3 [2,3,1321] (by decide)
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · decide +kernel
    · decide +kernel
    · exact prime1321
  · decide +kernel
  · decide +kernel
  · decide

theorem prime12547 : Nat.Prime 12547 := by
  apply lucas 2 [2,3,3,17,41] (by decide)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide

theorem prime37657 : Nat.Prime 37657 := by
  apply lucas 5 [2,2,2,3,3,523] (by decide)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide

theorem prime117673 : Nat.Prime 117673 := by
  apply lucas 5 [2,2,2,3,4903] (by decide)
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime4903
  · decide +kernel
  · decide +kernel
  · decide

theorem prime131941 : Nat.Prime 131941 := by
  apply lucas 2 [2,2,3,3,5,733] (by decide)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide

theorem prime273457 : Nat.Prime 273457 := by
  apply lucas 10 [2,2,2,2,3,3,3,3,211] (by decide)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide

theorem prime677539 : Nat.Prime 677539 := by
  apply lucas 2 [2,3,3,3,12547] (by decide)
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime12547
  · decide +kernel
  · decide +kernel
  · decide

theorem prime12611353 : Nat.Prime 12611353 := by
  apply lucas 5 [2,2,2,3,13,83,487] (by decide)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide

theorem prime45940777 : Nat.Prime 45940777 := by
  apply lucas 5 [2,2,2,3,7,273457] (by decide)
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime273457
  · decide +kernel
  · decide +kernel
  · decide

theorem prime671442139 : Nat.Prime 671442139 := by
  apply lucas 3 [2,3,3,317,117673] (by decide)
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime117673
  · decide +kernel
  · decide +kernel
  · decide

end Terminal12Primes

/- Sharp floors for a simple source shared by a given subset of the three
terminals. The first coordinate is the product of the terminals in that subset. -/
namespace Terminal12Floors

def floors : Finset (ℕ × ℕ) :=
  {(19,2089),(991,7927),(1783,131941),(19*991,37657),
    (19*1783,677539),(991*1783,45940777),(19*991*1783,671442139)}

private theorem supports :
    ∀v∈floors,0<v.1 := by decide

private def witnesses : List ℕ := [2,5,7,11,13,17,19,43,47,59,103,109,151,263,397,467]

private theorem below :
    ∀v∈floors, ∀k∈List.range ((v.2+1)/v.1+1),
      let q:=v.1*k-1
      1899≤q → q<v.2 → q%3=1 → ∃d∈witnesses,1<d ∧ d<q ∧ q%d=0 := by
  decide +kernel

/-- These floors apply whenever the indicated product divides q+1. -/
theorem lower {M limit q : ℕ} (table : (M,limit)∈floors) (hp : q.Prime)
    (large : 1899≤q) (h3 : q%3=1) (joint : M∣q+1) : limit≤q := by
  obtain ⟨k,h⟩ := joint
  by_contra! lb
  have hm : 0<M := supports _ table
  have hk : k≤(limit+1)/M := (Nat.le_div_iff_mul_le hm).mpr (by
    rw [mul_comm]
    omega)
  have cut := below _ table k (List.mem_range.mpr (show k<(limit+1)/M+1 by omega))
  dsimp at cut
  have eq : M*k-1=q := by omega
  rw [eq] at cut
  obtain ⟨d,_,d1,dq,modEq⟩ := cut large lb h3
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero modEq) with h1|h1 <;> omega

/-- Every displayed floor is attained in the elementary prime/congruence
problem. This makes no unitary-perfection assertion about an integer n. -/
theorem attained {M limit : ℕ} (table : (M,limit)∈floors) :
    limit.Prime ∧ 1899≤limit ∧ limit%3=1 ∧ M∣limit+1 := by
  have basic : ∀v∈floors, 1899≤v.2 ∧ v.2%3=1 ∧ v.1∣v.2+1 := by decide
  refine ⟨?_,basic _ table⟩
  simp only [floors,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at table
  rcases table with h|h|h|h|h|h|h
  · rw [h.2]; exact Terminal12Primes.prime2089
  · rw [h.2]; exact Terminal12Primes.prime7927
  · rw [h.2]; exact Terminal12Primes.prime131941
  · rw [h.2]; exact Terminal12Primes.prime37657
  · rw [h.2]; exact Terminal12Primes.prime677539
  · rw [h.2]; exact Terminal12Primes.prime45940777
  · rw [h.2]; exact Terminal12Primes.prime671442139

end Terminal12Floors

/- A common cubic source for all three terminals. -/
namespace Terminal12

/-- All three terminal loads are arithmetically compatible with one repeated
prime of exponent three, even when none divides that prime's successor. -/
theorem shared_cube :
    (12611353:ℕ).Prime ∧ (12611353:ℕ)%3=1 ∧
    ∀x∈terminals, x∣12611353^3+1 ∧ ¬x^2∣12611353^3+1 ∧ ¬x∣12611353+1 := by
  constructor
  · exact Terminal12Primes.prime12611353
  · decide +kernel

end Terminal12

/- If every odd divisor of the prime's successor is supported on 19, 991 and
1783, the four prime exponents lie in a box of only 208 elements. -/
namespace ExteriorTable

def good (q w : ℕ) : Prop := q=2887 ∨ (1<w ∧ w<q ∧ w∣q) ∨
    (w.Prime ∧ 2<w ∧ w≠19 ∧ w≠991 ∧ w≠1783 ∧ w∣q+1 ∧ 2*w≤q+1)

private theorem box : ∀ (a : Fin 13) (b : Fin 4) (c d : Fin 2),
    let m := 2^a.val * 19^b.val * 991^c.val * 1783^d.val
    1899 < m → m ≤ 7927 → m = 2888 ∨ 2 ∣ m-1 ∨ 3 ∣ m-1 ∨ 5 ∣ m-1 ∨
      7 ∣ m-1 ∨ 11 ∣ m-1 ∨ 23 ∣ m-1 := by
  decide +kernel

private theorem smooth {m : ℕ} (hl : 1899 < m) (hu : m ≤ 7927) (hp : (m-1).Prime)
    (hs : m.primeFactors ⊆ ({2,19,991,1783} : Finset ℕ)) : m = 2888 := by
  have hpos : 0 < m := by omega
  have exponent {p i : ℕ} (h : 7927 < p^i) : m.factorization p < i := by
    by_contra! hn
    have hpp : 0 < p := by
      by_contra! hz
      have he : p = 0 := by omega
      rcases i with _ | i <;> simp [he] at h
    have low := Nat.pow_le_pow_right hpp hn
    have high := Nat.ordProj_le p hpos.ne'
    omega
  have factor : (∏ p ∈ m.primeFactors,p^m.factorization p) = m := by
    simpa only [Finsupp.prod,Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hpos.ne'
  have heq := Finset.prod_subset (f := fun p => p^m.factorization p) hs (by
    intro p _ hn
    rw [← Nat.support_factorization,Finsupp.mem_support_iff,not_ne_iff] at hn
    simp [hn])
  rw [factor] at heq
  have hprod : 2^m.factorization 2 * 19^m.factorization 19 *
      991^m.factorization 991 * 1783^m.factorization 1783 = m := by
    simpa [mul_assoc] using heq.symm
  have h := box ⟨m.factorization 2,exponent (p:=2) (i:=13) (by decide)⟩
    ⟨m.factorization 19,exponent (p:=19) (i:=4) (by decide)⟩
    ⟨m.factorization 991,exponent (p:=991) (i:=2) (by decide)⟩
    ⟨m.factorization 1783,exponent (p:=1783) (i:=2) (by decide)⟩
  dsimp only at h
  rw [hprod] at h
  have small {p : ℕ} (h1 : 1 < p) (h2 : p ≤ 23) (hd : p ∣ m-1) : False := by
    rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
  rcases h hl hu with h | h | h | h | h | h | h
  · exact h
  all_goals exact (small (by decide) (by decide) h).elim

theorem complete : ∀ q : ℕ, 1899 ≤ q → q < 7927 → ∃ w : ℕ, good q w := by
  intro q hlo hhi
  by_cases hqp : q.Prime
  swap
  · obtain ⟨w,hd,hl,hu⟩ := (Nat.not_prime_iff_exists_dvd_lt (by omega)).mp hqp
    exact ⟨w,Or.inr (Or.inl ⟨by omega,hu,hd⟩)⟩
  by_cases hs : (q+1).primeFactors ⊆ ({2,19,991,1783} : Finset ℕ)
  · have h := smooth (m:=q+1) (by omega) (by omega) (by simpa only [Nat.add_sub_cancel] using hqp) hs
    exact ⟨1,Or.inl (by omega)⟩
  obtain ⟨w,hw,hnot⟩ := Finset.not_subset.mp hs
  have hp := Nat.prime_of_mem_primeFactors hw
  have hd := Nat.dvd_of_mem_primeFactors hw
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hnot
  have ho := hqp.odd_of_ne_two (by omega)
  obtain ⟨k,hk⟩ := ho
  have he : q+1 = 2*(k+1) := by omega
  have hcop := (Nat.coprime_primes hp Nat.prime_two).mpr hnot.1
  have wd : w ∣ k+1 := hcop.dvd_of_dvd_mul_left (he ▸ hd)
  have period := Nat.le_of_dvd (Nat.succ_pos k) wd
  exact ⟨w,Or.inr (Or.inr ⟨hp,by have := hp.two_le; omega,hnot.2.1,hnot.2.2.1,
    hnot.2.2.2,hd,by omega⟩)⟩

end ExteriorTable

/- The multiplicative contribution required from the simple odd primes
outside the eight listed in the 1783 branch. Uses the public admissible-core
and squared-prime estimates from the ancestor reductions. -/
namespace Exterior1052
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

def core : Finset ℕ := {3,5,7,19,31,223,991,1783}
def extras (n : ℕ) := n.primeFactors.filter (fun p => p≠2 ∧ p∉core ∧ n.factorization p=1)
def ratio (p : ℕ) : ℚ := 1+1/(p:ℚ)

private theorem ratio_id {a K J : ℕ} {P : Finset ℕ} (h : ∀ p∈P, p.Prime ∧ p≠2)
    (hK : K≠0) (bal : (2^a+1)*J*(∏p∈P,(p+1)) = 2^(a+1)*K*(∏p∈P,p)) :
    (1+1/(2:ℚ)^a)*((J:ℚ)/K)*(∏p∈P,ratio p) = 2 := by
  have H := congrArg (fun v : ℕ => (v:ℚ)) bal
  push_cast at H
  have ne : (∏p∈P,(p:ℚ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => by exact_mod_cast (h p hp).1.ne_zero
  have hk : (K:ℚ)≠0 := by exact_mod_cast hK
  have rp : (∏p∈P,ratio p) = (∏p∈P,((p:ℚ)+1))/(∏p∈P,(p:ℚ)) := by
    rw [←Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have nz : (p:ℚ)≠0 := by exact_mod_cast (h p hp).1.ne_zero
    unfold ratio
    field_simp
  rw [rp]
  rw [pow_succ] at H
  field_simp
  linarith only [H]

theorem exterior_budget {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2∣n)
    (adm : ∀p∈S,128≤p ∧ S.card+3≤p)
    (bound : ∏z∈S,(((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097)
    (ha : 48 ≤ padicValNat 2 n) :
    2 ≤ ((1+1/(2:ℚ)^48)*(1+1/(2097*2100))*(67108864/33572107)) *
      ∏ p ∈ extras n, ratio p := by
  have good : ∀ z∈S,z.Prime ∧ 128≤z ∧ S.card+3≤z := fun z hz => ⟨((hS z).mp hz).1,adm z hz⟩
  have h2 : 2∣n := Nat.dvd_of_factorization_pos (by
    rw [Nat.factorization_def n Nat.prime_two]; omega)
  obtain ⟨K,J,P,pr,hK,_,hJ,bal,mem⟩ := setup7 hn hS h2
  have kn : K≠0 := by
    intro h
    exact ((hS 2).mp (hK 2 Nat.prime_two (by simp [h]))).2.1 rfl
  have iden := ratio_id pr kn bal
  have two : (1+1/(2:ℚ)^(padicValNat 2 n)) ≤ 1+1/(2:ℚ)^48 := by
    gcongr
    norm_num
  have rep := hJ.trans (kk_bound (Finset.Subset.refl S) (adm_ge_2100 good bound) (adm_hY good bound))
  have simpP : ∀p∈n.primeFactors, p≠2 → (p∉S ↔ n.factorization p=1) := by
    intro p hp hp2
    have pp := Nat.prime_of_mem_primeFactors hp
    have v := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    rw [hS p]
    simp only [pp,true_and,pp.pow_dvd_iff_le_factorization hn.2.ne']
    omega
  have out : P \ core = extras n := by
    ext p
    rw [Finset.mem_sdiff,mem,extras,Finset.mem_filter]
    constructor
    · rintro ⟨⟨pp,h2,hd,hs⟩,hc⟩
      have pm := Nat.mem_primeFactors.mpr ⟨pp,hd,hn.2.ne'⟩
      exact ⟨pm,h2,hc,(simpP p pm h2).mp hs⟩
    · rintro ⟨pm,h2,hc,hv⟩
      exact ⟨⟨Nat.prime_of_mem_primeFactors pm,h2,Nat.dvd_of_mem_primeFactors pm,(simpP p pm h2).mpr hv⟩,hc⟩
  have one (p:ℕ) : 1 ≤ ratio p := by unfold ratio; exact le_add_of_nonneg_right (by positivity)
  have split : (P \ core) ∪ (P ∩ core) = P := by ext; simp; tauto
  have dis : Disjoint (P \ core) (P ∩ core) := Finset.disjoint_left.mpr fun p h1 h2 =>
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have fac := Finset.prod_union (f:=ratio) dis
  rw [split,out] at fac
  have small := Finset.prod_le_prod_of_subset_of_one_le (f:=ratio)
    (show P ∩ core ⊆ core from Finset.inter_subset_right) (fun p _ => (one p).trans' zero_le_one) (fun p _ _ => one p)
  have exactRatio : ∏p∈core,ratio p = 67108864/33572107 := by decide +kernel
  rw [exactRatio] at small
  have positive := Finset.prod_nonneg (s:=extras n) (f:=ratio) (fun p _ => (one p).trans' zero_le_one)
  rw [fac] at iden
  calc
    2 = _ := iden.symm
    _ ≤ (1+1/(2:ℚ)^48)*(1+1/(2097*2100))*((∏p∈extras n,ratio p)*(67108864/33572107)) := by
      gcongr
      exact mul_nonneg positive (Finset.prod_nonneg (fun p _ => (one p).trans' zero_le_one))
    _ = _ := by ring

theorem count_from_floor {n d B : ℕ} (floor : ∀p∈extras n,d≤p) (hd : 0<d)
    (budget : 2 ≤ ((1+1/(2:ℚ)^48)*(1+1/(2097*2100))*(67108864/33572107)) *
      ∏p∈extras n,ratio p)
    (close : ((1+1/(2:ℚ)^48)*(1+1/(2097*2100))*(67108864/33572107)) * (1+1/(d:ℚ))^B < 2) :
    B < (extras n).card := by
  by_contra! hc
  have rd : (0:ℚ)<d := by exact_mod_cast hd
  have up : (∏p∈extras n,ratio p) ≤ (1+1/(d:ℚ))^B := by
    calc
      _ ≤ ∏ _p∈extras n,(1+1/(d:ℚ)) := by
        apply Finset.prod_le_prod (fun p _ => by unfold ratio; positivity)
        intro p hp
        exact add_le_add_right (one_div_le_one_div_of_le rd (by exact_mod_cast floor p hp)) 1
      _ = (1+1/(d:ℚ))^(extras n).card := Finset.prod_const _
      _ ≤ _ := pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hc
  exact (not_lt_of_ge (budget.trans (mul_le_mul_of_nonneg_left up (by norm_num)))) close

set_option maxRecDepth 4096 in
theorem two_more {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2∣n)
    (adm : ∀p∈S,128≤p ∧ S.card+3≤p)
    (bound : ∏z∈S,(((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097)
    (ha : 48 ≤ padicValNat 2 n)
    (small : ∀p,p.Prime → p∣n → p<1899 → p=2 ∨ p∈core) : 2 ≤ (extras n).card := by
  apply count_from_floor (d:=1901) _ (by decide) (exterior_budget hn hS adm bound ha)
    (by norm_num)
  intro p hp
  obtain ⟨mem,h2,hc,_⟩ := Finset.mem_filter.mp hp
  have pr := Nat.prime_of_mem_primeFactors mem
  have low : 1899≤p := by
    by_contra! hl
    exact (small p pr (Nat.dvd_of_mem_primeFactors mem) hl).elim h2 hc
  have h1 : p≠1899 := fun h => (show ¬Nat.Prime 1899 by norm_num) (h ▸ pr)
  have h2' : p≠1900 := fun h => (show ¬Nat.Prime 1900 by norm_num) (h ▸ pr)
  omega

end Exterior1052

/- The least additional simple prime forces either a repeated prime below
half of its successor or an explicit lower bound of 7927. The resulting
abundance comparison forces additional simple primes in the 1783 family. -/
namespace Exterior1052

/-- The five small primes whose unique supply has already been used. -/
def used : Finset ℕ := {3,5,7,31,223}

set_option maxRecDepth 16000 in
private theorem known : (∀x∈core,x.Prime ∧ x≠2 ∧ x<2100) ∧
    (∀x∈core,x≠19 → x≠991 → x≠1783 → x∈used) ∧
    (∀x∈used,∃p∈core,x∣p+1) := by decide +kernel

theorem least_or_repeated {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (floor : ∀p∈S,2100≤p) (mandatory : ∀p∈core,p∣n)
    (small : ∀p,p.Prime → p∣n → p<1899 → p=2 ∨ p∈core)
    {q : ℕ} (hq : q∈extras n) (least : ∀p∈extras n,q≤p) :
    7927≤q ∨ ∃p∈S,p∣q+1 ∧ 2*p≤q+1 := by
  obtain ⟨qm,q2,qc,qe⟩ := Finset.mem_filter.mp hq
  have qp := Nat.prime_of_mem_primeFactors qm
  have qlo : 1899≤q := by
    by_contra! h
    exact (small q qp (Nat.dvd_of_mem_primeFactors qm) h).elim q2 qc
  have coremem {x} (h : x∈core) : x∈n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨(known.1 x h).1,mandatory x h,hn.2.ne'⟩
  have simple {p} (pm : p∈n.primeFactors) (p2 : p≠2) (ps : p∉S) : n.factorization p=1 := by
    have pp := Nat.prime_of_mem_primeFactors pm
    have v := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors pm)
    by_contra h
    exact ps ((hS p).mpr ⟨pp,p2,(pp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  have core_one {p} (pm : p∈core) : n.factorization p=1 := by
    obtain ⟨_,p2,plt⟩ := known.1 p pm
    exact simple (coremem pm) p2 (fun h => (not_lt_of_ge (floor p h)) plt)
  have eq : Terminal12.comp n q=q+1 := by simp [Terminal12.comp,qe]
  by_cases big : 7927≤q
  · exact Or.inl big
  obtain ⟨w,hit⟩ := ExteriorTable.complete q qlo (by omega)
  rcases hit with h | ⟨hg,hl,hd⟩ | ⟨pr,wgt,h19,h991,h1783,div,ww⟩
  · have mem : 19∈core := by decide
    have squares := Terminal12.no_component_square hn (known.1 19 mem).1
      (known.1 19 mem).2.1 (core_one mem) qm
    rw [eq,h] at squares
    exact (squares (by decide)).elim
  · rcases (Nat.dvd_prime qp).mp hd with a|a <;> omega
  · have sup : w∣Terminal12.comp n q := eq ▸ div
    have bal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
    have dd : Terminal12.comp n q∣2*n := by
      rw [←bal]
      simpa only [Terminal12.comp,Nat.add_comm] using
        (Finset.dvd_prod_of_mem (fun p : ℕ => 1+p^n.factorization p) qm)
    have wd := (pr.dvd_mul.mp (sup.trans dd)).resolve_left (fun hd =>
      (show w≠2 by omega) ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp hd))
    have wm := Nat.mem_primeFactors.mpr ⟨pr,wd,hn.2.ne'⟩
    have notcore : w∉core := by
      intro wc
      obtain ⟨s,sc,ws⟩ := known.2.2 w (known.2.1 w wc h19 h991 h1783)
      have dup := Terminal12.supplier_unique hn pr (by omega) (core_one wc) qm (coremem sc)
        sup (by simpa [Terminal12.comp,core_one sc] using ws)
      exact qc (dup ▸ sc)
    by_cases ws : w∈S
    · exact Or.inr ⟨w,ws,div,ww⟩
    · have we : w∈extras n := Finset.mem_filter.mpr ⟨wm,by omega,notcore,simple wm (by omega) ws⟩
      have := least w we
      omega

theorem exterior_floor {n b : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (floor : ∀p∈S,2100≤p) (lower : ∀p∈S,b≤p) (mandatory : ∀p∈core,p∣n)
    (small : ∀p,p.Prime → p∣n → p<1899 → p=2 ∨ p∈core) :
    ∀q∈extras n,min 7927 (2*b-1) ≤ q := by
  intro p hp
  have non : (extras n).Nonempty := ⟨p,hp⟩
  let q := (extras n).min' non
  have least : ∀y∈extras n,q≤y := fun y hy => (extras n).min'_le y hy
  obtain h | ⟨x,hx,_,h⟩ := least_or_repeated hn hS floor mandatory small ((extras n).min'_mem non) least
  · exact (min_le_left _ _).trans (h.trans (least p hp))
  · have := lower x hx
    exact (min_le_right _ _).trans (by have := least p hp; omega)

theorem admissible_size {S : Finset ℕ} (adm : ∀p∈S,128≤p ∧ S.card+3≤p)
    (bound : ∏z∈S,(((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097) :
    ∀p∈S,6299+2101*S.card ≤ 4*p := by
  let f := fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-2-(S.card:ℚ))
  have pos {x} (hx : x∈S) : 0 < (x:ℚ)-2-(S.card:ℚ) := by
    have hw : (S.card:ℚ)+3≤x := by exact_mod_cast (adm x hx).2
    linarith
  have one {x} (hx : x∈S) : 1≤f x := by
    dsimp [f]
    rw [le_div_iff₀ (pos hx)]
    linarith [show (0:ℚ)≤S.card by positivity]
  intro p hp
  have sr := Finset.prod_le_prod_of_subset_of_one_le (f:=f) (Finset.singleton_subset_iff.mpr hp)
    (fun y hy => by obtain rfl := Finset.mem_singleton.mp hy; exact (one hp).trans' zero_le_one)
    (fun y hy _ => one hy)
  rw [Finset.prod_singleton] at sr
  have lim := sr.trans bound
  change ((p:ℚ)+1)/((p:ℚ)-2-(S.card:ℚ)) ≤ 2101/2097 at lim
  rw [div_le_iff₀ (pos hp)] at lim
  exact_mod_cast (show (6299:ℚ)+2101*S.card ≤ 4*p by linarith)

theorem count_forced {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (adm : ∀p∈S,128≤p ∧ S.card+3≤p)
    (bound : ∏z∈S,(((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097)
    (ha : 48 ≤ padicValNat 2 n) (mandatory : ∀p∈core,p∣n)
    (small : ∀p,p.Prime → p∣n → p<1899 → p=2 ∨ p∈core) :
    3≤(extras n).card ∧ (3≤S.card → 4≤(extras n).card) ∧ (5≤S.card → 5≤(extras n).card) := by
  have good := fun p (h:p∈S) => And.intro ((hS p).mp h).1 (adm p h)
  have f := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100 good bound
  have bud := exterior_budget hn hS adm bound ha
  have size := admissible_size adm bound
  have lower (b : ℕ) (h : ∀p∈S,b≤p) := exterior_floor hn hS f h mandatory small
  constructor
  · exact count_from_floor (d:=4199) (lower 2100 f) (by decide) bud (by norm_num)
  constructor
  · intro hc
    exact count_from_floor (d:=6301) (lower 3151 (fun p hp => by have := size p hp; omega))
      (by decide) bud (by norm_num)
  · intro hc
    exact count_from_floor (d:=7927) (lower 4201 (fun p hp => by have := size p hp; omega))
      (by decide) bud (by norm_num)

end Exterior1052

#print axioms Terminal12.terminal_suppliers
#print axioms Terminal12.supplier_unique
#print axioms Terminal12.no_component_square
#print axioms Terminal12.shared_cube
#print axioms Terminal12Floors.lower
#print axioms Terminal12Floors.attained
#print axioms Exterior1052.exterior_budget
#print axioms Exterior1052.least_or_repeated
#print axioms Exterior1052.exterior_floor
#print axioms Exterior1052.count_forced
