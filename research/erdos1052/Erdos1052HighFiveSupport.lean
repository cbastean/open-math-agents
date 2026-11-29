import Mathlib
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1

/-!
Necessary conditions for an odd binary exponent and high repeated exponent at five.
The three concluding theorems establish eight additional simple prime divisors,
new lower bounds for the binary and quinary exponents, and compositeness of
Wagstaff quotients for divisors of the binary exponent.

This file uses the path inequality and unitary balance from the first imported
project reduction, and the single repeated-prime decomposition from the second.
The high-exponent step comes from upstream reduction PR 69113.
The uniform upper bound asked by that step remains open.
-/

/- For the unique repeated prime 5, every remaining path either starts at a
2,5-smooth successor or uses a distinct known simple prime. The weights may
be chosen pointwise, so a finite computation can improve the geometric bound. -/
namespace UnitaryForest
open Nat Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_child two_mul_le path_bound B_step one_add_le_B)

def Smooth (q : ℕ) : Prop := ∃ i j : ℕ, 0 < i ∧ q+1 = 2^i * 5^j

private theorem smooth_of_prime_support {q : ℕ} (hq : q.Prime) (h2 : q≠2)
    (support : ∀ r, r.Prime → r≠2 → r ∣ q+1 → r=5) : Smooth q := by
  have qt : q+1 ≠ 0 := by omega
  let d := ordCompl[2] (q+1)
  have dpos : d≠0 := (Nat.ordCompl_pos 2 qt).ne'
  have power : d=5^d.primeFactorsList.length := Nat.eq_prime_pow_of_unique_prime_dvd dpos (by
    intro r pr rd
    apply support r pr _ (rd.trans (Nat.ordCompl_dvd _ _))
    rintro rfl
    exact Nat.not_dvd_ordCompl Nat.prime_two qt rd)
  have divides : 2 ∣ q+1 := by
    obtain ⟨u,hu⟩ := hq.odd_of_ne_two h2
    exact ⟨u+1,by omega⟩
  refine ⟨(q+1).factorization 2,d.primeFactorsList.length,
    Nat.prime_two.factorization_pos_of_dvd qt divides,?_⟩
  rw [←power]
  exact (Nat.ordProj_mul_ordCompl_eq_self (q+1) 2).symm

/-- Only roots with a 2,5-smooth successor appear in the second product.
The first product charges each known supplier at most once. -/
theorem forest_mass {P K U : Finset ℕ} {β W : ℕ → ℚ}
    (hp : ∀ p∈P, p.Prime ∧ p≠2)
    (closure : ∀ r, r.Prime → r≠2 → r≠5 → ∀ p∈P, r∣p+1 → r∈P)
    (unique : ∀ r, r.Prime → r≠2 → r≠5 → ∀ p∈P, ∀ t∈P, r∣p+1 → r∣t+1 → p=t)
    (base : ∀ q∈P\K, 1+1/(q:ℚ) ≤ β q)
    (edge : ∀ q∈P\K, ∀ r∈P\K, r≠5 → r∣q+1 → (1+1/(r:ℚ))*β q ≤ β r)
    (slot : ∀ q∈P\K, ∀ r∈K, r.Prime → r≠2 → r≠5 → r∣q+1 → r∈U ∧ β q ≤ W r)
    (one : ∀ r∈U, 1 ≤ W r) :
    ∃ F : Finset ℕ, F ⊆ P\K ∧ (∀ q∈F, Smooth q) ∧
      (∏ q ∈ P\K, (1+1/(q:ℚ))) ≤ (∏ r∈U,W r)*(∏ q∈F,β q) := by
  classical
  let Q := P\K
  obtain ⟨g,hg⟩ := exists_child ({5} : Finset ℕ)
  have inP {q : ℕ} (h : q∈Q) := (mem_sdiff.mp h).1
  have gp {q : ℕ} (qm : q∈Q) (hne : g q≠1) :
      (g q).Prime ∧ g q≠2 ∧ g q≠5 ∧ g q∈P := by
    obtain ⟨pr,n2,n5⟩ := (hg q).2.2.1 hne
    have z : g q≠5 := fun e => n5 (mem_singleton.mpr e)
    exact ⟨pr,n2,z,closure _ pr n2 z q (inP qm) (hg q).1⟩
  have nonone {q : ℕ} (qm : g q∈Q) : g q≠1 := (hp _ (inP qm)).1.ne_one
  have inj {q t : ℕ} (qm : q∈Q) (tm : t∈Q) (hne : g q≠1) (eq : g q=g t) : q=t := by
    obtain ⟨pr,n2,n5,_⟩ := gp qm hne
    exact unique _ pr n2 n5 _ (inP qm) _ (inP tm) (hg q).1 (eq ▸ (hg t).1)
  have path := path_bound g β Q.card Q rfl (fun q h => (hp q (inP h)).1.pos)
    (fun q h gm => by
      obtain ⟨pr,n2,_,_⟩ := gp h (nonone gm)
      have bound := two_mul_le pr n2 (hp q (inP h)).1 (hp q (inP h)).2 (hg q).1
      have := pr.two_le
      omega)
    (fun q h t k gm eq => inj h k (nonone gm) eq) base
    (fun q h gm => edge q h (g q) gm (gp h (nonone gm)).2.2.1 (hg q).1)
  let R := Q.filter (fun q => g q∉Q)
  let A := R.filter (fun q => g q≠1)
  let F := R.filter (fun q => ¬g q≠1)
  have Aq {q : ℕ} (h : q∈A) : q∈Q := (mem_filter.mp (mem_filter.mp h).1).1
  have Fq {q : ℕ} (h : q∈F) : q∈Q := (mem_filter.mp (mem_filter.mp h).1).1
  have cost {q : ℕ} (h : q∈A) : g q∈U ∧ β q≤W (g q) := by
    obtain ⟨pr,n2,n5,rp⟩ := gp (Aq h) (mem_filter.mp h).2
    have rk : g q∈K := by
      by_contra outside
      exact (mem_filter.mp (mem_filter.mp h).1).2 (mem_sdiff.mpr ⟨rp,outside⟩)
    exact slot q (Aq h) (g q) rk pr n2 n5 (hg q).1
  have injA : Set.InjOn g (A : Set ℕ) :=
    fun _ h _ k e => inj (Aq h) (Aq k) (mem_filter.mp h).2 e
  have included : A.image g ⊆ U := by
    intro r rm
    obtain ⟨q,qm,rfl⟩ := mem_image.mp rm
    exact (cost qm).1
  have prices : (∏ q∈A,β q) ≤ ∏ r∈U,W r := calc
    _ ≤ ∏ q∈A,W (g q) := prod_le_prod (fun q h => (by
      have b := base q (Aq h)
      have z : (0:ℚ) ≤ 1/(q:ℚ) := by positivity
      linarith)) (fun q h => (cost h).2)
    _ = ∏ r ∈ A.image g,W r := (prod_image (fun _ h _ k e => injA h k e)).symm
    _ ≤ _ := prod_le_prod_of_subset_of_one_le included
      (fun r rm => (by linarith [one r (included rm)])) (fun r rm _ => one r rm)
  refine ⟨F, (fun _ => Fq), ?_, ?_⟩
  · intro q qm
    have eq : g q=1 := not_not.mp (mem_filter.mp qm).2
    exact smooth_of_prime_support (hp _ (inP (Fq qm))).1 (hp _ (inP (Fq qm))).2
      (fun r pr n2 dr => mem_singleton.mp ((hg q).2.1 eq r pr n2 dr))
  · have split : (∏ q∈A,β q)*(∏ q∈F,β q) = ∏ q∈R,β q := prod_filter_mul_prod_filter_not ..
    change _ ≤ (∏ r∈U,W r)*(∏ q∈F,β q)
    refine path.trans (split ▸ ?_)
    apply mul_le_mul_of_nonneg_right prices
    exact prod_nonneg (fun q h => by
      have b := base q (Fq h)
      have z : (0:ℚ) ≤ 1/(q:ℚ) := by positivity
      linarith)

end UnitaryForest

/- Convert an additive budget on the smooth-root excess into a multiplicative
tail bound, with either the elementary geometric or a refined finite potential. -/
namespace UnitaryForest
open Finset Nat
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_step one_add_le_B two_mul_le)

def envelope (q : ℕ) : ℚ := ((q:ℚ)+1)/((q:ℚ)-1)

theorem prod_le_inverse {ι : Type*} (S : Finset ι) (f : ι → ℚ)
    (hf : ∀ i∈S, 1≤f i) {z : ℚ} (budget : (∑ i∈S,(f i-1)) ≤ z) (small : z<1) :
    (∏ i∈S,f i) ≤ 1/(1-z) := by
  classical
  have main (T : Finset ι) (lo : ∀ i∈T, 1≤f i) (room : (∑ i∈T,(f i-1)) < 1) :
      (∏ i∈T,f i)*(1-∑ i∈T,(f i-1)) ≤ 1 := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      have fa := lo a (mem_insert_self ..)
      have rest : ∀ i∈T, 1≤f i := fun i hi => lo i (mem_insert_of_mem hi)
      have sumpos : 0 ≤ ∑ i∈T,(f i-1) := sum_nonneg (fun i hi => by linarith [rest i hi])
      have prodpos : 0 ≤ ∏ i∈T,f i := prod_nonneg (fun i hi => by linarith [rest i hi])
      rw [sum_insert ha] at room
      rw [prod_insert ha,sum_insert ha]
      have one_step : f a*(1-(f a-1+∑ i∈T,(f i-1))) ≤ 1-∑ i∈T,(f i-1) := by
        nlinarith [sq_nonneg (f a-1), mul_nonneg (sub_nonneg.mpr fa) sumpos]
      calc
        _ = (∏ i∈T,f i)*(f a*(1-(f a-1+∑ i∈T,(f i-1)))) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left one_step prodpos).trans (ih rest (by linarith))
  apply (le_div_iff₀ (sub_pos.mpr small)).mpr
  have pp : 0 ≤ ∏ i∈S,f i := prod_nonneg (fun i hi => by linarith [hf i hi])
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left budget 1) pp).trans (main S hf (budget.trans_lt small))

theorem forest_from_budget {P K U : Finset ℕ} {β W : ℕ → ℚ} {z : ℚ}
    (hp : ∀ p∈P, p.Prime ∧ p≠2)
    (closure : ∀ r, r.Prime → r≠2 → r≠5 → ∀ p∈P, r∣p+1 → r∈P)
    (unique : ∀ r, r.Prime → r≠2 → r≠5 → ∀ p∈P, ∀ t∈P, r∣p+1 → r∣t+1 → p=t)
    (base : ∀ q∈P\K, 1+1/(q:ℚ) ≤ β q)
    (edge : ∀ q∈P\K, ∀ r∈P\K, r≠5 → r∣q+1 → (1+1/(r:ℚ))*β q ≤ β r)
    (slot : ∀ q∈P\K, ∀ r∈K, r.Prime → r≠2 → r≠5 → r∣q+1 → r∈U ∧ β q ≤ W r)
    (one : ∀ r∈U, 1 ≤ W r)
    (budget : ∀ F⊆P\K, (∀ q∈F,Smooth q) → (∑ q∈F,(β q-1)) ≤ z) (small : z<1) :
    (∏ q ∈ P\K,(1+1/(q:ℚ))) ≤ (∏ r∈U,W r)*(1/(1-z)) := by
  obtain ⟨F,sub,smooth,est⟩ := forest_mass hp closure unique base edge slot one
  apply est.trans
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun r rm => by linarith [one r rm])
  apply prod_le_inverse _ _ _ (budget F sub smooth) small
  intro q qm
  have pos : (0:ℚ)≤1/(q:ℚ) := by positivity
  linarith [base q (sub qm)]

theorem geometric_from_budget {P K U : Finset ℕ} {W : ℕ → ℚ} {z : ℚ}
    (hp : ∀ p∈P, p.Prime ∧ p≠2)
    (closure : ∀ r, r.Prime → r≠2 → r≠5 → ∀ p∈P, r∣p+1 → r∈P)
    (unique : ∀ r, r.Prime → r≠2 → r≠5 → ∀ p∈P, ∀ t∈P, r∣p+1 → r∣t+1 → p=t)
    (slot : ∀ q∈P\K, ∀ r∈K, r.Prime → r≠2 → r≠5 → r∣q+1 → r∈U ∧ envelope q ≤ W r)
    (one : ∀ r∈U, 1 ≤ W r)
    (budget : ∀ F⊆P\K, (∀ q∈F,Smooth q) → (∑ q∈F,(envelope q-1)) ≤ z) (small : z<1) :
    (∏ q ∈ P\K,(1+1/(q:ℚ))) ≤ (∏ r∈U,W r)*(1/(1-z)) := by
  apply forest_from_budget hp closure unique _ _ slot one budget small
  · intro q qm
    exact one_add_le_B (hp q (mem_sdiff.mp qm).1).1.two_le
  · intro q qm r rm _ rd
    have rprime := hp r (mem_sdiff.mp rm).1
    have qprime := hp q (mem_sdiff.mp qm).1
    exact B_step rprime.1.two_le (two_mul_le rprime.1 rprime.2 qprime.1 qprime.2 rd)

end UnitaryForest

/- The hypotheses of the large-exponent repeated-five branch as a finite
family of simple primes, with the three suppliers still available at its root. -/
namespace UnitaryForest
open Finset Nat
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

def baseline : Finset ℕ := {3,7,13,19,31,79,157,313}
def initialSlots : Finset ℕ := {13,19,31}
def simple (n : ℕ) : Finset ℕ :=
  (n.primeFactors.erase 2).filter (fun p => p∉({5} : Finset ℕ))
def factor (q : ℕ) : ℚ := 1+1/(q:ℚ)

structure Branch (a e : ℕ) (P : Finset ℕ) : Prop where
  primes : ∀ p∈P, p.Prime ∧ p≠2
  noFive : 5∉P
  forced : baseline ⊆ P
  closure : ∀ r, r.Prime → r≠2 → r≠5 → ∀ p∈P, r∣p+1 → r∈P
  unique : ∀ r, r.Prime → r≠2 → r≠5 → ∀ p∈P, ∀ t∈P, r∣p+1 → r∣t+1 → p=t
  squarefreeShift : ∀ r, r.Prime → r≠2 → r≠5 → ∀ p∈P, ¬r*r∣p+1
  noThree : ∀ p∈P, ¬3∣p+1
  no313 : ∀ p∈P, ¬313∣p+1
  balance : (1+1/(2:ℚ)^a)*(1+1/(5:ℚ)^e)*(∏ p∈P,factor p)=2

/-- The rational form of the unitary divisor identity, for variable exponents. -/
private theorem ratio_balance {a e : ℕ} {P : Finset ℕ}
    (hp : ∀ p∈P, p.Prime ∧ p≠2)
    (h : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p)) :
    (1+1/(2:ℚ)^a)*(1+1/(5:ℚ)^e)*(∏ p∈P,factor p)=2 := by
  have pd : (0:ℚ)<∏ p∈P,(p:ℚ) := prod_pos fun p pm => by exact_mod_cast (hp p pm).1.pos
  have eq := congrArg (Nat.cast : ℕ → ℚ) h
  push_cast at eq
  rw [pow_succ] at eq
  have ratio : (∏ p∈P,factor p) = (∏ p∈P,((p:ℚ)+1))/(∏ p∈P,(p:ℚ)) := by
    rw [←prod_div_distrib]
    refine prod_congr rfl (fun p pm => ?_)
    have nz : (p:ℚ)≠0 := by exact_mod_cast (hp p pm).1.ne_zero
    unfold factor
    field_simp
  rw [ratio]
  field_simp
  linarith

theorem branch_of_unitary {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (no3 : ∀ p∈n.primeFactors, p≠2 → p≠5 → ¬3∣p+1)
    (fixed : baseline ⊆ n.primeFactors)
    (no313 : ∀ p∈n.primeFactors, p≠2 → p≠5 → ¬313∣p+1) :
    Branch (padicValNat 2 n) (n.factorization 5) (simple n) := by
  obtain ⟨h5,hs⟩ := simple_of_unique_repeated hn.2.ne' rep
  obtain ⟨pr,eq⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨by decide,h5,hn.2.ne'⟩) (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at eq
  have den : ∀ r : ℕ, r.Prime → r∣5^n.factorization 5 → r∈({5}:Finset ℕ) := by
    intro r rp rd
    exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq rp (by decide)).mp (rp.dvd_of_dvd_pow rd))
  obtain ⟨shift,_,un,_,_,sq,_,_⟩ := facts pr den eq
  have n5 {r : ℕ} (hr : r≠5) : r∉({5} : Finset ℕ) := fun h => hr (mem_singleton.mp h)
  have underlying {p : ℕ} (pm : p∈simple n) : p∈n.primeFactors ∧ p≠2 ∧ p≠5 := by
    obtain ⟨left,right⟩ := mem_filter.mp pm
    exact ⟨mem_of_mem_erase left,ne_of_mem_erase left,fun h => right (mem_singleton.mpr h)⟩
  refine ⟨pr, fun pm => (underlying pm).2.2 rfl, ?_,
    (fun r rp h2 h5 => shift r rp h2 (n5 h5)), (fun r rp h2 h5 => un r rp h2 (n5 h5)),
    (fun r rp h2 h5 => sq r rp h2 (n5 h5)), ?_, ?_, ratio_balance pr eq⟩
  · intro p pm
    have both : ∀ q∈baseline, q≠2 ∧ q≠5 := by decide
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨(both p pm).1,fixed pm⟩, n5 (both p pm).2⟩
  · intro p pm
    obtain ⟨h,h2,h5⟩ := underlying pm
    exact no3 p h h2 h5
  · intro p pm
    obtain ⟨h,h2,h5⟩ := underlying pm
    exact no313 p h h2 h5

theorem Branch.extra_mod {a e : ℕ} {P : Finset ℕ} (h : Branch a e P)
    {q : ℕ} (qm : q∈P\baseline) : q%3=1 := by
  obtain ⟨mem,out⟩ := mem_sdiff.mp qm
  have prime := (h.primes q mem).1
  have n3 : q≠3 := fun eq => out (eq ▸ (by decide : 3∈baseline))
  have rem0 : ¬3∣q := fun hd => n3 ((Nat.prime_dvd_prime_iff_eq (by decide) prime).mp hd).symm
  have rem2 := h.noThree q mem
  omega

theorem Branch.extra_min {a e : ℕ} {P : Finset ℕ} (h : Branch a e P)
    {q : ℕ} (qm : q∈P\baseline) : 37≤q := by
  by_contra! small
  have table : ∀ p∈range 37, p.Prime → p%3=1 → p∈baseline := by decide +kernel
  exact (mem_sdiff.mp qm).2 (table q (mem_range.mpr small) (h.primes q (mem_sdiff.mp qm).1).1
    (h.extra_mod qm))

/-- A used simple supplier cannot divide the shift of any additional prime. -/
theorem Branch.available {a e : ℕ} {P K : Finset ℕ} (h : Branch a e P) (known : K⊆P)
    {q r : ℕ} (qm : q∈P\K) (rp : r.Prime) (r2 : r≠2) (r5 : r≠5) (hd : r∣q+1) :
    r≠3 ∧ r≠313 ∧ ∀ t∈K, ¬r∣t+1 := by
  obtain ⟨mem,out⟩ := mem_sdiff.mp qm
  refine ⟨fun eq => h.noThree q mem (eq ▸ hd),fun eq => h.no313 q mem (eq ▸ hd),?_⟩
  intro t tm td
  exact out ((h.unique r rp r2 r5 q mem t (known tm) hd td) ▸ tm)

theorem Branch.initial_slot {a e : ℕ} {P : Finset ℕ} (h : Branch a e P)
    {q r : ℕ} (qm : q∈P\baseline) (rm : r∈baseline) (hd : r∣q+1) : r∈initialSlots := by
  have ps := h.primes r (h.forced rm)
  have keep := h.available h.forced qm ps.1 ps.2 (fun eq => h.noFive (eq ▸ h.forced rm)) hd
  have table : ∀ t∈baseline, t≠3 → t≠313 → (∀ p∈baseline, ¬t∣p+1) → t∈initialSlots := by
    decide +kernel
  exact table r rm keep.1 keep.2.1 keep.2.2

theorem Branch.residual_balance {a e : ℕ} {P : Finset ℕ} (h : Branch a e P) :
    (1+1/(2:ℚ)^a)*(1+1/(5:ℚ)^e)*(∏ p∈baseline,factor p)*(∏ q∈P\baseline,factor q)=2 := by
  have eq := h.balance
  rw [←prod_sdiff (f:=factor) h.forced] at eq
  convert eq using 1
  ring

/-- All possible children of a remaining supplier lie on the progression
`2*r*(3*t+1)-1`. This also holds at the three initial known suppliers. -/
theorem Branch.child_progression {a e : ℕ} {P : Finset ℕ} (h : Branch a e P)
    {q r : ℕ} (qm : q∈P\baseline) (rm : r∈P) (rmod : r%3=1) (hd : r∣q+1) :
    ∃ t : ℕ, q+1=2*r*(3*t+1) := by
  have pr := h.primes r rm
  have pq := h.primes q (mem_sdiff.mp qm).1
  have odd := pq.1.odd_of_ne_two pq.2
  have two : 2∣q+1 := by obtain ⟨k,hk⟩ := odd; exact ⟨k+1,by omega⟩
  obtain ⟨k,hk⟩ := ((Nat.coprime_primes Nat.prime_two pr.1).mpr pr.2.symm).mul_dvd_of_dvd_of_dvd two hd
  have modq := h.extra_mod qm
  have twice : ((2*r)*k)%3=2 := by omega
  rw [Nat.mul_mod, Nat.mul_mod 2 r, rmod] at twice
  change (2*(k%3))%3=2 at twice
  have ek : k=3*(k/3)+1 := by omega
  exact ⟨k/3,congrArg (fun t => 2*r*t) ek ▸ hk⟩

/-- The exact forest estimate on an actual branch with only its initial
three slots. The finite weight inequalities depend only on extra membership. -/
theorem Branch.root_mass {a e : ℕ} {P : Finset ℕ} (h : Branch a e P)
    {β W : ℕ → ℚ} (base : ∀ q∈P\baseline, factor q ≤ β q)
    (edge : ∀ q∈P\baseline, ∀ r∈P\baseline, r∣q+1 → factor r*β q ≤ β r)
    (slot : ∀ q∈P\baseline, ∀ r∈initialSlots, r∣q+1 → β q ≤ W r)
    (one : ∀ r∈initialSlots, 1≤W r) :
    ∃ F : Finset ℕ, F⊆P\baseline ∧ (∀ q∈F, Smooth q) ∧
      (∏ q∈P\baseline,factor q) ≤ (∏ r∈initialSlots,W r)*(∏ q∈F,β q) := by
  apply forest_mass h.primes h.closure h.unique base (fun q hq r hr _ => edge q hq r hr) _ one
  intro q qm r rm _ _ _ hd
  have keep := h.initial_slot qm rm hd
  exact ⟨keep,slot q qm r keep hd⟩

/-- The gap test for any certified upper bound on the extra simple factors. -/
theorem Branch.exclude_of_upper {a e : ℕ} {P : Finset ℕ} (h : Branch a e P)
    (ha : 79≤a) (he : 41≤e) {upper : ℚ} (estimate : (∏ q∈P\baseline,factor q)≤upper)
    (gap : (1+1/(2:ℚ)^79)*(1+1/(5:ℚ)^41)*(∏ p∈baseline,factor p)*upper<2) : False := by
  have binary : 1+1/(2:ℚ)^a ≤ 1+1/(2:ℚ)^79 :=
    add_le_add_right (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) ha)) 1
  have quinary : 1+1/(5:ℚ)^e ≤ 1+1/(5:ℚ)^41 :=
    add_le_add_right (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) he)) 1
  have nonneg (T : Finset ℕ) : 0≤∏ q∈T,factor q := prod_nonneg (fun q _ => by
    unfold factor
    positivity)
  have seeds := mul_le_mul binary quinary (by positivity) (by positivity)
  have total := mul_le_mul (mul_le_mul_of_nonneg_right seeds (nonneg baseline)) estimate
    (nonneg (P\baseline)) (mul_nonneg (by positivity) (nonneg baseline))
  rw [h.residual_balance] at total
  exact (not_le_of_gt gap) total

end UnitaryForest

/- Reciprocal sums over finite sets of roots whose successors are 2,5-smooth. -/

namespace SmoothTail

private def dyad (n : ℕ) : ℚ := (1 / 2 : ℚ) ^ n

private def fifth (n : ℕ) : ℚ := (1 / 5 : ℚ) ^ n

private theorem dyadic_sum (I : Finset ℕ) :
    ∀ m, (∀ i ∈ I, m ≤ i) → ∑ i ∈ I, dyad i ≤ 2 * dyad m := by
  refine Finset.induction_on_min I ?_ ?_
  · intro m _
    simp only [Finset.sum_empty, dyad]
    positivity
  · intro a s hmin ih m hm
    have ha : a ∉ s := fun h => (lt_irrefl a) (hmin a h)
    have htail : (∑ i ∈ s, dyad i) ≤ 2 * dyad (a + 1) :=
      ih (a + 1) (fun i hi => hmin i hi)
    have hmono : dyad a ≤ dyad m :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (hm a (Finset.mem_insert_self ..))
    rw [Finset.sum_insert ha]
    calc
      dyad a + ∑ i ∈ s, dyad i ≤ dyad a + 2 * dyad (a + 1) := by linarith only [htail]
      _ = 2 * dyad a := by simp only [dyad, pow_succ]; ring
      _ ≤ _ := by linarith

private theorem reciprocal {q i j : ℕ} (h : q + 1 = 2 ^ i * 5 ^ j) :
    1 / ((q : ℚ) + 1) = dyad i * fifth j := by
  have he : (q : ℚ) + 1 = (2 : ℚ) ^ i * (5 : ℚ) ^ j := by exact_mod_cast h
  rw [he]
  simp [dyad, fifth, one_div, mul_comm]

private theorem row_bound (S : Finset ℕ) (i : ℕ → ℕ) (k m : ℕ)
    (hs : ∀ q ∈ S, q + 1 = 2 ^ i q * 5 ^ k) (hm : ∀ q ∈ S, m ≤ i q) :
    ∑ q ∈ S, 1 / ((q : ℚ) + 1) ≤ 2 * dyad m * fifth k := by
  have hi : Set.InjOn i (S : Set ℕ) := by
    intro p hp q hq h
    have hp' := hs p hp
    rw [h] at hp'
    exact Nat.add_right_cancel (hp'.trans (hs q hq).symm)
  have hsum := dyadic_sum (S.image i) m (by
    intro e he
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp he
    exact hm q hq)
  rw [Finset.sum_image (fun _ hp _ hq he => hi hp hq he)] at hsum
  calc
    _ = ∑ q ∈ S, dyad (i q) * fifth k :=
      Finset.sum_congr rfl (fun q hq => reciprocal (hs q hq))
    _ = (∑ q ∈ S, dyad (i q)) * fifth k := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hsum (by unfold fifth; positivity)

/-- A finite tail bound. The elements of the set need not be prime. -/
theorem tail_bound (b : ℕ) (hb : 3 ≤ b) (F : Finset ℕ)
    (large : ∀ q ∈ F, 2 ^ b < q)
    (smooth : ∀ q ∈ F, ∃ i j : ℕ, 1 ≤ i ∧ q + 1 = 2 ^ i * 5 ^ j) :
    ∑ q ∈ F, (2 : ℚ) / ((q : ℚ) - 1) ≤ (8 * ((b : ℚ) + 1) + 4) / (2 : ℚ) ^ b := by
  classical
  have hchoices : ∀ q : ℕ, ∃ i j : ℕ, q ∈ F → 1 ≤ i ∧ q + 1 = 2 ^ i * 5 ^ j := by
    intro q
    by_cases h : q ∈ F
    · obtain ⟨i, j, h1, h2⟩ := smooth q h
      exact ⟨i, j, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, 0, fun hq => (h hq).elim⟩
  choose i j spec using hchoices
  let J := F.image j
  let S := fun k => F.filter (fun q => j q = k)
  let row := fun k => ∑ q ∈ S k, 1 / ((q : ℚ) + 1)
  have rep (k : ℕ) (q : ℕ) (hq : q ∈ S k) : q + 1 = 2 ^ i q * 5 ^ k := by
    obtain ⟨hF, he⟩ := Finset.mem_filter.mp hq
    simpa only [← he] using (spec q hF).2
  have low (k : ℕ) (hk : k ∈ J) : row k ≤ 2 * dyad b := by
    obtain ⟨w, hw, hkw⟩ := Finset.mem_image.mp hk
    have hwS : w ∈ S k := Finset.mem_filter.mpr ⟨hw, hkw⟩
    let E := (S k).image i
    have hE : E.Nonempty := ⟨i w, Finset.mem_image_of_mem i hwS⟩
    let m := E.min' hE
    obtain ⟨p, hp, he⟩ := Finset.mem_image.mp (E.min'_mem hE)
    have hmin (q : ℕ) (hq : q ∈ S k) : m ≤ i q :=
      Finset.min'_le E (i q) (Finset.mem_image_of_mem i hq)
    have hrow := row_bound (S k) i k m (rep k) hmin
    have hm : dyad m * fifth k ≤ dyad b := by
      change i p = m at he
      rw [← he, ← reciprocal (rep k p hp), dyad, one_div_pow]
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast (show 2 ^ b ≤ p + 1 by have := large p (Finset.mem_filter.mp hp).1; omega)
    change (∑ q ∈ S k, 1 / ((q : ℚ) + 1)) ≤ _
    linarith
  have high (k : ℕ) : row k ≤ dyad k := by
    have hrow := row_bound (S k) i k 1 (rep k) (fun q hq => (spec q (Finset.mem_filter.mp hq).1).1)
    have hhalf : 2 * dyad 1 = 1 := by norm_num [dyad]
    rw [hhalf, one_mul] at hrow
    exact hrow.trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (1 / 5 : ℚ) ≤ 1 / 2) k)
  let L := J.filter (fun k => k ≤ b)
  let H := J.filter (fun k => ¬ k ≤ b)
  have hcard : L.card ≤ b + 1 := by
    calc
      L.card ≤ (Finset.range (b + 1)).card := Finset.card_le_card (by
        intro k hk
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2))
      _ = _ := Finset.card_range _
  have hL : ∑ k ∈ L, row k ≤ ((b : ℚ) + 1) * (2 * dyad b) := by
    calc
      _ ≤ ∑ _k ∈ L, 2 * dyad b :=
        Finset.sum_le_sum (fun k hk => low k (Finset.mem_filter.mp hk).1)
      _ = (L.card : ℚ) * (2 * dyad b) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by unfold dyad; positivity)
  have hH : ∑ k ∈ H, row k ≤ dyad b := by
    calc
      _ ≤ ∑ k ∈ H, dyad k := Finset.sum_le_sum (fun k _ => high k)
      _ ≤ 2 * dyad (b + 1) := dyadic_sum H _ (by
        intro k hk
        have := (Finset.mem_filter.mp hk).2
        omega)
      _ = _ := by simp only [dyad, pow_succ]; ring
  have hfib : ∑ k ∈ J, row k = ∑ q ∈ F, 1 / ((q : ℚ) + 1) :=
    Finset.sum_fiberwise_of_maps_to (fun q hq => Finset.mem_image_of_mem j hq) _
  have htotal : ∑ q ∈ F, 1 / ((q : ℚ) + 1) ≤ ((b : ℚ) + 1) * (2 * dyad b) + dyad b := by
    rw [← hfib, ← Finset.sum_filter_add_sum_filter_not J (fun k => k ≤ b) row]
    exact add_le_add hL hH
  have hq (q : ℕ) (hqF : q ∈ F) : (2 : ℚ) / ((q : ℚ) - 1) ≤ 4 * (1 / ((q : ℚ) + 1)) := by
    have hb8 : 8 ≤ (2 : ℕ) ^ b := Nat.pow_le_pow_right (by decide : 0 < 2) hb
    have hq3 : (3 : ℚ) ≤ q := by exact_mod_cast (show 3 ≤ q by have := large q hqF; omega)
    rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  calc
    _ ≤ ∑ q ∈ F, 4 * (1 / ((q : ℚ) + 1)) := Finset.sum_le_sum hq
    _ = 4 * ∑ q ∈ F, 1 / ((q : ℚ) + 1) := (Finset.mul_sum ..).symm
    _ ≤ 4 * (((b : ℚ) + 1) * (2 * dyad b) + dyad b) := by linarith
    _ = _ := by simp only [dyad, one_div_pow]; ring


end SmoothTail

/- Bounds on a path of simple primes can be checked using finitely many multiples of a supplier. -/

namespace OddFivePotential
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_anti B_step one_add_le_B two_mul_le)

def known : Finset ℕ := {3,7,13,19,31,79,157,313}
def B (p : ℕ) : ℚ := ((p : ℚ)+1)/((p : ℚ)-1)
def Good (absent q : ℕ) : Prop := 37 ≤ q ∧ q%6=1 ∧ q∉known ∧ q≠absent ∧ q.Prime
instance (absent q : ℕ) : Decidable (Good absent q) := by unfold Good; infer_instance

/-- Check all small multiples of a supplier. Beyond the checked range the
geometric ceiling decreases monotonically. -/
theorem slotCheck {absent r N q : ℕ} {β : ℕ → ℚ} {w : ℚ}
    (hi : ∀ n, 2 ≤ n → β n ≤ B n)
    (tab : ∀ k ∈ Finset.range N, Good absent (r*k-1) → β (r*k-1) ≤ w)
    (positive : 2 ≤ r*N-1) (last : B (r*N-1) ≤ w)
    (good : Good absent q) (div : r ∣ q+1) : β q ≤ w := by
  obtain ⟨k,hk⟩ := div
  have eq : q=r*k-1 := by omega
  by_cases small : k<N
  · rw [eq] at good ⊢
    exact tab k (Finset.mem_range.mpr small) good
  · have larger := Nat.mul_le_mul_left r (show N ≤ k by omega)
    have start : r*N-1 ≤ q := by omega
    exact (hi q (by omega)).trans ((B_anti positive start).trans last)

/-- A small proper divisor gives a cheap certificate that an over-budget
multiple cannot be one of the unknown primes. -/
theorem sievedSlot {absent r N q : ℕ} {β : ℕ → ℚ} {w : ℚ} (D : Finset ℕ)
    (hi : ∀ n, 2 ≤ n → β n ≤ B n)
    (tab : ∀ k ∈ Finset.range N, let p := r*k-1
      37 ≤ p → p%6=1 → p∉known → p≠absent → β p ≤ w ∨ ∃ d ∈ D, 1<d ∧ d<p ∧ d∣p)
    (positive : 2 ≤ r*N-1) (last : B (r*N-1) ≤ w)
    (good : Good absent q) (div : r ∣ q+1) : β q ≤ w := by
  refine slotCheck hi ?_ positive last good div
  intro k hk g
  rcases tab k hk g.1 g.2.1 g.2.2.1 g.2.2.2.1 with bound | ⟨d,_,lo,lt,hd⟩
  · exact bound
  · rcases (Nat.dvd_prime g.2.2.2.2).mp hd with eq|eq <;> omega

end OddFivePotential

/- A short divisor sieve for every possible 2,5-smooth root up to a million. -/

namespace OddFivePotential
open Finset

def allRoots : Finset ℕ :=
  {127,199,499,1249,1279,1999,4999,5119,8191,12799,20479,31249,49999,51199,79999,81919,
    131071,199999,524287,799999}

private def divisors : Finset ℕ := {7,11,17,19,23,29,31,79,191}

private theorem sieve : ∀ i : Fin 21, ∀ j : Fin 9,
    let q := 2^(i:ℕ)*5^(j:ℕ)-1
    0 < (i:ℕ) → q ≤ 1048576 → 37 ≤ q → q%6=1 → q∉known →
    q∈allRoots ∨ ∃ d∈divisors, 1<d ∧ d<q ∧ d∣q := by decide +kernel

theorem smooth_candidates {k i j : ℕ} (hi : i∈range 21) (hj : j∈range 9)
    (g : Good k (2^i*5^j-1)) (le : 2^i*5^j-1 ≤ 1048576) (pos : 0 < i) :
    2^i*5^j-1 ∈ allRoots.erase k := by
  apply mem_erase.mpr
  refine ⟨g.2.2.2.1, ?_⟩
  rcases sieve ⟨i,mem_range.mp hi⟩ ⟨j,mem_range.mp hj⟩ pos le g.1 g.2.1 g.2.2.1 with
    h | ⟨d,_,lo,lt,hd⟩
  · exact h
  · change d < 2^i*5^j-1 at lt
    rcases (Nat.dvd_prime g.2.2.2.2).mp hd with e|e <;> omega

end OddFivePotential

/- A finite potential table certifies a forced prime in the repeated-five branch. -/

namespace OddFivePotential
open Finset UnitaryForest

private theorem small_indices {q i j : ℕ} (small : q ≤ 1048576)
    (eq : q + 1 = 2 ^ i * 5 ^ j) : i ∈ range 21 ∧ j ∈ range 9 := by
  have h₂ : 2 ^ i ≤ 2 ^ i * 5 ^ j := Nat.le_mul_of_pos_right _ (by positivity)
  have h₅ : 5 ^ j ≤ 2 ^ i * 5 ^ j := Nat.le_mul_of_pos_left _ (by positivity)
  constructor
  · apply mem_range.mpr
    by_contra! hi
    have big : 2097152 ≤ (2 : ℕ) ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) hi
    omega
  · apply mem_range.mpr
    by_contra! hj
    have big : 1953125 ≤ (5 : ℕ) ^ j := Nat.pow_le_pow_right (by decide : 0 < 5) hj
    omega

private theorem tail_product (T : Finset ℕ) (β : ℕ → ℚ)
    (large : ∀ q ∈ T, 1048576 < q) (smooth : ∀ q ∈ T, Smooth q)
    (upper : ∀ q, 2 ≤ q → β q ≤ B q) (one : ∀ q, 2 ≤ q → 1 ≤ β q) :
    (∏ q ∈ T, β q) ≤ 1 / (1 - (173 : ℚ) / 1048576) := by
  have excess (q : ℕ) (hq : q ∈ T) : β q - 1 ≤ 2 / ((q : ℚ) - 1) := by
    have bound := large q hq
    calc
      _ ≤ B q - 1 := sub_le_sub_right (upper q (by omega)) _
      _ = _ := by
        have hq' : (1 : ℚ) < q := by exact_mod_cast (show 1 < q by omega)
        unfold B
        field_simp [ne_of_gt (sub_pos.mpr hq')]
        ring
  have budget := SmoothTail.tail_bound 20 (by decide) T large smooth
  apply prod_le_inverse T β (fun q hq => one q (by have := large q hq; omega)) _ (by norm_num)
  exact (sum_le_sum excess).trans (budget.trans (by norm_num))

/-- If omitting a prime gives a finite potential certificate with total
abundancy strictly below two, that prime belongs to the branch. -/
theorem forced_from_weights {a e k : ℕ} {P smallRoots : Finset ℕ} {β price : ℕ → ℚ}
    (h : Branch a e P) (ha : 79 ≤ a) (he : 41 ≤ e)
    (upper : ∀ r : ℕ, 2 ≤ r → β r ≤ B r)
    (lower : ∀ r : ℕ, 2 ≤ r → 1 + 1 / (r : ℚ) ≤ β r)
    (edge : ∀ {q r : ℕ}, Good k q → Good k r → r ∣ q + 1 → (1 + 1 / (r : ℚ)) * β q ≤ β r)
    (slot : ∀ {q r : ℕ}, Good k q → r ∈ ({13,19,31} : Finset ℕ) → r ∣ q + 1 → β q ≤ price r)
    (one : ∀ r ∈ ({13,19,31} : Finset ℕ), 1 ≤ price r)
    (small_cover : ∀ i j : ℕ, i ∈ range 21 → j ∈ range 9 →
      Good k (2 ^ i * 5 ^ j - 1) → 2 ^ i * 5 ^ j - 1 ≤ 1048576 → 0 < i →
      2 ^ i * 5 ^ j - 1 ∈ smallRoots)
    (small_ge_two : ∀ q ∈ smallRoots, 2 ≤ q)
    (final_comparison :
      (1 + 1 / (2 : ℚ) ^ 79) * (1 + 1 / (5 : ℚ) ^ 41) *
      (∏ q ∈ known, (1 + 1 / (q : ℚ))) *
      (∏ r ∈ ({13,19,31} : Finset ℕ), price r) * (∏ q ∈ smallRoots, β q) *
      (1 / (1 - (173 : ℚ) / 1048576)) < 2) : k ∈ P := by
  classical
  by_contra absent
  have good {q : ℕ} (hq : q ∈ P \ baseline) : Good k q := by
    obtain ⟨hqP, hqK⟩ := mem_sdiff.mp hq
    obtain ⟨prime, n2⟩ := h.primes q hqP
    have odd := Nat.odd_iff.mp (prime.odd_of_ne_two n2)
    have rem := h.extra_mod hq
    exact ⟨h.extra_min hq, by omega, hqK, fun eq => absent (eq ▸ hqP), prime⟩
  have beta_one (q : ℕ) (hq : 2 ≤ q) : 1 ≤ β q :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ 1 / (q : ℚ))).trans (lower q hq)
  obtain ⟨F, sub, smooth, mass⟩ := h.root_mass
    (fun q hq => lower q (le_trans (by decide : 2 ≤ 37) (h.extra_min hq)))
    (fun _ hq _ hr div => edge (good hq) (good hr) div)
    (fun _ hq _ hr div => slot (good hq) hr div) one
  let L := F.filter (fun q => q ≤ 1048576)
  let T := F.filter (fun q => ¬ q ≤ 1048576)
  have cover : L ⊆ smallRoots := by
    intro q hq
    obtain ⟨hqF, size⟩ := mem_filter.mp hq
    obtain ⟨i, j, hi, eq⟩ := smooth q hqF
    obtain ⟨ri, rj⟩ := small_indices size eq
    have eq' : 2 ^ i * 5 ^ j - 1 = q := by omega
    have covered := small_cover i j ri rj (by simpa only [eq'] using good (sub hqF))
      (by simpa only [eq'] using size) hi
    simpa only [eq'] using covered
  have pos_small (q : ℕ) (hq : q ∈ smallRoots) : 0 ≤ β q :=
    zero_le_one.trans (beta_one q (small_ge_two q hq))
  have left : (∏ q ∈ L, β q) ≤ ∏ q ∈ smallRoots, β q :=
    prod_le_prod_of_subset_of_one_le cover (fun q hq => pos_small q (cover hq))
      (fun q hq _ => beta_one q (small_ge_two q hq))
  have right := tail_product T β (fun _ hq => Nat.lt_of_not_ge (mem_filter.mp hq).2)
    (fun q hq => smooth q (mem_filter.mp hq).1) upper beta_one
  have tail_nonneg : 0 ≤ ∏ q ∈ T, β q := prod_nonneg (fun q hq => by
    have large := (mem_filter.mp hq).2
    exact zero_le_one.trans (beta_one q (by omega)))
  have roots : (∏ q ∈ F, β q) ≤
      (∏ q ∈ smallRoots, β q) * (1 / (1 - (173 : ℚ) / 1048576)) := by
    rw [←prod_filter_mul_prod_filter_not F (fun q => q ≤ 1048576) β]
    exact mul_le_mul left right tail_nonneg (prod_nonneg pos_small)
  have prices : 0 ≤ ∏ r ∈ initialSlots, price r :=
    prod_nonneg (fun r hr => zero_le_one.trans (one r hr))
  apply h.exclude_of_upper ha he (mass.trans (mul_le_mul_of_nonneg_left roots prices))
  simpa only [baseline, known, factor, initialSlots, mul_assoc] using final_comparison


end OddFivePotential

/- Finite path and smooth-root bounds when 37 is absent. -/

namespace OddFivePotential.Exclude37
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_step two_mul_le one_add_le_B)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def beta (q : ℕ) : ℚ := if q=61 then ((51028807 : ℚ)/50000000) else B q
def price (q : ℕ) : ℚ := if q=13 then ((52 : ℚ)/51) else if q=19 then ((76 : ℚ)/75) else if q=31 then ((51028807 : ℚ)/50000000) else (1:ℚ)
def smallRoots : Finset ℕ := allRoots.erase 37

theorem upper (r : ℕ) (_hr : 2≤r) : beta r ≤ B r := by
  by_cases eq61 : r=61
  · subst r
    decide +kernel
  simp [beta,eq61]
theorem lower (r : ℕ) (hr : 2≤r) : 1+1/(r:ℚ) ≤ beta r := by
  by_cases eq61 : r=61
  · subst r
    decide +kernel
  simp only [beta,if_neg eq61]
  exact one_add_le_B hr
private theorem next61 {q : ℕ} (good : Good 37 q) (div : 61 ∣ q+1) :
    beta q ≤ ((3112757227 : ℚ)/3100000000) := by
  apply slotCheck (N := 8) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem slot13 {q : ℕ} (good : Good 37 q) (div : 13 ∣ q+1) :
    beta q ≤ ((52 : ℚ)/51) := by
  apply slotCheck (N := 8) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem slot19 {q : ℕ} (good : Good 37 q) (div : 19 ∣ q+1) :
    beta q ≤ ((76 : ℚ)/75) := by
  apply slotCheck (N := 8) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem slot31 {q : ℕ} (good : Good 37 q) (div : 31 ∣ q+1) :
    beta q ≤ ((51028807 : ℚ)/50000000) := by
  apply slotCheck (N := 4) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem edge {q r : ℕ} (gq : Good 37 q) (gr : Good 37 r) (div : r∣q+1) :
    (1+1/(r:ℚ))*beta q ≤ beta r := by
  have hq := gq.1
  have hr := gr.1
  by_cases eq61 : r=61
  · subst r
    calc (1+1/(61:ℚ))*beta q ≤ (1+1/(61:ℚ))*((3112757227 : ℚ)/3100000000) :=
           mul_le_mul_of_nonneg_left (next61 gq div) (by positivity)
         _ ≤ beta 61 := by decide +kernel
  rw [show beta r=B r by simp [beta,eq61]]
  have grow := two_mul_le gr.2.2.2.2 (by omega) gq.2.2.2.2 (by omega) div
  exact (mul_le_mul_of_nonneg_left (upper q (by omega)) (by positivity)).trans (B_step (by omega) grow)
theorem slot {q r : ℕ} (gq : Good 37 q) (hr : r∈({13,19,31} : Finset ℕ)) (div : r∣q+1) :
    beta q ≤ price r := by
  simp only [mem_insert,mem_singleton] at hr
  rcases hr with rfl|rfl|rfl
  · simpa [price] using slot13 gq div
  · simpa [price] using slot19 gq div
  · simpa [price] using slot31 gq div
theorem small_cover (i j : ℕ) (hi : i∈range 21) (hj : j∈range 9)
    (good : Good 37 (2^i*5^j-1)) (le : 2^i*5^j-1 ≤ 1048576) (pos : 0 < i) :
    2^i*5^j-1∈smallRoots := by
  exact smooth_candidates hi hj good le pos
theorem final_comparison :
    (1+1/(2:ℚ)^79)*(1+1/(5:ℚ)^41)*(∏ q∈known,(1+1/(q:ℚ)))*
    (∏ r∈({13,19,31}:Finset ℕ),price r)*(∏ q∈smallRoots,beta q)*
    (1/(1-(173:ℚ)/1048576)) < 2 := by decide +kernel
end OddFivePotential.Exclude37

/- Finite path and smooth-root bounds when 61 is absent. -/

namespace OddFivePotential.Exclude61
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_step two_mul_le one_add_le_B)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def beta (q : ℕ) : ℚ := if q=37 then ((104313727 : ℚ)/100000000) else if q=73 then ((25392157 : ℚ)/25000000) else if q=103 then ((50608273 : ℚ)/50000000) else if q=127 then ((100900901 : ℚ)/100000000) else B q
def price (q : ℕ) : ℚ := if q=13 then ((50608273 : ℚ)/50000000) else if q=19 then ((104313727 : ℚ)/100000000) else if q=31 then ((217 : ℚ)/216) else (1:ℚ)
def smallRoots : Finset ℕ := allRoots.erase 61

theorem upper (r : ℕ) (_hr : 2≤r) : beta r ≤ B r := by
  by_cases eq37 : r=37
  · subst r
    decide +kernel
  by_cases eq73 : r=73
  · subst r
    decide +kernel
  by_cases eq103 : r=103
  · subst r
    decide +kernel
  by_cases eq127 : r=127
  · subst r
    decide +kernel
  simp [beta,eq37,eq73,eq103,eq127]
theorem lower (r : ℕ) (hr : 2≤r) : 1+1/(r:ℚ) ≤ beta r := by
  by_cases eq37 : r=37
  · subst r
    decide +kernel
  by_cases eq73 : r=73
  · subst r
    decide +kernel
  by_cases eq103 : r=103
  · subst r
    decide +kernel
  by_cases eq127 : r=127
  · subst r
    decide +kernel
  simp only [beta,if_neg eq37,if_neg eq73,if_neg eq103,if_neg eq127]
  exact one_add_le_B hr
private theorem next37 {q : ℕ} (good : Good 61 q) (div : 37 ∣ q+1) :
    beta q ≤ ((3859607899 : ℚ)/3800000000) := by
  apply slotCheck (N := 4) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next73 {q : ℕ} (good : Good 61 q) (div : 73 ∣ q+1) :
    beta q ≤ ((1853627461 : ℚ)/1850000000) := by
  apply slotCheck (N := 14) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next103 {q : ℕ} (good : Good 61 q) (div : 103 ∣ q+1) :
    beta q ≤ ((5212652119 : ℚ)/5200000000) := by
  apply slotCheck (N := 8) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next127 {q : ℕ} (good : Good 61 q) (div : 127 ∣ q+1) :
    beta q ≤ ((12814414427 : ℚ)/12800000000) := by
  apply slotCheck (N := 14) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem slot13 {q : ℕ} (good : Good 61 q) (div : 13 ∣ q+1) :
    beta q ≤ ((50608273 : ℚ)/50000000) := by
  apply slotCheck (N := 13) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem slot19 {q : ℕ} (good : Good 61 q) (div : 19 ∣ q+1) :
    beta q ≤ ((104313727 : ℚ)/100000000) := by
  apply slotCheck (N := 3) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem slot31 {q : ℕ} (good : Good 61 q) (div : 31 ∣ q+1) :
    beta q ≤ ((217 : ℚ)/216) := by
  apply slotCheck (N := 14) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem edge {q r : ℕ} (gq : Good 61 q) (gr : Good 61 r) (div : r∣q+1) :
    (1+1/(r:ℚ))*beta q ≤ beta r := by
  have hq := gq.1
  have hr := gr.1
  by_cases eq37 : r=37
  · subst r
    calc (1+1/(37:ℚ))*beta q ≤ (1+1/(37:ℚ))*((3859607899 : ℚ)/3800000000) :=
           mul_le_mul_of_nonneg_left (next37 gq div) (by positivity)
         _ ≤ beta 37 := by decide +kernel
  by_cases eq73 : r=73
  · subst r
    calc (1+1/(73:ℚ))*beta q ≤ (1+1/(73:ℚ))*((1853627461 : ℚ)/1850000000) :=
           mul_le_mul_of_nonneg_left (next73 gq div) (by positivity)
         _ ≤ beta 73 := by decide +kernel
  by_cases eq103 : r=103
  · subst r
    calc (1+1/(103:ℚ))*beta q ≤ (1+1/(103:ℚ))*((5212652119 : ℚ)/5200000000) :=
           mul_le_mul_of_nonneg_left (next103 gq div) (by positivity)
         _ ≤ beta 103 := by decide +kernel
  by_cases eq127 : r=127
  · subst r
    calc (1+1/(127:ℚ))*beta q ≤ (1+1/(127:ℚ))*((12814414427 : ℚ)/12800000000) :=
           mul_le_mul_of_nonneg_left (next127 gq div) (by positivity)
         _ ≤ beta 127 := by decide +kernel
  rw [show beta r=B r by simp [beta,eq37,eq73,eq103,eq127]]
  have grow := two_mul_le gr.2.2.2.2 (by omega) gq.2.2.2.2 (by omega) div
  exact (mul_le_mul_of_nonneg_left (upper q (by omega)) (by positivity)).trans (B_step (by omega) grow)
theorem slot {q r : ℕ} (gq : Good 61 q) (hr : r∈({13,19,31} : Finset ℕ)) (div : r∣q+1) :
    beta q ≤ price r := by
  simp only [mem_insert,mem_singleton] at hr
  rcases hr with rfl|rfl|rfl
  · simpa [price] using slot13 gq div
  · simpa [price] using slot19 gq div
  · simpa [price] using slot31 gq div
theorem small_cover (i j : ℕ) (hi : i∈range 21) (hj : j∈range 9)
    (good : Good 61 (2^i*5^j-1)) (le : 2^i*5^j-1 ≤ 1048576) (pos : 0 < i) :
    2^i*5^j-1∈smallRoots := by
  exact smooth_candidates hi hj good le pos
theorem final_comparison :
    (1+1/(2:ℚ)^79)*(1+1/(5:ℚ)^41)*(∏ q∈known,(1+1/(q:ℚ)))*
    (∏ r∈({13,19,31}:Finset ℕ),price r)*(∏ q∈smallRoots,beta q)*
    (1/(1-(173:ℚ)/1048576)) < 2 := by decide +kernel
end OddFivePotential.Exclude61

/- Finite path and smooth-root bounds when 73 is absent. -/

namespace OddFivePotential.Exclude73
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_step two_mul_le one_add_le_B)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def beta (q : ℕ) : ℚ := if q=37 then ((10298103 : ℚ)/10000000) else if q=61 then ((51028807 : ℚ)/50000000) else if q=103 then ((50608273 : ℚ)/50000000) else if q=127 then ((100900901 : ℚ)/100000000) else B q
def price (q : ℕ) : ℚ := if q=13 then ((50608273 : ℚ)/50000000) else if q=19 then ((10298103 : ℚ)/10000000) else if q=31 then ((51028807 : ℚ)/50000000) else (1:ℚ)
def smallRoots : Finset ℕ := allRoots.erase 73

theorem upper (r : ℕ) (_hr : 2≤r) : beta r ≤ B r := by
  by_cases eq37 : r=37
  · subst r
    decide +kernel
  by_cases eq61 : r=61
  · subst r
    decide +kernel
  by_cases eq103 : r=103
  · subst r
    decide +kernel
  by_cases eq127 : r=127
  · subst r
    decide +kernel
  simp [beta,eq37,eq61,eq103,eq127]
theorem lower (r : ℕ) (hr : 2≤r) : 1+1/(r:ℚ) ≤ beta r := by
  by_cases eq37 : r=37
  · subst r
    decide +kernel
  by_cases eq61 : r=61
  · subst r
    decide +kernel
  by_cases eq103 : r=103
  · subst r
    decide +kernel
  by_cases eq127 : r=127
  · subst r
    decide +kernel
  simp only [beta,if_neg eq37,if_neg eq61,if_neg eq103,if_neg eq127]
  exact one_add_le_B hr
private theorem next37 {q : ℕ} (good : Good 73 q) (div : 37 ∣ q+1) :
    beta q ≤ ((381029811 : ℚ)/380000000) := by
  apply slotCheck (N := 20) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next61 {q : ℕ} (good : Good 73 q) (div : 61 ∣ q+1) :
    beta q ≤ ((3112757227 : ℚ)/3100000000) := by
  apply slotCheck (N := 8) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next103 {q : ℕ} (good : Good 73 q) (div : 103 ∣ q+1) :
    beta q ≤ ((5212652119 : ℚ)/5200000000) := by
  apply slotCheck (N := 8) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next127 {q : ℕ} (good : Good 73 q) (div : 127 ∣ q+1) :
    beta q ≤ ((12814414427 : ℚ)/12800000000) := by
  apply slotCheck (N := 14) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem slot13 {q : ℕ} (good : Good 73 q) (div : 13 ∣ q+1) :
    beta q ≤ ((50608273 : ℚ)/50000000) := by
  apply slotCheck (N := 13) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem slot19 {q : ℕ} (good : Good 73 q) (div : 19 ∣ q+1) :
    beta q ≤ ((10298103 : ℚ)/10000000) := by
  apply slotCheck (N := 4) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem slot31 {q : ℕ} (good : Good 73 q) (div : 31 ∣ q+1) :
    beta q ≤ ((51028807 : ℚ)/50000000) := by
  apply slotCheck (N := 4) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem edge {q r : ℕ} (gq : Good 73 q) (gr : Good 73 r) (div : r∣q+1) :
    (1+1/(r:ℚ))*beta q ≤ beta r := by
  have hq := gq.1
  have hr := gr.1
  by_cases eq37 : r=37
  · subst r
    calc (1+1/(37:ℚ))*beta q ≤ (1+1/(37:ℚ))*((381029811 : ℚ)/380000000) :=
           mul_le_mul_of_nonneg_left (next37 gq div) (by positivity)
         _ ≤ beta 37 := by decide +kernel
  by_cases eq61 : r=61
  · subst r
    calc (1+1/(61:ℚ))*beta q ≤ (1+1/(61:ℚ))*((3112757227 : ℚ)/3100000000) :=
           mul_le_mul_of_nonneg_left (next61 gq div) (by positivity)
         _ ≤ beta 61 := by decide +kernel
  by_cases eq103 : r=103
  · subst r
    calc (1+1/(103:ℚ))*beta q ≤ (1+1/(103:ℚ))*((5212652119 : ℚ)/5200000000) :=
           mul_le_mul_of_nonneg_left (next103 gq div) (by positivity)
         _ ≤ beta 103 := by decide +kernel
  by_cases eq127 : r=127
  · subst r
    calc (1+1/(127:ℚ))*beta q ≤ (1+1/(127:ℚ))*((12814414427 : ℚ)/12800000000) :=
           mul_le_mul_of_nonneg_left (next127 gq div) (by positivity)
         _ ≤ beta 127 := by decide +kernel
  rw [show beta r=B r by simp [beta,eq37,eq61,eq103,eq127]]
  have grow := two_mul_le gr.2.2.2.2 (by omega) gq.2.2.2.2 (by omega) div
  exact (mul_le_mul_of_nonneg_left (upper q (by omega)) (by positivity)).trans (B_step (by omega) grow)
theorem slot {q r : ℕ} (gq : Good 73 q) (hr : r∈({13,19,31} : Finset ℕ)) (div : r∣q+1) :
    beta q ≤ price r := by
  simp only [mem_insert,mem_singleton] at hr
  rcases hr with rfl|rfl|rfl
  · simpa [price] using slot13 gq div
  · simpa [price] using slot19 gq div
  · simpa [price] using slot31 gq div
theorem small_cover (i j : ℕ) (hi : i∈range 21) (hj : j∈range 9)
    (good : Good 73 (2^i*5^j-1)) (le : 2^i*5^j-1 ≤ 1048576) (pos : 0 < i) :
    2^i*5^j-1∈smallRoots := by
  exact smooth_candidates hi hj good le pos
theorem final_comparison :
    (1+1/(2:ℚ)^79)*(1+1/(5:ℚ)^41)*(∏ q∈known,(1+1/(q:ℚ)))*
    (∏ r∈({13,19,31}:Finset ℕ),price r)*(∏ q∈smallRoots,beta q)*
    (1/(1-(173:ℚ)/1048576)) < 2 := by decide +kernel
end OddFivePotential.Exclude73

/- Finite path and smooth-root bounds when 103 is absent. -/

namespace OddFivePotential.Exclude103
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_step two_mul_le one_add_le_B)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def beta (q : ℕ) : ℚ := if q=37 then ((52126201 : ℚ)/50000000) else if q=61 then ((20375587 : ℚ)/20000000) else if q=73 then ((101508917 : ℚ)/100000000) else if q=127 then ((100900901 : ℚ)/100000000) else if q=181 then ((100625139 : ℚ)/100000000) else if q=199 then ((100791937 : ℚ)/100000000) else if q=397 then ((100287977 : ℚ)/100000000) else if q=487 then ((156603 : ℚ)/156250) else if q=1021 then ((100122459 : ℚ)/100000000) else if q=1249 then ((50044039 : ℚ)/50000000) else if q=1447 then ((100072253 : ℚ)/100000000) else B q
def price (q : ℕ) : ℚ := if q=13 then ((100625139 : ℚ)/100000000) else if q=19 then ((52126201 : ℚ)/50000000) else if q=31 then ((20375587 : ℚ)/20000000) else (1:ℚ)
def smallRoots : Finset ℕ := allRoots.erase 103

theorem upper (r : ℕ) (_hr : 2≤r) : beta r ≤ B r := by
  by_cases eq37 : r=37
  · subst r
    decide +kernel
  by_cases eq61 : r=61
  · subst r
    decide +kernel
  by_cases eq73 : r=73
  · subst r
    decide +kernel
  by_cases eq127 : r=127
  · subst r
    decide +kernel
  by_cases eq181 : r=181
  · subst r
    decide +kernel
  by_cases eq199 : r=199
  · subst r
    decide +kernel
  by_cases eq397 : r=397
  · subst r
    decide +kernel
  by_cases eq487 : r=487
  · subst r
    decide +kernel
  by_cases eq1021 : r=1021
  · subst r
    decide +kernel
  by_cases eq1249 : r=1249
  · subst r
    decide +kernel
  by_cases eq1447 : r=1447
  · subst r
    decide +kernel
  simp [beta,eq37,eq61,eq73,eq127,eq181,eq199,eq397,eq487,eq1021,eq1249,eq1447]
theorem lower (r : ℕ) (hr : 2≤r) : 1+1/(r:ℚ) ≤ beta r := by
  by_cases eq37 : r=37
  · subst r
    decide +kernel
  by_cases eq61 : r=61
  · subst r
    decide +kernel
  by_cases eq73 : r=73
  · subst r
    decide +kernel
  by_cases eq127 : r=127
  · subst r
    decide +kernel
  by_cases eq181 : r=181
  · subst r
    decide +kernel
  by_cases eq199 : r=199
  · subst r
    decide +kernel
  by_cases eq397 : r=397
  · subst r
    decide +kernel
  by_cases eq487 : r=487
  · subst r
    decide +kernel
  by_cases eq1021 : r=1021
  · subst r
    decide +kernel
  by_cases eq1249 : r=1249
  · subst r
    decide +kernel
  by_cases eq1447 : r=1447
  · subst r
    decide +kernel
  simp only [beta,if_neg eq37,if_neg eq61,if_neg eq73,if_neg eq127,if_neg eq181,if_neg eq199,if_neg eq397,if_neg eq487,if_neg eq1021,if_neg eq1249,if_neg eq1447]
  exact one_add_le_B hr
private theorem next37 {q : ℕ} (good : Good 103 q) (div : 37 ∣ q+1) :
    beta q ≤ ((1928669437 : ℚ)/1900000000) := by
  apply slotCheck (N := 4) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next61 {q : ℕ} (good : Good 103 q) (div : 61 ∣ q+1) :
    beta q ≤ ((40093897 : ℚ)/40000000) := by
  apply slotCheck (N := 14) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next73 {q : ℕ} (good : Good 103 q) (div : 73 ∣ q+1) :
    beta q ≤ ((7410150941 : ℚ)/7400000000) := by
  apply slotCheck (N := 20) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next127 {q : ℕ} (good : Good 103 q) (div : 127 ∣ q+1) :
    beta q ≤ ((12814414427 : ℚ)/12800000000) := by
  apply slotCheck (N := 14) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next181 {q : ℕ} (good : Good 103 q) (div : 181 ∣ q+1) :
    beta q ≤ ((18213150159 : ℚ)/18200000000) := by
  apply slotCheck (N := 16) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next199 {q : ℕ} (good : Good 103 q) (div : 199 ∣ q+1) :
    beta q ≤ ((20057595463 : ℚ)/20000000000) := by
  apply slotCheck (N := 4) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next397 {q : ℕ} (good : Good 103 q) (div : 397 ∣ q+1) :
    beta q ≤ ((39814326869 : ℚ)/39800000000) := by
  apply slotCheck (N := 14) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next487 {q : ℕ} (good : Good 103 q) (div : 487 ∣ q+1) :
    beta q ≤ ((76265661 : ℚ)/76250000) := by
  apply slotCheck (N := 20) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next1021 {q : ℕ} (good : Good 103 q) (div : 1021 ∣ q+1) :
    beta q ≤ ((102225030639 : ℚ)/102200000000) := by
  apply slotCheck (N := 8) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next1249 {q : ℕ} (good : Good 103 q) (div : 1249 ∣ q+1) :
    beta q ≤ ((62505004711 : ℚ)/62500000000) := by
  apply sievedSlot (N := 20) ({5,11,97} : Finset ℕ) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next1447 {q : ℕ} (good : Good 103 q) (div : 1447 ∣ q+1) :
    beta q ≤ ((144804550091 : ℚ)/144800000000) := by
  apply sievedSlot (N := 44) ({5,11,17,19,43,47} : Finset ℕ) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem slot13 {q : ℕ} (good : Good 103 q) (div : 13 ∣ q+1) :
    beta q ≤ ((100625139 : ℚ)/100000000) := by
  apply slotCheck (N := 25) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem slot19 {q : ℕ} (good : Good 103 q) (div : 19 ∣ q+1) :
    beta q ≤ ((52126201 : ℚ)/50000000) := by
  apply slotCheck (N := 3) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem slot31 {q : ℕ} (good : Good 103 q) (div : 31 ∣ q+1) :
    beta q ≤ ((20375587 : ℚ)/20000000) := by
  apply slotCheck (N := 4) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem edge {q r : ℕ} (gq : Good 103 q) (gr : Good 103 r) (div : r∣q+1) :
    (1+1/(r:ℚ))*beta q ≤ beta r := by
  have hq := gq.1
  have hr := gr.1
  by_cases eq37 : r=37
  · subst r
    calc (1+1/(37:ℚ))*beta q ≤ (1+1/(37:ℚ))*((1928669437 : ℚ)/1900000000) :=
           mul_le_mul_of_nonneg_left (next37 gq div) (by positivity)
         _ ≤ beta 37 := by decide +kernel
  by_cases eq61 : r=61
  · subst r
    calc (1+1/(61:ℚ))*beta q ≤ (1+1/(61:ℚ))*((40093897 : ℚ)/40000000) :=
           mul_le_mul_of_nonneg_left (next61 gq div) (by positivity)
         _ ≤ beta 61 := by decide +kernel
  by_cases eq73 : r=73
  · subst r
    calc (1+1/(73:ℚ))*beta q ≤ (1+1/(73:ℚ))*((7410150941 : ℚ)/7400000000) :=
           mul_le_mul_of_nonneg_left (next73 gq div) (by positivity)
         _ ≤ beta 73 := by decide +kernel
  by_cases eq127 : r=127
  · subst r
    calc (1+1/(127:ℚ))*beta q ≤ (1+1/(127:ℚ))*((12814414427 : ℚ)/12800000000) :=
           mul_le_mul_of_nonneg_left (next127 gq div) (by positivity)
         _ ≤ beta 127 := by decide +kernel
  by_cases eq181 : r=181
  · subst r
    calc (1+1/(181:ℚ))*beta q ≤ (1+1/(181:ℚ))*((18213150159 : ℚ)/18200000000) :=
           mul_le_mul_of_nonneg_left (next181 gq div) (by positivity)
         _ ≤ beta 181 := by decide +kernel
  by_cases eq199 : r=199
  · subst r
    calc (1+1/(199:ℚ))*beta q ≤ (1+1/(199:ℚ))*((20057595463 : ℚ)/20000000000) :=
           mul_le_mul_of_nonneg_left (next199 gq div) (by positivity)
         _ ≤ beta 199 := by decide +kernel
  by_cases eq397 : r=397
  · subst r
    calc (1+1/(397:ℚ))*beta q ≤ (1+1/(397:ℚ))*((39814326869 : ℚ)/39800000000) :=
           mul_le_mul_of_nonneg_left (next397 gq div) (by positivity)
         _ ≤ beta 397 := by decide +kernel
  by_cases eq487 : r=487
  · subst r
    calc (1+1/(487:ℚ))*beta q ≤ (1+1/(487:ℚ))*((76265661 : ℚ)/76250000) :=
           mul_le_mul_of_nonneg_left (next487 gq div) (by positivity)
         _ ≤ beta 487 := by decide +kernel
  by_cases eq1021 : r=1021
  · subst r
    calc (1+1/(1021:ℚ))*beta q ≤ (1+1/(1021:ℚ))*((102225030639 : ℚ)/102200000000) :=
           mul_le_mul_of_nonneg_left (next1021 gq div) (by positivity)
         _ ≤ beta 1021 := by decide +kernel
  by_cases eq1249 : r=1249
  · subst r
    calc (1+1/(1249:ℚ))*beta q ≤ (1+1/(1249:ℚ))*((62505004711 : ℚ)/62500000000) :=
           mul_le_mul_of_nonneg_left (next1249 gq div) (by positivity)
         _ ≤ beta 1249 := by decide +kernel
  by_cases eq1447 : r=1447
  · subst r
    calc (1+1/(1447:ℚ))*beta q ≤ (1+1/(1447:ℚ))*((144804550091 : ℚ)/144800000000) :=
           mul_le_mul_of_nonneg_left (next1447 gq div) (by positivity)
         _ ≤ beta 1447 := by decide +kernel
  rw [show beta r=B r by simp [beta,eq37,eq61,eq73,eq127,eq181,eq199,eq397,eq487,eq1021,eq1249,eq1447]]
  have grow := two_mul_le gr.2.2.2.2 (by omega) gq.2.2.2.2 (by omega) div
  exact (mul_le_mul_of_nonneg_left (upper q (by omega)) (by positivity)).trans (B_step (by omega) grow)
theorem slot {q r : ℕ} (gq : Good 103 q) (hr : r∈({13,19,31} : Finset ℕ)) (div : r∣q+1) :
    beta q ≤ price r := by
  simp only [mem_insert,mem_singleton] at hr
  rcases hr with rfl|rfl|rfl
  · simpa [price] using slot13 gq div
  · simpa [price] using slot19 gq div
  · simpa [price] using slot31 gq div
theorem small_cover (i j : ℕ) (hi : i∈range 21) (hj : j∈range 9)
    (good : Good 103 (2^i*5^j-1)) (le : 2^i*5^j-1 ≤ 1048576) (pos : 0 < i) :
    2^i*5^j-1∈smallRoots := by
  exact smooth_candidates hi hj good le pos
theorem final_comparison :
    (1+1/(2:ℚ)^79)*(1+1/(5:ℚ)^41)*(∏ q∈known,(1+1/(q:ℚ)))*
    (∏ r∈({13,19,31}:Finset ℕ),price r)*(∏ q∈smallRoots,beta q)*
    (1/(1-(173:ℚ)/1048576)) < 2 := by decide +kernel
end OddFivePotential.Exclude103

/- Finite path and smooth-root bounds when 127 is absent. -/

namespace OddFivePotential.Exclude127
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_step two_mul_le one_add_le_B)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def beta (q : ℕ) : ℚ := if q=37 then ((104313727 : ℚ)/100000000) else if q=61 then ((51028807 : ℚ)/50000000) else if q=73 then ((25392157 : ℚ)/25000000) else if q=103 then ((50608273 : ℚ)/50000000) else if q=199 then ((100791937 : ℚ)/100000000) else if q=397 then ((100287977 : ℚ)/100000000) else B q
def price (q : ℕ) : ℚ := if q=13 then ((50608273 : ℚ)/50000000) else if q=19 then ((104313727 : ℚ)/100000000) else if q=31 then ((51028807 : ℚ)/50000000) else (1:ℚ)
def smallRoots : Finset ℕ := allRoots.erase 127

theorem upper (r : ℕ) (_hr : 2≤r) : beta r ≤ B r := by
  by_cases eq37 : r=37
  · subst r
    decide +kernel
  by_cases eq61 : r=61
  · subst r
    decide +kernel
  by_cases eq73 : r=73
  · subst r
    decide +kernel
  by_cases eq103 : r=103
  · subst r
    decide +kernel
  by_cases eq199 : r=199
  · subst r
    decide +kernel
  by_cases eq397 : r=397
  · subst r
    decide +kernel
  simp [beta,eq37,eq61,eq73,eq103,eq199,eq397]
theorem lower (r : ℕ) (hr : 2≤r) : 1+1/(r:ℚ) ≤ beta r := by
  by_cases eq37 : r=37
  · subst r
    decide +kernel
  by_cases eq61 : r=61
  · subst r
    decide +kernel
  by_cases eq73 : r=73
  · subst r
    decide +kernel
  by_cases eq103 : r=103
  · subst r
    decide +kernel
  by_cases eq199 : r=199
  · subst r
    decide +kernel
  by_cases eq397 : r=397
  · subst r
    decide +kernel
  simp only [beta,if_neg eq37,if_neg eq61,if_neg eq73,if_neg eq103,if_neg eq199,if_neg eq397]
  exact one_add_le_B hr
private theorem next37 {q : ℕ} (good : Good 127 q) (div : 37 ∣ q+1) :
    beta q ≤ ((3859607899 : ℚ)/3800000000) := by
  apply slotCheck (N := 4) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next61 {q : ℕ} (good : Good 127 q) (div : 61 ∣ q+1) :
    beta q ≤ ((3112757227 : ℚ)/3100000000) := by
  apply slotCheck (N := 8) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next73 {q : ℕ} (good : Good 127 q) (div : 73 ∣ q+1) :
    beta q ≤ ((1853627461 : ℚ)/1850000000) := by
  apply slotCheck (N := 14) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next103 {q : ℕ} (good : Good 127 q) (div : 103 ∣ q+1) :
    beta q ≤ ((5212652119 : ℚ)/5200000000) := by
  apply slotCheck (N := 8) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next199 {q : ℕ} (good : Good 127 q) (div : 199 ∣ q+1) :
    beta q ≤ ((20057595463 : ℚ)/20000000000) := by
  apply slotCheck (N := 4) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next397 {q : ℕ} (good : Good 127 q) (div : 397 ∣ q+1) :
    beta q ≤ ((39814326869 : ℚ)/39800000000) := by
  apply slotCheck (N := 14) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem slot13 {q : ℕ} (good : Good 127 q) (div : 13 ∣ q+1) :
    beta q ≤ ((50608273 : ℚ)/50000000) := by
  apply slotCheck (N := 13) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem slot19 {q : ℕ} (good : Good 127 q) (div : 19 ∣ q+1) :
    beta q ≤ ((104313727 : ℚ)/100000000) := by
  apply slotCheck (N := 3) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem slot31 {q : ℕ} (good : Good 127 q) (div : 31 ∣ q+1) :
    beta q ≤ ((51028807 : ℚ)/50000000) := by
  apply slotCheck (N := 4) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem edge {q r : ℕ} (gq : Good 127 q) (gr : Good 127 r) (div : r∣q+1) :
    (1+1/(r:ℚ))*beta q ≤ beta r := by
  have hq := gq.1
  have hr := gr.1
  by_cases eq37 : r=37
  · subst r
    calc (1+1/(37:ℚ))*beta q ≤ (1+1/(37:ℚ))*((3859607899 : ℚ)/3800000000) :=
           mul_le_mul_of_nonneg_left (next37 gq div) (by positivity)
         _ ≤ beta 37 := by decide +kernel
  by_cases eq61 : r=61
  · subst r
    calc (1+1/(61:ℚ))*beta q ≤ (1+1/(61:ℚ))*((3112757227 : ℚ)/3100000000) :=
           mul_le_mul_of_nonneg_left (next61 gq div) (by positivity)
         _ ≤ beta 61 := by decide +kernel
  by_cases eq73 : r=73
  · subst r
    calc (1+1/(73:ℚ))*beta q ≤ (1+1/(73:ℚ))*((1853627461 : ℚ)/1850000000) :=
           mul_le_mul_of_nonneg_left (next73 gq div) (by positivity)
         _ ≤ beta 73 := by decide +kernel
  by_cases eq103 : r=103
  · subst r
    calc (1+1/(103:ℚ))*beta q ≤ (1+1/(103:ℚ))*((5212652119 : ℚ)/5200000000) :=
           mul_le_mul_of_nonneg_left (next103 gq div) (by positivity)
         _ ≤ beta 103 := by decide +kernel
  by_cases eq199 : r=199
  · subst r
    calc (1+1/(199:ℚ))*beta q ≤ (1+1/(199:ℚ))*((20057595463 : ℚ)/20000000000) :=
           mul_le_mul_of_nonneg_left (next199 gq div) (by positivity)
         _ ≤ beta 199 := by decide +kernel
  by_cases eq397 : r=397
  · subst r
    calc (1+1/(397:ℚ))*beta q ≤ (1+1/(397:ℚ))*((39814326869 : ℚ)/39800000000) :=
           mul_le_mul_of_nonneg_left (next397 gq div) (by positivity)
         _ ≤ beta 397 := by decide +kernel
  rw [show beta r=B r by simp [beta,eq37,eq61,eq73,eq103,eq199,eq397]]
  have grow := two_mul_le gr.2.2.2.2 (by omega) gq.2.2.2.2 (by omega) div
  exact (mul_le_mul_of_nonneg_left (upper q (by omega)) (by positivity)).trans (B_step (by omega) grow)
theorem slot {q r : ℕ} (gq : Good 127 q) (hr : r∈({13,19,31} : Finset ℕ)) (div : r∣q+1) :
    beta q ≤ price r := by
  simp only [mem_insert,mem_singleton] at hr
  rcases hr with rfl|rfl|rfl
  · simpa [price] using slot13 gq div
  · simpa [price] using slot19 gq div
  · simpa [price] using slot31 gq div
theorem small_cover (i j : ℕ) (hi : i∈range 21) (hj : j∈range 9)
    (good : Good 127 (2^i*5^j-1)) (le : 2^i*5^j-1 ≤ 1048576) (pos : 0 < i) :
    2^i*5^j-1∈smallRoots := by
  exact smooth_candidates hi hj good le pos
theorem final_comparison :
    (1+1/(2:ℚ)^79)*(1+1/(5:ℚ)^41)*(∏ q∈known,(1+1/(q:ℚ)))*
    (∏ r∈({13,19,31}:Finset ℕ),price r)*(∏ q∈smallRoots,beta q)*
    (1/(1-(173:ℚ)/1048576)) < 2 := by decide +kernel
end OddFivePotential.Exclude127

/- Finite path and smooth-root bounds when 199 is absent. -/

namespace OddFivePotential.Exclude199
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_step two_mul_le one_add_le_B)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def beta (q : ℕ) : ℚ := if q=37 then ((104313727 : ℚ)/100000000) else if q=61 then ((20375587 : ℚ)/20000000) else if q=73 then ((25392157 : ℚ)/25000000) else if q=103 then ((50608273 : ℚ)/50000000) else if q=127 then ((100900901 : ℚ)/100000000) else if q=487 then ((156603 : ℚ)/156250) else B q
def price (q : ℕ) : ℚ := if q=13 then ((50608273 : ℚ)/50000000) else if q=19 then ((104313727 : ℚ)/100000000) else if q=31 then ((20375587 : ℚ)/20000000) else (1:ℚ)
def smallRoots : Finset ℕ := allRoots.erase 199

theorem upper (r : ℕ) (_hr : 2≤r) : beta r ≤ B r := by
  by_cases eq37 : r=37
  · subst r
    decide +kernel
  by_cases eq61 : r=61
  · subst r
    decide +kernel
  by_cases eq73 : r=73
  · subst r
    decide +kernel
  by_cases eq103 : r=103
  · subst r
    decide +kernel
  by_cases eq127 : r=127
  · subst r
    decide +kernel
  by_cases eq487 : r=487
  · subst r
    decide +kernel
  simp [beta,eq37,eq61,eq73,eq103,eq127,eq487]
theorem lower (r : ℕ) (hr : 2≤r) : 1+1/(r:ℚ) ≤ beta r := by
  by_cases eq37 : r=37
  · subst r
    decide +kernel
  by_cases eq61 : r=61
  · subst r
    decide +kernel
  by_cases eq73 : r=73
  · subst r
    decide +kernel
  by_cases eq103 : r=103
  · subst r
    decide +kernel
  by_cases eq127 : r=127
  · subst r
    decide +kernel
  by_cases eq487 : r=487
  · subst r
    decide +kernel
  simp only [beta,if_neg eq37,if_neg eq61,if_neg eq73,if_neg eq103,if_neg eq127,if_neg eq487]
  exact one_add_le_B hr
private theorem next37 {q : ℕ} (good : Good 199 q) (div : 37 ∣ q+1) :
    beta q ≤ ((3859607899 : ℚ)/3800000000) := by
  apply slotCheck (N := 4) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next61 {q : ℕ} (good : Good 199 q) (div : 61 ∣ q+1) :
    beta q ≤ ((40093897 : ℚ)/40000000) := by
  apply slotCheck (N := 14) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next73 {q : ℕ} (good : Good 199 q) (div : 73 ∣ q+1) :
    beta q ≤ ((1853627461 : ℚ)/1850000000) := by
  apply slotCheck (N := 14) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next103 {q : ℕ} (good : Good 199 q) (div : 103 ∣ q+1) :
    beta q ≤ ((5212652119 : ℚ)/5200000000) := by
  apply slotCheck (N := 8) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next127 {q : ℕ} (good : Good 199 q) (div : 127 ∣ q+1) :
    beta q ≤ ((12814414427 : ℚ)/12800000000) := by
  apply slotCheck (N := 14) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next487 {q : ℕ} (good : Good 199 q) (div : 487 ∣ q+1) :
    beta q ≤ ((76265661 : ℚ)/76250000) := by
  apply slotCheck (N := 20) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem slot13 {q : ℕ} (good : Good 199 q) (div : 13 ∣ q+1) :
    beta q ≤ ((50608273 : ℚ)/50000000) := by
  apply slotCheck (N := 13) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem slot19 {q : ℕ} (good : Good 199 q) (div : 19 ∣ q+1) :
    beta q ≤ ((104313727 : ℚ)/100000000) := by
  apply slotCheck (N := 3) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem slot31 {q : ℕ} (good : Good 199 q) (div : 31 ∣ q+1) :
    beta q ≤ ((20375587 : ℚ)/20000000) := by
  apply slotCheck (N := 4) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem edge {q r : ℕ} (gq : Good 199 q) (gr : Good 199 r) (div : r∣q+1) :
    (1+1/(r:ℚ))*beta q ≤ beta r := by
  have hq := gq.1
  have hr := gr.1
  by_cases eq37 : r=37
  · subst r
    calc (1+1/(37:ℚ))*beta q ≤ (1+1/(37:ℚ))*((3859607899 : ℚ)/3800000000) :=
           mul_le_mul_of_nonneg_left (next37 gq div) (by positivity)
         _ ≤ beta 37 := by decide +kernel
  by_cases eq61 : r=61
  · subst r
    calc (1+1/(61:ℚ))*beta q ≤ (1+1/(61:ℚ))*((40093897 : ℚ)/40000000) :=
           mul_le_mul_of_nonneg_left (next61 gq div) (by positivity)
         _ ≤ beta 61 := by decide +kernel
  by_cases eq73 : r=73
  · subst r
    calc (1+1/(73:ℚ))*beta q ≤ (1+1/(73:ℚ))*((1853627461 : ℚ)/1850000000) :=
           mul_le_mul_of_nonneg_left (next73 gq div) (by positivity)
         _ ≤ beta 73 := by decide +kernel
  by_cases eq103 : r=103
  · subst r
    calc (1+1/(103:ℚ))*beta q ≤ (1+1/(103:ℚ))*((5212652119 : ℚ)/5200000000) :=
           mul_le_mul_of_nonneg_left (next103 gq div) (by positivity)
         _ ≤ beta 103 := by decide +kernel
  by_cases eq127 : r=127
  · subst r
    calc (1+1/(127:ℚ))*beta q ≤ (1+1/(127:ℚ))*((12814414427 : ℚ)/12800000000) :=
           mul_le_mul_of_nonneg_left (next127 gq div) (by positivity)
         _ ≤ beta 127 := by decide +kernel
  by_cases eq487 : r=487
  · subst r
    calc (1+1/(487:ℚ))*beta q ≤ (1+1/(487:ℚ))*((76265661 : ℚ)/76250000) :=
           mul_le_mul_of_nonneg_left (next487 gq div) (by positivity)
         _ ≤ beta 487 := by decide +kernel
  rw [show beta r=B r by simp [beta,eq37,eq61,eq73,eq103,eq127,eq487]]
  have grow := two_mul_le gr.2.2.2.2 (by omega) gq.2.2.2.2 (by omega) div
  exact (mul_le_mul_of_nonneg_left (upper q (by omega)) (by positivity)).trans (B_step (by omega) grow)
theorem slot {q r : ℕ} (gq : Good 199 q) (hr : r∈({13,19,31} : Finset ℕ)) (div : r∣q+1) :
    beta q ≤ price r := by
  simp only [mem_insert,mem_singleton] at hr
  rcases hr with rfl|rfl|rfl
  · simpa [price] using slot13 gq div
  · simpa [price] using slot19 gq div
  · simpa [price] using slot31 gq div
theorem small_cover (i j : ℕ) (hi : i∈range 21) (hj : j∈range 9)
    (good : Good 199 (2^i*5^j-1)) (le : 2^i*5^j-1 ≤ 1048576) (pos : 0 < i) :
    2^i*5^j-1∈smallRoots := by
  exact smooth_candidates hi hj good le pos
theorem final_comparison :
    (1+1/(2:ℚ)^79)*(1+1/(5:ℚ)^41)*(∏ q∈known,(1+1/(q:ℚ)))*
    (∏ r∈({13,19,31}:Finset ℕ),price r)*(∏ q∈smallRoots,beta q)*
    (1/(1-(173:ℚ)/1048576)) < 2 := by decide +kernel
end OddFivePotential.Exclude199

/- Finite path and smooth-root bounds when 397 is absent. -/

namespace OddFivePotential.Exclude397
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_step two_mul_le one_add_le_B)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def beta (q : ℕ) : ℚ := if q=37 then ((52118541 : ℚ)/50000000) else if q=61 then ((12733621 : ℚ)/12500000) else if q=73 then ((50747 : ℚ)/50000) else if q=103 then ((101103011 : ℚ)/100000000) else if q=127 then ((100852229 : ℚ)/100000000) else if q=181 then ((100691563 : ℚ)/100000000) else if q=199 then ((12566761 : ℚ)/12500000) else if q=487 then ((156603 : ℚ)/156250) else if q=499 then ((12544803 : ℚ)/12500000) else if q=823 then ((50065433 : ℚ)/50000000) else if q=853 then ((20029317 : ℚ)/20000000) else if q=997 then ((100157707 : ℚ)/100000000) else if q=1021 then ((100122459 : ℚ)/100000000) else if q=1249 then ((50044039 : ℚ)/50000000) else if q=1279 then ((100141803 : ℚ)/100000000) else if q=1459 then ((50052203 : ℚ)/50000000) else if q=1777 then ((312701 : ℚ)/312500) else if q=1993 then ((25014337 : ℚ)/25000000) else if q=1999 then ((5003127 : ℚ)/5000000) else if q=2539 then ((100060607 : ℚ)/100000000) else if q=2557 then ((100063567 : ℚ)/100000000) else if q=2917 then ((100035841 : ℚ)/100000000) else if q=4999 then ((50010529 : ℚ)/50000000) else if q=5077 then ((100021213 : ℚ)/100000000) else if q=5113 then ((100024449 : ℚ)/100000000) else if q=5119 then ((25005141 : ℚ)/25000000) else B q
def price (q : ℕ) : ℚ := if q=13 then ((101103011 : ℚ)/100000000) else if q=19 then ((52118541 : ℚ)/50000000) else if q=31 then ((12733621 : ℚ)/12500000) else (1:ℚ)
def smallRoots : Finset ℕ := allRoots.erase 397

theorem upper (r : ℕ) (_hr : 2≤r) : beta r ≤ B r := by
  by_cases eq37 : r=37
  · subst r
    decide +kernel
  by_cases eq61 : r=61
  · subst r
    decide +kernel
  by_cases eq73 : r=73
  · subst r
    decide +kernel
  by_cases eq103 : r=103
  · subst r
    decide +kernel
  by_cases eq127 : r=127
  · subst r
    decide +kernel
  by_cases eq181 : r=181
  · subst r
    decide +kernel
  by_cases eq199 : r=199
  · subst r
    decide +kernel
  by_cases eq487 : r=487
  · subst r
    decide +kernel
  by_cases eq499 : r=499
  · subst r
    decide +kernel
  by_cases eq823 : r=823
  · subst r
    decide +kernel
  by_cases eq853 : r=853
  · subst r
    decide +kernel
  by_cases eq997 : r=997
  · subst r
    decide +kernel
  by_cases eq1021 : r=1021
  · subst r
    decide +kernel
  by_cases eq1249 : r=1249
  · subst r
    decide +kernel
  by_cases eq1279 : r=1279
  · subst r
    decide +kernel
  by_cases eq1459 : r=1459
  · subst r
    decide +kernel
  by_cases eq1777 : r=1777
  · subst r
    decide +kernel
  by_cases eq1993 : r=1993
  · subst r
    decide +kernel
  by_cases eq1999 : r=1999
  · subst r
    decide +kernel
  by_cases eq2539 : r=2539
  · subst r
    decide +kernel
  by_cases eq2557 : r=2557
  · subst r
    decide +kernel
  by_cases eq2917 : r=2917
  · subst r
    decide +kernel
  by_cases eq4999 : r=4999
  · subst r
    decide +kernel
  by_cases eq5077 : r=5077
  · subst r
    decide +kernel
  by_cases eq5113 : r=5113
  · subst r
    decide +kernel
  by_cases eq5119 : r=5119
  · subst r
    decide +kernel
  simp [beta,eq37,eq61,eq73,eq103,eq127,eq181,eq199,eq487,eq499,eq823,eq853,eq997,eq1021,eq1249,eq1279,eq1459,eq1777,eq1993,eq1999,eq2539,eq2557,eq2917,eq4999,eq5077,eq5113,eq5119]
theorem lower (r : ℕ) (hr : 2≤r) : 1+1/(r:ℚ) ≤ beta r := by
  by_cases eq37 : r=37
  · subst r
    decide +kernel
  by_cases eq61 : r=61
  · subst r
    decide +kernel
  by_cases eq73 : r=73
  · subst r
    decide +kernel
  by_cases eq103 : r=103
  · subst r
    decide +kernel
  by_cases eq127 : r=127
  · subst r
    decide +kernel
  by_cases eq181 : r=181
  · subst r
    decide +kernel
  by_cases eq199 : r=199
  · subst r
    decide +kernel
  by_cases eq487 : r=487
  · subst r
    decide +kernel
  by_cases eq499 : r=499
  · subst r
    decide +kernel
  by_cases eq823 : r=823
  · subst r
    decide +kernel
  by_cases eq853 : r=853
  · subst r
    decide +kernel
  by_cases eq997 : r=997
  · subst r
    decide +kernel
  by_cases eq1021 : r=1021
  · subst r
    decide +kernel
  by_cases eq1249 : r=1249
  · subst r
    decide +kernel
  by_cases eq1279 : r=1279
  · subst r
    decide +kernel
  by_cases eq1459 : r=1459
  · subst r
    decide +kernel
  by_cases eq1777 : r=1777
  · subst r
    decide +kernel
  by_cases eq1993 : r=1993
  · subst r
    decide +kernel
  by_cases eq1999 : r=1999
  · subst r
    decide +kernel
  by_cases eq2539 : r=2539
  · subst r
    decide +kernel
  by_cases eq2557 : r=2557
  · subst r
    decide +kernel
  by_cases eq2917 : r=2917
  · subst r
    decide +kernel
  by_cases eq4999 : r=4999
  · subst r
    decide +kernel
  by_cases eq5077 : r=5077
  · subst r
    decide +kernel
  by_cases eq5113 : r=5113
  · subst r
    decide +kernel
  by_cases eq5119 : r=5119
  · subst r
    decide +kernel
  simp only [beta,if_neg eq37,if_neg eq61,if_neg eq73,if_neg eq103,if_neg eq127,if_neg eq181,if_neg eq199,if_neg eq487,if_neg eq499,if_neg eq823,if_neg eq853,if_neg eq997,if_neg eq1021,if_neg eq1249,if_neg eq1279,if_neg eq1459,if_neg eq1777,if_neg eq1993,if_neg eq1999,if_neg eq2539,if_neg eq2557,if_neg eq2917,if_neg eq4999,if_neg eq5077,if_neg eq5113,if_neg eq5119]
  exact one_add_le_B hr
private theorem next37 {q : ℕ} (good : Good 397 q) (div : 37 ∣ q+1) :
    beta q ≤ ((1928386017 : ℚ)/1900000000) := by
  apply sievedSlot (N := 4) ({} : Finset ℕ) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next61 {q : ℕ} (good : Good 397 q) (div : 61 ∣ q+1) :
    beta q ≤ ((776750881 : ℚ)/775000000) := by
  apply sievedSlot (N := 15) ({11} : Finset ℕ) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next73 {q : ℕ} (good : Good 397 q) (div : 73 ∣ q+1) :
    beta q ≤ ((3704531 : ℚ)/3700000) := by
  apply sievedSlot (N := 23) ({5,11} : Finset ℕ) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next103 {q : ℕ} (good : Good 397 q) (div : 103 ∣ q+1) :
    beta q ≤ ((10413610133 : ℚ)/10400000000) := by
  apply sievedSlot (N := 15) ({5,11} : Finset ℕ) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next127 {q : ℕ} (good : Good 397 q) (div : 127 ∣ q+1) :
    beta q ≤ ((12808233083 : ℚ)/12800000000) := by
  apply sievedSlot (N := 25) ({5,11} : Finset ℕ) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next181 {q : ℕ} (good : Good 397 q) (div : 181 ∣ q+1) :
    beta q ≤ ((2603596129 : ℚ)/2600000000) := by
  apply sievedSlot (N := 8) ({19} : Finset ℕ) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next199 {q : ℕ} (good : Good 397 q) (div : 199 ∣ q+1) :
    beta q ≤ ((2500785439 : ℚ)/2500000000) := by
  apply sievedSlot (N := 32) ({5,7,23,37} : Finset ℕ) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next487 {q : ℕ} (good : Good 397 q) (div : 487 ∣ q+1) :
    beta q ≤ ((76265661 : ℚ)/76250000) := by
  apply sievedSlot (N := 20) ({5,7,17} : Finset ℕ) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next499 {q : ℕ} (good : Good 397 q) (div : 499 ∣ q+1) :
    beta q ≤ ((6259856697 : ℚ)/6250000000) := by
  apply sievedSlot (N := 3) ({} : Finset ℕ) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next823 {q : ℕ} (good : Good 397 q) (div : 823 ∣ q+1) :
    beta q ≤ ((41203851359 : ℚ)/41200000000) := by
  apply sievedSlot (N := 26) ({5,29,41,109} : Finset ℕ) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next853 {q : ℕ} (good : Good 397 q) (div : 853 ∣ q+1) :
    beta q ≤ ((2440715343 : ℚ)/2440000000) := by
  apply sievedSlot (N := 8) ({5} : Finset ℕ) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next997 {q : ℕ} (good : Good 397 q) (div : 997 ∣ q+1) :
    beta q ≤ ((99857233879 : ℚ)/99800000000) := by
  apply sievedSlot (N := 4) ({} : Finset ℕ) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next1021 {q : ℕ} (good : Good 397 q) (div : 1021 ∣ q+1) :
    beta q ≤ ((102225030639 : ℚ)/102200000000) := by
  apply sievedSlot (N := 8) ({13} : Finset ℕ) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next1249 {q : ℕ} (good : Good 397 q) (div : 1249 ∣ q+1) :
    beta q ≤ ((62505004711 : ℚ)/62500000000) := by
  apply sievedSlot (N := 20) ({5,11,97} : Finset ℕ) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next1279 {q : ℕ} (good : Good 397 q) (div : 1279 ∣ q+1) :
    beta q ≤ ((128081366037 : ℚ)/128000000000) := by
  apply sievedSlot (N := 3) ({} : Finset ℕ) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next1459 {q : ℕ} (good : Good 397 q) (div : 1459 ∣ q+1) :
    beta q ≤ ((73026164177 : ℚ)/73000000000) := by
  apply sievedSlot (N := 4) ({} : Finset ℕ) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next1777 {q : ℕ} (good : Good 397 q) (div : 1777 ∣ q+1) :
    beta q ≤ ((555669677 : ℚ)/555625000) := by
  apply sievedSlot (N := 14) ({5,11} : Finset ℕ) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next1993 {q : ℕ} (good : Good 397 q) (div : 1993 ∣ q+1) :
    beta q ≤ ((49853573641 : ℚ)/49850000000) := by
  apply sievedSlot (N := 14) ({5,107} : Finset ℕ) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next1999 {q : ℕ} (good : Good 397 q) (div : 1999 ∣ q+1) :
    beta q ≤ ((10001250873 : ℚ)/10000000000) := by
  apply sievedSlot (N := 8) ({7} : Finset ℕ) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next2539 {q : ℕ} (good : Good 397 q) (div : 2539 ∣ q+1) :
    beta q ≤ ((254053881173 : ℚ)/254000000000) := by
  apply sievedSlot (N := 4) ({} : Finset ℕ) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next2557 {q : ℕ} (good : Good 397 q) (div : 2557 ∣ q+1) :
    beta q ≤ ((255862540819 : ℚ)/255800000000) := by
  apply sievedSlot (N := 4) ({} : Finset ℕ) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next2917 {q : ℕ} (good : Good 397 q) (div : 2917 ∣ q+1) :
    beta q ≤ ((291804548197 : ℚ)/291800000000) := by
  apply sievedSlot (N := 44) ({5,19,97,149,227,269} : Finset ℕ) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next4999 {q : ℕ} (good : Good 397 q) (div : 4999 ∣ q+1) :
    beta q ≤ ((250002634471 : ℚ)/250000000000) := by
  apply sievedSlot (N := 38) ({5,7,11,13,23,347} : Finset ℕ) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next5077 {q : ℕ} (good : Good 397 q) (div : 5077 ∣ q+1) :
    beta q ≤ ((507807698401 : ℚ)/507800000000) := by
  apply sievedSlot (N := 26) ({5,11,17,59} : Finset ℕ) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next5113 {q : ℕ} (good : Good 397 q) (div : 5113 ∣ q+1) :
    beta q ≤ ((511425007737 : ℚ)/511400000000) := by
  apply sievedSlot (N := 8) ({5} : Finset ℕ) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next5119 {q : ℕ} (good : Good 397 q) (div : 5119 ∣ q+1) :
    beta q ≤ ((128001316779 : ℚ)/128000000000) := by
  apply sievedSlot (N := 38) ({5,7,17,29,31,37} : Finset ℕ) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem slot13 {q : ℕ} (good : Good 397 q) (div : 13 ∣ q+1) :
    beta q ≤ ((101103011 : ℚ)/100000000) := by
  apply sievedSlot (N := 15) ({} : Finset ℕ) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem slot19 {q : ℕ} (good : Good 397 q) (div : 19 ∣ q+1) :
    beta q ≤ ((52118541 : ℚ)/50000000) := by
  apply sievedSlot (N := 3) ({} : Finset ℕ) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem slot31 {q : ℕ} (good : Good 397 q) (div : 31 ∣ q+1) :
    beta q ≤ ((12733621 : ℚ)/12500000) := by
  apply sievedSlot (N := 4) ({} : Finset ℕ) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem edge {q r : ℕ} (gq : Good 397 q) (gr : Good 397 r) (div : r∣q+1) :
    (1+1/(r:ℚ))*beta q ≤ beta r := by
  have hq := gq.1
  have hr := gr.1
  by_cases eq37 : r=37
  · subst r
    calc (1+1/(37:ℚ))*beta q ≤ (1+1/(37:ℚ))*((1928386017 : ℚ)/1900000000) :=
           mul_le_mul_of_nonneg_left (next37 gq div) (by positivity)
         _ ≤ beta 37 := by decide +kernel
  by_cases eq61 : r=61
  · subst r
    calc (1+1/(61:ℚ))*beta q ≤ (1+1/(61:ℚ))*((776750881 : ℚ)/775000000) :=
           mul_le_mul_of_nonneg_left (next61 gq div) (by positivity)
         _ ≤ beta 61 := by decide +kernel
  by_cases eq73 : r=73
  · subst r
    calc (1+1/(73:ℚ))*beta q ≤ (1+1/(73:ℚ))*((3704531 : ℚ)/3700000) :=
           mul_le_mul_of_nonneg_left (next73 gq div) (by positivity)
         _ ≤ beta 73 := by decide +kernel
  by_cases eq103 : r=103
  · subst r
    calc (1+1/(103:ℚ))*beta q ≤ (1+1/(103:ℚ))*((10413610133 : ℚ)/10400000000) :=
           mul_le_mul_of_nonneg_left (next103 gq div) (by positivity)
         _ ≤ beta 103 := by decide +kernel
  by_cases eq127 : r=127
  · subst r
    calc (1+1/(127:ℚ))*beta q ≤ (1+1/(127:ℚ))*((12808233083 : ℚ)/12800000000) :=
           mul_le_mul_of_nonneg_left (next127 gq div) (by positivity)
         _ ≤ beta 127 := by decide +kernel
  by_cases eq181 : r=181
  · subst r
    calc (1+1/(181:ℚ))*beta q ≤ (1+1/(181:ℚ))*((2603596129 : ℚ)/2600000000) :=
           mul_le_mul_of_nonneg_left (next181 gq div) (by positivity)
         _ ≤ beta 181 := by decide +kernel
  by_cases eq199 : r=199
  · subst r
    calc (1+1/(199:ℚ))*beta q ≤ (1+1/(199:ℚ))*((2500785439 : ℚ)/2500000000) :=
           mul_le_mul_of_nonneg_left (next199 gq div) (by positivity)
         _ ≤ beta 199 := by decide +kernel
  by_cases eq487 : r=487
  · subst r
    calc (1+1/(487:ℚ))*beta q ≤ (1+1/(487:ℚ))*((76265661 : ℚ)/76250000) :=
           mul_le_mul_of_nonneg_left (next487 gq div) (by positivity)
         _ ≤ beta 487 := by decide +kernel
  by_cases eq499 : r=499
  · subst r
    calc (1+1/(499:ℚ))*beta q ≤ (1+1/(499:ℚ))*((6259856697 : ℚ)/6250000000) :=
           mul_le_mul_of_nonneg_left (next499 gq div) (by positivity)
         _ ≤ beta 499 := by decide +kernel
  by_cases eq823 : r=823
  · subst r
    calc (1+1/(823:ℚ))*beta q ≤ (1+1/(823:ℚ))*((41203851359 : ℚ)/41200000000) :=
           mul_le_mul_of_nonneg_left (next823 gq div) (by positivity)
         _ ≤ beta 823 := by decide +kernel
  by_cases eq853 : r=853
  · subst r
    calc (1+1/(853:ℚ))*beta q ≤ (1+1/(853:ℚ))*((2440715343 : ℚ)/2440000000) :=
           mul_le_mul_of_nonneg_left (next853 gq div) (by positivity)
         _ ≤ beta 853 := by decide +kernel
  by_cases eq997 : r=997
  · subst r
    calc (1+1/(997:ℚ))*beta q ≤ (1+1/(997:ℚ))*((99857233879 : ℚ)/99800000000) :=
           mul_le_mul_of_nonneg_left (next997 gq div) (by positivity)
         _ ≤ beta 997 := by decide +kernel
  by_cases eq1021 : r=1021
  · subst r
    calc (1+1/(1021:ℚ))*beta q ≤ (1+1/(1021:ℚ))*((102225030639 : ℚ)/102200000000) :=
           mul_le_mul_of_nonneg_left (next1021 gq div) (by positivity)
         _ ≤ beta 1021 := by decide +kernel
  by_cases eq1249 : r=1249
  · subst r
    calc (1+1/(1249:ℚ))*beta q ≤ (1+1/(1249:ℚ))*((62505004711 : ℚ)/62500000000) :=
           mul_le_mul_of_nonneg_left (next1249 gq div) (by positivity)
         _ ≤ beta 1249 := by decide +kernel
  by_cases eq1279 : r=1279
  · subst r
    calc (1+1/(1279:ℚ))*beta q ≤ (1+1/(1279:ℚ))*((128081366037 : ℚ)/128000000000) :=
           mul_le_mul_of_nonneg_left (next1279 gq div) (by positivity)
         _ ≤ beta 1279 := by decide +kernel
  by_cases eq1459 : r=1459
  · subst r
    calc (1+1/(1459:ℚ))*beta q ≤ (1+1/(1459:ℚ))*((73026164177 : ℚ)/73000000000) :=
           mul_le_mul_of_nonneg_left (next1459 gq div) (by positivity)
         _ ≤ beta 1459 := by decide +kernel
  by_cases eq1777 : r=1777
  · subst r
    calc (1+1/(1777:ℚ))*beta q ≤ (1+1/(1777:ℚ))*((555669677 : ℚ)/555625000) :=
           mul_le_mul_of_nonneg_left (next1777 gq div) (by positivity)
         _ ≤ beta 1777 := by decide +kernel
  by_cases eq1993 : r=1993
  · subst r
    calc (1+1/(1993:ℚ))*beta q ≤ (1+1/(1993:ℚ))*((49853573641 : ℚ)/49850000000) :=
           mul_le_mul_of_nonneg_left (next1993 gq div) (by positivity)
         _ ≤ beta 1993 := by decide +kernel
  by_cases eq1999 : r=1999
  · subst r
    calc (1+1/(1999:ℚ))*beta q ≤ (1+1/(1999:ℚ))*((10001250873 : ℚ)/10000000000) :=
           mul_le_mul_of_nonneg_left (next1999 gq div) (by positivity)
         _ ≤ beta 1999 := by decide +kernel
  by_cases eq2539 : r=2539
  · subst r
    calc (1+1/(2539:ℚ))*beta q ≤ (1+1/(2539:ℚ))*((254053881173 : ℚ)/254000000000) :=
           mul_le_mul_of_nonneg_left (next2539 gq div) (by positivity)
         _ ≤ beta 2539 := by decide +kernel
  by_cases eq2557 : r=2557
  · subst r
    calc (1+1/(2557:ℚ))*beta q ≤ (1+1/(2557:ℚ))*((255862540819 : ℚ)/255800000000) :=
           mul_le_mul_of_nonneg_left (next2557 gq div) (by positivity)
         _ ≤ beta 2557 := by decide +kernel
  by_cases eq2917 : r=2917
  · subst r
    calc (1+1/(2917:ℚ))*beta q ≤ (1+1/(2917:ℚ))*((291804548197 : ℚ)/291800000000) :=
           mul_le_mul_of_nonneg_left (next2917 gq div) (by positivity)
         _ ≤ beta 2917 := by decide +kernel
  by_cases eq4999 : r=4999
  · subst r
    calc (1+1/(4999:ℚ))*beta q ≤ (1+1/(4999:ℚ))*((250002634471 : ℚ)/250000000000) :=
           mul_le_mul_of_nonneg_left (next4999 gq div) (by positivity)
         _ ≤ beta 4999 := by decide +kernel
  by_cases eq5077 : r=5077
  · subst r
    calc (1+1/(5077:ℚ))*beta q ≤ (1+1/(5077:ℚ))*((507807698401 : ℚ)/507800000000) :=
           mul_le_mul_of_nonneg_left (next5077 gq div) (by positivity)
         _ ≤ beta 5077 := by decide +kernel
  by_cases eq5113 : r=5113
  · subst r
    calc (1+1/(5113:ℚ))*beta q ≤ (1+1/(5113:ℚ))*((511425007737 : ℚ)/511400000000) :=
           mul_le_mul_of_nonneg_left (next5113 gq div) (by positivity)
         _ ≤ beta 5113 := by decide +kernel
  by_cases eq5119 : r=5119
  · subst r
    calc (1+1/(5119:ℚ))*beta q ≤ (1+1/(5119:ℚ))*((128001316779 : ℚ)/128000000000) :=
           mul_le_mul_of_nonneg_left (next5119 gq div) (by positivity)
         _ ≤ beta 5119 := by decide +kernel
  rw [show beta r=B r by simp [beta,eq37,eq61,eq73,eq103,eq127,eq181,eq199,eq487,eq499,eq823,eq853,eq997,eq1021,eq1249,eq1279,eq1459,eq1777,eq1993,eq1999,eq2539,eq2557,eq2917,eq4999,eq5077,eq5113,eq5119]]
  have grow := two_mul_le gr.2.2.2.2 (by omega) gq.2.2.2.2 (by omega) div
  exact (mul_le_mul_of_nonneg_left (upper q (by omega)) (by positivity)).trans (B_step (by omega) grow)
theorem slot {q r : ℕ} (gq : Good 397 q) (hr : r∈({13,19,31} : Finset ℕ)) (div : r∣q+1) :
    beta q ≤ price r := by
  simp only [mem_insert,mem_singleton] at hr
  rcases hr with rfl|rfl|rfl
  · simpa [price] using slot13 gq div
  · simpa [price] using slot19 gq div
  · simpa [price] using slot31 gq div
theorem small_cover (i j : ℕ) (hi : i∈range 21) (hj : j∈range 9)
    (good : Good 397 (2^i*5^j-1)) (le : 2^i*5^j-1 ≤ 1048576) (pos : 0 < i) :
    2^i*5^j-1∈smallRoots := by
  exact smooth_candidates hi hj good le pos
theorem final_comparison :
    (1+1/(2:ℚ)^79)*(1+1/(5:ℚ)^41)*(∏ q∈known,(1+1/(q:ℚ)))*
    (∏ r∈({13,19,31}:Finset ℕ),price r)*(∏ q∈smallRoots,beta q)*
    (1/(1-(173:ℚ)/1048576)) < 2 := by decide +kernel
end OddFivePotential.Exclude397

/- Finite path and smooth-root bounds when 499 is absent. -/

namespace OddFivePotential.Exclude499
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_step two_mul_le one_add_le_B)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def beta (q : ℕ) : ℚ := if q=37 then ((52126201 : ℚ)/50000000) else if q=61 then ((20375587 : ℚ)/20000000) else if q=73 then ((101508917 : ℚ)/100000000) else if q=103 then ((101103011 : ℚ)/100000000) else if q=127 then ((4034673 : ℚ)/4000000) else if q=199 then ((100791937 : ℚ)/100000000) else if q=397 then ((100287977 : ℚ)/100000000) else if q=487 then ((156603 : ℚ)/156250) else if q=823 then ((50065433 : ℚ)/50000000) else if q=1021 then ((100122459 : ℚ)/100000000) else if q=1249 then ((50044039 : ℚ)/50000000) else if q=1777 then ((312701 : ℚ)/312500) else if q=1999 then ((5003127 : ℚ)/5000000) else B q
def price (q : ℕ) : ℚ := if q=13 then ((91 : ℚ)/90) else if q=19 then ((52126201 : ℚ)/50000000) else if q=31 then ((20375587 : ℚ)/20000000) else (1:ℚ)
def smallRoots : Finset ℕ := allRoots.erase 499

theorem upper (r : ℕ) (_hr : 2≤r) : beta r ≤ B r := by
  by_cases eq37 : r=37
  · subst r
    decide +kernel
  by_cases eq61 : r=61
  · subst r
    decide +kernel
  by_cases eq73 : r=73
  · subst r
    decide +kernel
  by_cases eq103 : r=103
  · subst r
    decide +kernel
  by_cases eq127 : r=127
  · subst r
    decide +kernel
  by_cases eq199 : r=199
  · subst r
    decide +kernel
  by_cases eq397 : r=397
  · subst r
    decide +kernel
  by_cases eq487 : r=487
  · subst r
    decide +kernel
  by_cases eq823 : r=823
  · subst r
    decide +kernel
  by_cases eq1021 : r=1021
  · subst r
    decide +kernel
  by_cases eq1249 : r=1249
  · subst r
    decide +kernel
  by_cases eq1777 : r=1777
  · subst r
    decide +kernel
  by_cases eq1999 : r=1999
  · subst r
    decide +kernel
  simp [beta,eq37,eq61,eq73,eq103,eq127,eq199,eq397,eq487,eq823,eq1021,eq1249,eq1777,eq1999]
theorem lower (r : ℕ) (hr : 2≤r) : 1+1/(r:ℚ) ≤ beta r := by
  by_cases eq37 : r=37
  · subst r
    decide +kernel
  by_cases eq61 : r=61
  · subst r
    decide +kernel
  by_cases eq73 : r=73
  · subst r
    decide +kernel
  by_cases eq103 : r=103
  · subst r
    decide +kernel
  by_cases eq127 : r=127
  · subst r
    decide +kernel
  by_cases eq199 : r=199
  · subst r
    decide +kernel
  by_cases eq397 : r=397
  · subst r
    decide +kernel
  by_cases eq487 : r=487
  · subst r
    decide +kernel
  by_cases eq823 : r=823
  · subst r
    decide +kernel
  by_cases eq1021 : r=1021
  · subst r
    decide +kernel
  by_cases eq1249 : r=1249
  · subst r
    decide +kernel
  by_cases eq1777 : r=1777
  · subst r
    decide +kernel
  by_cases eq1999 : r=1999
  · subst r
    decide +kernel
  simp only [beta,if_neg eq37,if_neg eq61,if_neg eq73,if_neg eq103,if_neg eq127,if_neg eq199,if_neg eq397,if_neg eq487,if_neg eq823,if_neg eq1021,if_neg eq1249,if_neg eq1777,if_neg eq1999]
  exact one_add_le_B hr
private theorem next37 {q : ℕ} (good : Good 499 q) (div : 37 ∣ q+1) :
    beta q ≤ ((1928669437 : ℚ)/1900000000) := by
  apply slotCheck (N := 4) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next61 {q : ℕ} (good : Good 499 q) (div : 61 ∣ q+1) :
    beta q ≤ ((40093897 : ℚ)/40000000) := by
  apply slotCheck (N := 14) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next73 {q : ℕ} (good : Good 499 q) (div : 73 ∣ q+1) :
    beta q ≤ ((7410150941 : ℚ)/7400000000) := by
  apply slotCheck (N := 20) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next103 {q : ℕ} (good : Good 499 q) (div : 103 ∣ q+1) :
    beta q ≤ ((10413610133 : ℚ)/10400000000) := by
  apply slotCheck (N := 15) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next127 {q : ℕ} (good : Good 499 q) (div : 127 ∣ q+1) :
    beta q ≤ ((512403471 : ℚ)/512000000) := by
  apply slotCheck (N := 20) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next199 {q : ℕ} (good : Good 499 q) (div : 199 ∣ q+1) :
    beta q ≤ ((20057595463 : ℚ)/20000000000) := by
  apply slotCheck (N := 4) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next397 {q : ℕ} (good : Good 499 q) (div : 397 ∣ q+1) :
    beta q ≤ ((39814326869 : ℚ)/39800000000) := by
  apply slotCheck (N := 14) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next487 {q : ℕ} (good : Good 499 q) (div : 487 ∣ q+1) :
    beta q ≤ ((76265661 : ℚ)/76250000) := by
  apply slotCheck (N := 20) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next823 {q : ℕ} (good : Good 499 q) (div : 823 ∣ q+1) :
    beta q ≤ ((41203851359 : ℚ)/41200000000) := by
  apply sievedSlot (N := 26) ({5,29,41,109} : Finset ℕ) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next1021 {q : ℕ} (good : Good 499 q) (div : 1021 ∣ q+1) :
    beta q ≤ ((102225030639 : ℚ)/102200000000) := by
  apply slotCheck (N := 8) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next1249 {q : ℕ} (good : Good 499 q) (div : 1249 ∣ q+1) :
    beta q ≤ ((62505004711 : ℚ)/62500000000) := by
  apply sievedSlot (N := 20) ({5,11,97} : Finset ℕ) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next1777 {q : ℕ} (good : Good 499 q) (div : 1777 ∣ q+1) :
    beta q ≤ ((555669677 : ℚ)/555625000) := by
  apply sievedSlot (N := 14) ({5,11} : Finset ℕ) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem next1999 {q : ℕ} (good : Good 499 q) (div : 1999 ∣ q+1) :
    beta q ≤ ((10001250873 : ℚ)/10000000000) := by
  apply sievedSlot (N := 8) ({7} : Finset ℕ) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem slot13 {q : ℕ} (good : Good 499 q) (div : 13 ∣ q+1) :
    beta q ≤ ((91 : ℚ)/90) := by
  apply slotCheck (N := 14) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem slot19 {q : ℕ} (good : Good 499 q) (div : 19 ∣ q+1) :
    beta q ≤ ((52126201 : ℚ)/50000000) := by
  apply slotCheck (N := 3) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem slot31 {q : ℕ} (good : Good 499 q) (div : 31 ∣ q+1) :
    beta q ≤ ((20375587 : ℚ)/20000000) := by
  apply slotCheck (N := 4) upper _ _ _ good div
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem edge {q r : ℕ} (gq : Good 499 q) (gr : Good 499 r) (div : r∣q+1) :
    (1+1/(r:ℚ))*beta q ≤ beta r := by
  have hq := gq.1
  have hr := gr.1
  by_cases eq37 : r=37
  · subst r
    calc (1+1/(37:ℚ))*beta q ≤ (1+1/(37:ℚ))*((1928669437 : ℚ)/1900000000) :=
           mul_le_mul_of_nonneg_left (next37 gq div) (by positivity)
         _ ≤ beta 37 := by decide +kernel
  by_cases eq61 : r=61
  · subst r
    calc (1+1/(61:ℚ))*beta q ≤ (1+1/(61:ℚ))*((40093897 : ℚ)/40000000) :=
           mul_le_mul_of_nonneg_left (next61 gq div) (by positivity)
         _ ≤ beta 61 := by decide +kernel
  by_cases eq73 : r=73
  · subst r
    calc (1+1/(73:ℚ))*beta q ≤ (1+1/(73:ℚ))*((7410150941 : ℚ)/7400000000) :=
           mul_le_mul_of_nonneg_left (next73 gq div) (by positivity)
         _ ≤ beta 73 := by decide +kernel
  by_cases eq103 : r=103
  · subst r
    calc (1+1/(103:ℚ))*beta q ≤ (1+1/(103:ℚ))*((10413610133 : ℚ)/10400000000) :=
           mul_le_mul_of_nonneg_left (next103 gq div) (by positivity)
         _ ≤ beta 103 := by decide +kernel
  by_cases eq127 : r=127
  · subst r
    calc (1+1/(127:ℚ))*beta q ≤ (1+1/(127:ℚ))*((512403471 : ℚ)/512000000) :=
           mul_le_mul_of_nonneg_left (next127 gq div) (by positivity)
         _ ≤ beta 127 := by decide +kernel
  by_cases eq199 : r=199
  · subst r
    calc (1+1/(199:ℚ))*beta q ≤ (1+1/(199:ℚ))*((20057595463 : ℚ)/20000000000) :=
           mul_le_mul_of_nonneg_left (next199 gq div) (by positivity)
         _ ≤ beta 199 := by decide +kernel
  by_cases eq397 : r=397
  · subst r
    calc (1+1/(397:ℚ))*beta q ≤ (1+1/(397:ℚ))*((39814326869 : ℚ)/39800000000) :=
           mul_le_mul_of_nonneg_left (next397 gq div) (by positivity)
         _ ≤ beta 397 := by decide +kernel
  by_cases eq487 : r=487
  · subst r
    calc (1+1/(487:ℚ))*beta q ≤ (1+1/(487:ℚ))*((76265661 : ℚ)/76250000) :=
           mul_le_mul_of_nonneg_left (next487 gq div) (by positivity)
         _ ≤ beta 487 := by decide +kernel
  by_cases eq823 : r=823
  · subst r
    calc (1+1/(823:ℚ))*beta q ≤ (1+1/(823:ℚ))*((41203851359 : ℚ)/41200000000) :=
           mul_le_mul_of_nonneg_left (next823 gq div) (by positivity)
         _ ≤ beta 823 := by decide +kernel
  by_cases eq1021 : r=1021
  · subst r
    calc (1+1/(1021:ℚ))*beta q ≤ (1+1/(1021:ℚ))*((102225030639 : ℚ)/102200000000) :=
           mul_le_mul_of_nonneg_left (next1021 gq div) (by positivity)
         _ ≤ beta 1021 := by decide +kernel
  by_cases eq1249 : r=1249
  · subst r
    calc (1+1/(1249:ℚ))*beta q ≤ (1+1/(1249:ℚ))*((62505004711 : ℚ)/62500000000) :=
           mul_le_mul_of_nonneg_left (next1249 gq div) (by positivity)
         _ ≤ beta 1249 := by decide +kernel
  by_cases eq1777 : r=1777
  · subst r
    calc (1+1/(1777:ℚ))*beta q ≤ (1+1/(1777:ℚ))*((555669677 : ℚ)/555625000) :=
           mul_le_mul_of_nonneg_left (next1777 gq div) (by positivity)
         _ ≤ beta 1777 := by decide +kernel
  by_cases eq1999 : r=1999
  · subst r
    calc (1+1/(1999:ℚ))*beta q ≤ (1+1/(1999:ℚ))*((10001250873 : ℚ)/10000000000) :=
           mul_le_mul_of_nonneg_left (next1999 gq div) (by positivity)
         _ ≤ beta 1999 := by decide +kernel
  rw [show beta r=B r by simp [beta,eq37,eq61,eq73,eq103,eq127,eq199,eq397,eq487,eq823,eq1021,eq1249,eq1777,eq1999]]
  have grow := two_mul_le gr.2.2.2.2 (by omega) gq.2.2.2.2 (by omega) div
  exact (mul_le_mul_of_nonneg_left (upper q (by omega)) (by positivity)).trans (B_step (by omega) grow)
theorem slot {q r : ℕ} (gq : Good 499 q) (hr : r∈({13,19,31} : Finset ℕ)) (div : r∣q+1) :
    beta q ≤ price r := by
  simp only [mem_insert,mem_singleton] at hr
  rcases hr with rfl|rfl|rfl
  · simpa [price] using slot13 gq div
  · simpa [price] using slot19 gq div
  · simpa [price] using slot31 gq div
theorem small_cover (i j : ℕ) (hi : i∈range 21) (hj : j∈range 9)
    (good : Good 499 (2^i*5^j-1)) (le : 2^i*5^j-1 ≤ 1048576) (pos : 0 < i) :
    2^i*5^j-1∈smallRoots := by
  exact smooth_candidates hi hj good le pos
theorem final_comparison :
    (1+1/(2:ℚ)^79)*(1+1/(5:ℚ)^41)*(∏ q∈known,(1+1/(q:ℚ)))*
    (∏ r∈({13,19,31}:Finset ℕ),price r)*(∏ q∈smallRoots,beta q)*
    (1/(1-(173:ℚ)/1048576)) < 2 := by decide +kernel
end OddFivePotential.Exclude499

/- Eight additional prime divisors in the repeated-five branch of Erdős 1052. -/

namespace OddFivePotential
open Finset UnitaryForest

private theorem forced37 {a e : ℕ} {P : Finset ℕ} (h : Branch a e P)
    (ha : 79 ≤ a) (he : 41 ≤ e) : 37 ∈ P := by
  apply forced_from_weights (β := Exclude37.beta) (price := Exclude37.price)
    (smallRoots := Exclude37.smallRoots) h ha he Exclude37.upper Exclude37.lower
    Exclude37.edge Exclude37.slot _ Exclude37.small_cover _ Exclude37.final_comparison
  · decide +kernel
  · decide +kernel

private theorem forced61 {a e : ℕ} {P : Finset ℕ} (h : Branch a e P)
    (ha : 79 ≤ a) (he : 41 ≤ e) : 61 ∈ P := by
  apply forced_from_weights (β := Exclude61.beta) (price := Exclude61.price)
    (smallRoots := Exclude61.smallRoots) h ha he Exclude61.upper Exclude61.lower
    Exclude61.edge Exclude61.slot _ Exclude61.small_cover _ Exclude61.final_comparison
  · decide +kernel
  · decide +kernel

private theorem forced73 {a e : ℕ} {P : Finset ℕ} (h : Branch a e P)
    (ha : 79 ≤ a) (he : 41 ≤ e) : 73 ∈ P := by
  apply forced_from_weights (β := Exclude73.beta) (price := Exclude73.price)
    (smallRoots := Exclude73.smallRoots) h ha he Exclude73.upper Exclude73.lower
    Exclude73.edge Exclude73.slot _ Exclude73.small_cover _ Exclude73.final_comparison
  · decide +kernel
  · decide +kernel

private theorem forced103 {a e : ℕ} {P : Finset ℕ} (h : Branch a e P)
    (ha : 79 ≤ a) (he : 41 ≤ e) : 103 ∈ P := by
  apply forced_from_weights (β := Exclude103.beta) (price := Exclude103.price)
    (smallRoots := Exclude103.smallRoots) h ha he Exclude103.upper Exclude103.lower
    Exclude103.edge Exclude103.slot _ Exclude103.small_cover _ Exclude103.final_comparison
  · decide +kernel
  · decide +kernel

private theorem forced127 {a e : ℕ} {P : Finset ℕ} (h : Branch a e P)
    (ha : 79 ≤ a) (he : 41 ≤ e) : 127 ∈ P := by
  apply forced_from_weights (β := Exclude127.beta) (price := Exclude127.price)
    (smallRoots := Exclude127.smallRoots) h ha he Exclude127.upper Exclude127.lower
    Exclude127.edge Exclude127.slot _ Exclude127.small_cover _ Exclude127.final_comparison
  · decide +kernel
  · decide +kernel

private theorem forced199 {a e : ℕ} {P : Finset ℕ} (h : Branch a e P)
    (ha : 79 ≤ a) (he : 41 ≤ e) : 199 ∈ P := by
  apply forced_from_weights (β := Exclude199.beta) (price := Exclude199.price)
    (smallRoots := Exclude199.smallRoots) h ha he Exclude199.upper Exclude199.lower
    Exclude199.edge Exclude199.slot _ Exclude199.small_cover _ Exclude199.final_comparison
  · decide +kernel
  · decide +kernel

private theorem forced397 {a e : ℕ} {P : Finset ℕ} (h : Branch a e P)
    (ha : 79 ≤ a) (he : 41 ≤ e) : 397 ∈ P := by
  apply forced_from_weights (β := Exclude397.beta) (price := Exclude397.price)
    (smallRoots := Exclude397.smallRoots) h ha he Exclude397.upper Exclude397.lower
    Exclude397.edge Exclude397.slot _ Exclude397.small_cover _ Exclude397.final_comparison
  · decide +kernel
  · decide +kernel

private theorem forced499 {a e : ℕ} {P : Finset ℕ} (h : Branch a e P)
    (ha : 79 ≤ a) (he : 41 ≤ e) : 499 ∈ P := by
  apply forced_from_weights (β := Exclude499.beta) (price := Exclude499.price)
    (smallRoots := Exclude499.smallRoots) h ha he Exclude499.upper Exclude499.lower
    Exclude499.edge Exclude499.slot _ Exclude499.small_cover _ Exclude499.final_comparison
  · decide +kernel
  · decide +kernel

theorem eight_in_support {a e : ℕ} {P : Finset ℕ} (h : Branch a e P)
    (ha : 79 ≤ a) (he : 41 ≤ e) : ({37,61,73,103,127,199,397,499} : Finset ℕ) ⊆ P := by
  intro p hp
  simp only [mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact forced37 h ha he
  · exact forced61 h ha he
  · exact forced73 h ha he
  · exact forced103 h ha he
  · exact forced127 h ha he
  · exact forced199 h ha he
  · exact forced397 h ha he
  · exact forced499 h ha he

/-- The powers of 2 and 5 can vary independently above their stated thresholds. -/
theorem eight_prime_divisors {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5)
    (ha : 79 ≤ padicValNat 2 n) (he : 41 ≤ n.factorization 5)
    (no3 : ∀ p∈n.primeFactors, p≠2 → p≠5 → ¬3∣p+1)
    (fixed : ({3,7,13,19,31,79,157,313} : Finset ℕ) ⊆ n.primeFactors)
    (no313 : ∀ p∈n.primeFactors, p≠2 → p≠5 → ¬313∣p+1) :
    ({37,61,73,103,127,199,397,499} : Finset ℕ) ⊆ n.primeFactors := by
  have all := eight_in_support (branch_of_unitary hn rep no3 fixed no313) ha he
  intro p hp
  exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (all hp)).1

end OddFivePotential

/- Numerical Pratt certificates for three seed primes and the necessary subcertificates. -/
namespace SeedBounds

private theorem divisor_in_list {q : ℕ} (hq : q.Prime) (l : List ℕ)
    (h : ∀ r ∈ l, r.Prime) (hd : q ∣ l.prod) : q ∈ l := by
  induction l with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons r l ih =>
    rcases hq.dvd_mul.mp hd with hr | ht
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (h r (by simp))).mp hr))
    · exact List.mem_cons_of_mem _ (ih (fun s hs => h s (List.mem_cons_of_mem _ hs)) ht)

theorem prime121369 : Nat.Prime 121369 := by
  apply lucas_primality 121369 7
  · change (7 : ZMod 121369) ^ 121368 = 1
    reduce_mod_char
  intro q hq hd
  have H := divisor_in_list hq [2, 2, 2, 3, 13, 389] (by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at H
  rcases H with rfl | rfl | rfl | rfl | rfl | rfl
  · change (7 : ZMod 121369) ^ 60684 ≠ 1
    reduce_mod_char; decide
  · change (7 : ZMod 121369) ^ 60684 ≠ 1
    reduce_mod_char; decide
  · change (7 : ZMod 121369) ^ 60684 ≠ 1
    reduce_mod_char; decide
  · change (7 : ZMod 121369) ^ 40456 ≠ 1
    reduce_mod_char; decide
  · change (7 : ZMod 121369) ^ 9336 ≠ 1
    reduce_mod_char; decide
  · change (7 : ZMod 121369) ^ 312 ≠ 1
    reduce_mod_char; decide

theorem prime22366891 : Nat.Prime 22366891 := by
  apply lucas_primality 22366891 3
  · change (3 : ZMod 22366891) ^ 22366890 = 1
    reduce_mod_char
  intro q hq hd
  have H := divisor_in_list hq [2, 3, 3, 5, 7, 13, 2731] (by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at H
  rcases H with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (3 : ZMod 22366891) ^ 11183445 ≠ 1
    reduce_mod_char; decide
  · change (3 : ZMod 22366891) ^ 7455630 ≠ 1
    reduce_mod_char; decide
  · change (3 : ZMod 22366891) ^ 7455630 ≠ 1
    reduce_mod_char; decide
  · change (3 : ZMod 22366891) ^ 4473378 ≠ 1
    reduce_mod_char; decide
  · change (3 : ZMod 22366891) ^ 3195270 ≠ 1
    reduce_mod_char; decide
  · change (3 : ZMod 22366891) ^ 1720530 ≠ 1
    reduce_mod_char; decide
  · change (3 : ZMod 22366891) ^ 8190 ≠ 1
    reduce_mod_char; decide

theorem prime632133361 : Nat.Prime 632133361 := by
  apply lucas_primality 632133361 13
  · change (13 : ZMod 632133361) ^ 632133360 = 1
    reduce_mod_char
  intro q hq hd
  have H := divisor_in_list hq [2, 2, 2, 2, 3, 3, 5, 241, 3643] (by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at H
  rcases H with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (13 : ZMod 632133361) ^ 316066680 ≠ 1
    reduce_mod_char; decide
  · change (13 : ZMod 632133361) ^ 316066680 ≠ 1
    reduce_mod_char; decide
  · change (13 : ZMod 632133361) ^ 316066680 ≠ 1
    reduce_mod_char; decide
  · change (13 : ZMod 632133361) ^ 316066680 ≠ 1
    reduce_mod_char; decide
  · change (13 : ZMod 632133361) ^ 210711120 ≠ 1
    reduce_mod_char; decide
  · change (13 : ZMod 632133361) ^ 210711120 ≠ 1
    reduce_mod_char; decide
  · change (13 : ZMod 632133361) ^ 126426672 ≠ 1
    reduce_mod_char; decide
  · change (13 : ZMod 632133361) ^ 2622960 ≠ 1
    reduce_mod_char; decide
  · change (13 : ZMod 632133361) ^ 173520 ≠ 1
    reduce_mod_char; decide

theorem prime201487636602438195784363 : Nat.Prime 201487636602438195784363 := by
  apply lucas_primality 201487636602438195784363 3
  · change (3 : ZMod 201487636602438195784363) ^ 201487636602438195784362 = 1
    reduce_mod_char
  intro q hq hd
  have H := divisor_in_list hq [2, 3, 7, 79, 2731, 8191, 121369, 22366891] (by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime121369 | exact prime22366891 | norm_num) hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at H
  rcases H with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (3 : ZMod 201487636602438195784363) ^ 100743818301219097892181 ≠ 1
    reduce_mod_char; decide
  · change (3 : ZMod 201487636602438195784363) ^ 67162545534146065261454 ≠ 1
    reduce_mod_char; decide
  · change (3 : ZMod 201487636602438195784363) ^ 28783948086062599397766 ≠ 1
    reduce_mod_char; decide
  · change (3 : ZMod 201487636602438195784363) ^ 2550476412689091085878 ≠ 1
    reduce_mod_char; decide
  · change (3 : ZMod 201487636602438195784363) ^ 73777970194960891902 ≠ 1
    reduce_mod_char; decide
  · change (3 : ZMod 201487636602438195784363) ^ 24598661531246269782 ≠ 1
    reduce_mod_char; decide
  · change (3 : ZMod 201487636602438195784363) ^ 1660124385983555898 ≠ 1
    reduce_mod_char; decide
  · change (3 : ZMod 201487636602438195784363) ^ 9008298766352382 ≠ 1
    reduce_mod_char; decide

theorem prime4540209174185943679687695001 : Nat.Prime 4540209174185943679687695001 := by
  apply lucas_primality 4540209174185943679687695001 35
  · change (35 : ZMod 4540209174185943679687695001) ^ 4540209174185943679687695000 = 1
    reduce_mod_char
  intro q hq hd
  have H := divisor_in_list hq [2, 2, 2, 3, 5, 5, 5, 5, 11, 13, 41, 71, 241, 521, 9161, 632133361] (by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime632133361 | norm_num) hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at H
  rcases H with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (35 : ZMod 4540209174185943679687695001) ^ 2270104587092971839843847500 ≠ 1
    reduce_mod_char; decide
  · change (35 : ZMod 4540209174185943679687695001) ^ 2270104587092971839843847500 ≠ 1
    reduce_mod_char; decide
  · change (35 : ZMod 4540209174185943679687695001) ^ 2270104587092971839843847500 ≠ 1
    reduce_mod_char; decide
  · change (35 : ZMod 4540209174185943679687695001) ^ 1513403058061981226562565000 ≠ 1
    reduce_mod_char; decide
  · change (35 : ZMod 4540209174185943679687695001) ^ 908041834837188735937539000 ≠ 1
    reduce_mod_char; decide
  · change (35 : ZMod 4540209174185943679687695001) ^ 908041834837188735937539000 ≠ 1
    reduce_mod_char; decide
  · change (35 : ZMod 4540209174185943679687695001) ^ 908041834837188735937539000 ≠ 1
    reduce_mod_char; decide
  · change (35 : ZMod 4540209174185943679687695001) ^ 908041834837188735937539000 ≠ 1
    reduce_mod_char; decide
  · change (35 : ZMod 4540209174185943679687695001) ^ 412746288562358516335245000 ≠ 1
    reduce_mod_char; decide
  · change (35 : ZMod 4540209174185943679687695001) ^ 349246859552764898437515000 ≠ 1
    reduce_mod_char; decide
  · change (35 : ZMod 4540209174185943679687695001) ^ 110736809126486431211895000 ≠ 1
    reduce_mod_char; decide
  · change (35 : ZMod 4540209174185943679687695001) ^ 63946608087125967319545000 ≠ 1
    reduce_mod_char; decide
  · change (35 : ZMod 4540209174185943679687695001) ^ 18839042216539185392895000 ≠ 1
    reduce_mod_char; decide
  · change (35 : ZMod 4540209174185943679687695001) ^ 8714413002276283454295000 ≠ 1
    reduce_mod_char; decide
  · change (35 : ZMod 4540209174185943679687695001) ^ 495601918369822473495000 ≠ 1
    reduce_mod_char; decide
  · change (35 : ZMod 4540209174185943679687695001) ^ 7182359695434495000 ≠ 1
    reduce_mod_char; decide

theorem prime9080418348371887359375390001 : Nat.Prime 9080418348371887359375390001 := by
  apply lucas_primality 9080418348371887359375390001 23
  · change (23 : ZMod 9080418348371887359375390001) ^ 9080418348371887359375390000 = 1
    reduce_mod_char
  intro q hq hd
  have H := divisor_in_list hq [2, 2, 2, 2, 3, 5, 5, 5, 5, 11, 13, 41, 71, 241, 521, 9161, 632133361] (by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime632133361 | norm_num) hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at H
  rcases H with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (23 : ZMod 9080418348371887359375390001) ^ 4540209174185943679687695000 ≠ 1
    reduce_mod_char; decide
  · change (23 : ZMod 9080418348371887359375390001) ^ 4540209174185943679687695000 ≠ 1
    reduce_mod_char; decide
  · change (23 : ZMod 9080418348371887359375390001) ^ 4540209174185943679687695000 ≠ 1
    reduce_mod_char; decide
  · change (23 : ZMod 9080418348371887359375390001) ^ 4540209174185943679687695000 ≠ 1
    reduce_mod_char; decide
  · change (23 : ZMod 9080418348371887359375390001) ^ 3026806116123962453125130000 ≠ 1
    reduce_mod_char; decide
  · change (23 : ZMod 9080418348371887359375390001) ^ 1816083669674377471875078000 ≠ 1
    reduce_mod_char; decide
  · change (23 : ZMod 9080418348371887359375390001) ^ 1816083669674377471875078000 ≠ 1
    reduce_mod_char; decide
  · change (23 : ZMod 9080418348371887359375390001) ^ 1816083669674377471875078000 ≠ 1
    reduce_mod_char; decide
  · change (23 : ZMod 9080418348371887359375390001) ^ 1816083669674377471875078000 ≠ 1
    reduce_mod_char; decide
  · change (23 : ZMod 9080418348371887359375390001) ^ 825492577124717032670490000 ≠ 1
    reduce_mod_char; decide
  · change (23 : ZMod 9080418348371887359375390001) ^ 698493719105529796875030000 ≠ 1
    reduce_mod_char; decide
  · change (23 : ZMod 9080418348371887359375390001) ^ 221473618252972862423790000 ≠ 1
    reduce_mod_char; decide
  · change (23 : ZMod 9080418348371887359375390001) ^ 127893216174251934639090000 ≠ 1
    reduce_mod_char; decide
  · change (23 : ZMod 9080418348371887359375390001) ^ 37678084433078370785790000 ≠ 1
    reduce_mod_char; decide
  · change (23 : ZMod 9080418348371887359375390001) ^ 17428826004552566908590000 ≠ 1
    reduce_mod_char; decide
  · change (23 : ZMod 9080418348371887359375390001) ^ 991203836739644946990000 ≠ 1
    reduce_mod_char; decide
  · change (23 : ZMod 9080418348371887359375390001) ^ 14364719390868990000 ≠ 1
    reduce_mod_char; decide

end SeedBounds

/- Explicit lower bounds from the two seed terms of the unitary divisor equation. -/
namespace SeedBounds
open Nat Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- In the even-five-exponent, odd-binary-exponent branch, the first four
admissible values of the five-exponent, and both small binary primes, are
excluded by forced prime factors and their shifts. -/
theorem tight_bounds {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (he : 41 ≤ n.factorization 5) (he8 : n.factorization 5 % 8 = 4)
    (he24 : n.factorization 5 % 24 ≠ 12)
    (ha : 79 ≤ padicValNat 2 n) (ha6 : padicValNat 2 n % 6 = 1)
    (hlarge : ∀ d : ℕ, d.Prime → d ∣ padicValNat 2 n → 79 ≤ d)
    (hnot3 : ∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 5 → ¬ 3 ∣ q + 1)
    (h13 : 13 ∈ n.primeFactors) :
    103 ≤ padicValNat 2 n ∧ 92 ≤ n.factorization 5 := by
  let S := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ))
  obtain ⟨h5,hs⟩ := simple_of_unique_repeated hn.2.ne' hu
  obtain ⟨hsPrime,eq⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨by decide,h5,hn.2.ne'⟩) (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at eq
  have hK : ∀ c : ℕ, c.Prime → c ∣ 5^n.factorization 5 → c ∈ ({5} : Finset ℕ) := by
    intro c cp hd
    exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq cp (by decide)).mp (cp.dvd_of_dvd_pow hd))
  obtain ⟨shift,binary,unique,_,_,_,quinary,_⟩ := facts hsPrime hK eq
  have in13 : 13 ∈ S := mem_filter.mpr ⟨mem_erase.mpr ⟨by decide, h13⟩,by decide⟩
  have forbidden (q : ℕ) (hq : q∈S) : ¬3 ∣ q+1 := by
    have h := mem_filter.mp hq
    exact hnot3 q (mem_of_mem_erase h.1) (ne_of_mem_erase h.1)
      (fun h5 => h.2 (mem_singleton.mpr h5))
  have not7 (q : ℕ) (hq : q ∈ S) (hd : 7 ∣ q+1) (hne : q ≠ 13) : False :=
    hne (unique 7 (by decide) (by decide) (by decide) q hq 13 in13 hd (by decide))
  constructor
  · by_contra! bound
    have cases : padicValNat 2 n = 79 ∨ padicValNat 2 n = 85 ∨
        padicValNat 2 n = 91 ∨ padicValNat 2 n = 97 := by omega
    rcases cases with h | h | h | h
    · have root := binary 201487636602438195784363 prime201487636602438195784363
        (by decide) (by decide) (by rw [h]; decide)
      have child := shift 617 (by norm_num) (by decide) (by decide) _ root (by decide)
      exact forbidden 617 child (by decide)
    · have := hlarge 5 (by decide) (by rw [h]; decide)
      omega
    · have := hlarge 7 (by decide) (by rw [h]; decide)
      omega
    · have root := binary 971 (by norm_num) (by decide) (by decide) (by rw [h]; decide)
      exact forbidden 971 root (by decide)
  · by_contra! bound
    have cases : n.factorization 5 = 44 ∨ n.factorization 5 = 52 ∨ n.factorization 5 = 68 ∨
        n.factorization 5 = 76 := by omega
    rcases cases with h | h | h | h
    · have root := quinary 9080418348371887359375390001 prime9080418348371887359375390001
        (by decide) (by decide) (by rw [h]; decide)
      have child := shift 4540209174185943679687695001 prime4540209174185943679687695001
        (by decide) (by decide) _ root (by decide)
      exact not7 _ child (by decide) (by decide)
    · have root := quinary 51169 (by norm_num) (by decide) (by decide) (by rw [h]; decide)
      exact not7 _ root (by decide) (by decide)
    · have root := quinary 137 (by norm_num) (by decide) (by decide) (by rw [h]; decide)
      exact forbidden 137 root (by decide)
    · have root := quinary 457 (by norm_num) (by decide) (by decide) (by rw [h]; decide)
      have next := shift 229 (by norm_num) (by decide) (by decide) _ root (by decide)
      have last := shift 23 (by norm_num) (by decide) (by decide) _ next (by decide)
      exact forbidden 23 last (by decide)

end SeedBounds

/- A binary seed cannot have a prime Wagstaff quotient when simple shifts
are supported only on 2, 5, and primes outside the residue class 2 modulo 3. -/

namespace SeedBounds
open Nat

private theorem factor_two_mod_three {n : ℕ} (hn : n%3=2) :
    ∃ p, p.Prime ∧ p ∣ n ∧ p%3=2 := by
  revert hn
  induction n using induction_on_primes with
  | zero => intro h; omega
  | one => intro h; omega
  | prime_mul p t hp ih =>
    intro h
    by_cases pp : p%3=2
    · exact ⟨p,hp,dvd_mul_right _ _,pp⟩
    by_cases tt : t%3=2
    · obtain ⟨q,hq,hd,hm⟩ := ih tt
      exact ⟨q,hq,hd.mul_left _,hm⟩
    have pr : p%3=0 ∨ p%3=1 := by omega
    have tr : t%3=0 ∨ t%3=1 := by omega
    rw [Nat.mul_mod] at h
    rcases pr with hp | hp <;> rcases tr with ht | ht <;> simp [hp,ht] at h

private theorem binary_mod_five {r : ℕ} (hr : Odd r) : 2^r%5=2 ∨ 2^r%5=3 := by
  have cycle (k : ℕ) : 2^(4*k)%5=1 := by
    induction k with
    | zero => decide
    | succ k ih => rw [Nat.mul_succ,pow_add,Nat.mul_mod,ih]; decide
  have rr : r%4=1 ∨ r%4=3 := by rcases hr with ⟨w,hw⟩; omega
  have eq : r=4*(r/4)+r%4 := by omega
  have h : 2^r%5 = 2^(r%4)%5 := calc
    2^r%5 = 2^(4*(r/4)+r%4)%5 := congrArg (fun j : ℕ => 2^j%5) eq
    _ = _ := by rw [pow_add,Nat.mul_mod,cycle]; simp
  rw [h]
  rcases rr with rr | rr <;> rw [rr] <;> decide

/-- For every odd d≥5 dividing a, the quotient (2^d+1)/3 is composite under
the balance equation's closure and the prohibition on primes 2 modulo 3. -/
theorem wagstaff_composite {a d : ℕ} {P : Finset ℕ} (hd : 5≤d)
    (da : d ∣ a) (ao : Odd a) (od : Odd d)
    (seed : ∀ q : ℕ, q.Prime → q≠2 → q≠5 → q ∣ 2^a+1 → q∈P)
    (shift : ∀ q : ℕ, q.Prime → q≠2 → q≠5 → ∀ p∈P, q∣p+1 → q∈P)
    (no3 : ∀ q∈P, ¬3∣q+1) : ¬Nat.Prime ((2^d+1)/3) := by
  let W := (2^d+1)/3
  change ¬W.Prime
  intro wp
  have three : 3∣2^d+1 := by
    simpa only [one_pow] using od.nat_add_dvd_pow_add_pow 2 1
  have eq : W*3=2^d+1 := Nat.div_mul_cancel three
  have large := Nat.pow_le_pow_right (by decide : 0<2) hd
  have bound : 5<W := by change (2:ℕ)^5≤2^d at large; norm_num at large; omega
  have wseed : W∣2^a+1 := by
    obtain ⟨k,hk⟩ := da
    have hko : Odd k := by rw [hk, Nat.odd_mul] at ao; exact ao.2
    have div : 2^d+1 ∣ 2^a+1 := by
      simpa only [one_pow,←pow_mul,←hk] using hko.nat_add_dvd_pow_add_pow (2^d) 1
    exact (show W∣2^d+1 from ⟨3,eq.symm⟩).trans div
  have wm := seed W wp (by omega) (by omega) wseed
  have t8 : 8∣2^d := Nat.pow_dvd_pow 2 (by omega : 3≤d)
  have w8 : W%8=3 := by omega
  have nd3 : ¬3∣W := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) wp).mp h
    omega
  have g := no3 W wm
  have w3 : W%3=1 := by omega
  let t := (W+1)/4
  have rel : 4*t=W+1 := by dsimp [t]; omega
  have t3 : t%3=2 := by omega
  obtain ⟨p,pp,pd,p3⟩ := factor_two_mod_three t3
  have pod : p≠2 := by rintro rfl; dsimp [t] at pd; omega
  have np5 : p≠5 := by
    rintro rfl
    have div := pd.mul_left 4
    rw [rel] at div
    rcases binary_mod_five od with h | h <;> omega
  have edge : p∣W+1 := rel ▸ pd.mul_left 4
  have x := no3 p (shift p pp pod np5 W wm edge)
  omega

end SeedBounds

/- Every nontrivial odd divisor of the binary exponent beyond three gives
a composite Wagstaff quotient in the simple odd support of this branch. -/

namespace SeedBounds
open Nat Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

theorem wagstaff_for_unitary_perfect {n d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (hao : Odd (padicValNat 2 n)) (hd : 5 ≤ d) (hda : d ∣ padicValNat 2 n)
    (hnot3 : ∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 5 → ¬ 3 ∣ q + 1) :
    ¬ Nat.Prime ((2^d+1)/3) := by
  obtain ⟨h5,hs⟩ := simple_of_unique_repeated hn.2.ne' hu
  obtain ⟨hsPrime,eq⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨by decide,h5,hn.2.ne'⟩) (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at eq
  have hK : ∀ c : ℕ, c.Prime → c ∣ 5^n.factorization 5 → c ∈ ({5} : Finset ℕ) := by
    intro c cp h
    exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq cp (by decide)).mp (cp.dvd_of_dvd_pow h))
  obtain ⟨shift,binary,_⟩ := facts hsPrime hK eq
  obtain ⟨x,hx⟩ := hda
  have hdo : Odd d := by rw [hx,Nat.odd_mul] at hao; exact hao.1
  apply wagstaff_composite hd (show d ∣ padicValNat 2 n from ⟨x,hx⟩) hao hdo
    (fun q qp q2 q5 => binary q qp q2 (by simpa using q5))
    (fun q qp q2 q5 => shift q qp q2 (by simpa using q5))
  intro q qm
  have h := mem_filter.mp qm
  exact hnot3 q (mem_of_mem_erase h.1) (ne_of_mem_erase h.1)
    (fun q5 => h.2 (mem_singleton.mpr q5))

end SeedBounds

#print axioms OddFivePotential.eight_prime_divisors
#print axioms SeedBounds.tight_bounds
#print axioms SeedBounds.wagstaff_for_unitary_perfect
