import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import Mathlib

/-! If v3(n)=7, v2(n)>=262 is 8 modulo 16, and 3 is the only repeated
odd prime of a unitary perfect n, then 5, 7, and 31 all divide n.
The proof checks the finite branches where one of these divisors is absent.
Credit: @cbastean. The ancestor unitary-product and forest estimates are by
@adammcarter. The squarefree factorization adapts @drdedge's PR 44080.
The finite criterion and reference search are at commit 2eb0133093595f479d8e3c5cad666479949d8e01. -/

/- The exact residual identity after the two forced prime chains for exponent seven,
using the parent unitary divisor product formula of @adammcarter. -/

namespace E7Subset

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

private def base : Finset ℕ := {11,23,43,137,257,547}

set_option maxRecDepth 4096 in
theorem initial_subset {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (he : n.factorization 3=7) (ha : 262 ≤ padicValNat 2 n) (h16 : padicValNat 2 n % 16=8) :
    ∃ (Z : ℕ) (P : Finset ℕ), 257*Z=2^(padicValNat 2 n)+1 ∧ P ⊆ n.primeFactors ∧
      (∀ p ∈ P, p.Prime ∧ 3<p ∧ p∉({11,23,43,137,257,547}:Finset ℕ)) ∧
      Z*2^13*(∏ p ∈ P, (p+1)) = 2^(padicValNat 2 n+1)*3^3*(∏ p ∈ P,p) := by
  classical
  let a := padicValNat 2 n
  have ha2 : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization,Finsupp.mem_support_iff,ha2]; exact Nat.ne_of_gt (lt_of_lt_of_le (by decide) ha)
  have h3 : 3 ∈ n.primeFactors := by rw [← Nat.support_factorization,Finsupp.mem_support_iff,he]; decide
  have hnum := (sum_udiv_of_isUnitaryPerfect hn).2
  rw [sum_udiv_eq_prod hn.2.ne'] at hnum
  have hd (p : ℕ) (hp : p∈n.primeFactors) : 1+p^n.factorization p ∣ 2*n := by
    rw [←hnum]
    exact Finset.dvd_prod_of_mem _ hp
  have next {p q : ℕ} (hp : p∈n.primeFactors) (hq : q.Prime) (hq2 : q≠2)
      (hdq : q∣1+p^n.factorization p) : q ∈ n.primeFactors := by
    have hh := (hq.dvd_mul.mp (hdq.trans (hd p hp))).resolve_left
      (fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))
    exact Nat.mem_primeFactors.mpr ⟨hq,hh,hn.2.ne'⟩
  have simple {p : ℕ} (hp : p∈n.primeFactors) (hp2 : p≠2) (hp3 : p≠3) :
      n.factorization p = 1 := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have pos := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    by_contra h
    exact hp3 ((hu p).mp ⟨pr,hp2,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  have successor {p q : ℕ} (hp : p∈n.primeFactors) (hp2 : p≠2) (hp3 : p≠3)
      (hq : q.Prime) (hq2 : q≠2) (h : q∣p+1) : q∈n.primeFactors := by
    apply next hp hq hq2
    simpa [simple hp hp2 hp3,Nat.add_comm] using h
  have h257 : 257∣2^a+1 := by
    have hexp : a=8*(2*(a/16)+1) := by
      have hh:=Nat.div_add_mod a 16
      change a%16=8 at h16
      omega
    have ho : Odd (2*(a/16)+1) := ⟨_,rfl⟩
    have h := ho.nat_add_dvd_pow_add_pow ((2:ℕ)^8) 1
    rw [one_pow,←pow_mul,←hexp] at h
    exact h
  obtain ⟨Z,hZ⟩ := h257
  have p257 : 257∈n.primeFactors := next h2 (by decide) (by decide) (by
    rw [ha2,Nat.add_comm]; exact ⟨Z,hZ⟩)
  have p43 : 43∈n.primeFactors := successor p257 (by decide) (by decide) (by decide) (by decide) (by decide)
  have p11 : 11∈n.primeFactors := successor p43 (by decide) (by decide) (by decide) (by decide) (by decide)
  have p547 : 547∈n.primeFactors := next h3 (by decide) (by decide) (by rw [he]; decide)
  have p137 : 137∈n.primeFactors := successor p547 (by decide) (by decide) (by decide) (by decide) (by decide)
  have p23 : 23∈n.primeFactors := successor p137 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hbase : base ⊆ n.primeFactors := by
    intro p hp
    simp only [base,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  let K := insert 2 (insert 3 base)
  let P := n.primeFactors \ K
  have hK : K ⊆ n.primeFactors := by simpa [K] using Finset.insert_subset h2 (Finset.insert_subset h3 hbase)
  have hKK : (2:ℕ)∉insert 3 base := by decide
  have hK3 : (3:ℕ)∉base := by decide
  have hclear {p : ℕ} (hp : p∈P) : p∈n.primeFactors ∧ p≠2 ∧ p≠3 ∧ p∉base := by
    obtain ⟨hh,hk⟩ := Finset.mem_sdiff.mp hp
    simpa [K, not_or] using And.intro hh hk
  have hsmall : ∀p∈base, p≠2 ∧ p≠3 := by decide
  let N := fun p : ℕ => 1+p^n.factorization p
  let D := fun p : ℕ => p^n.factorization p
  have baseN : (∏ p∈base, N p) = 247243290624 := by
    have h := Finset.prod_congr (s₁:=base) rfl (fun p hp => show N p=p+1 by
      simp only [N,simple (hbase hp) (hsmall p hp).1 (hsmall p hp).2,pow_one,Nat.add_comm])
    exact h.trans (by decide)
  have baseD : (∏ p∈base, D p) = 209522174917 := by
    have h := Finset.prod_congr (s₁:=base) rfl (fun p hp => show D p=p by
      simp only [D,simple (hbase hp) (hsmall p hp).1 (hsmall p hp).2,pow_one])
    exact h.trans (by decide)
  have PN : (∏p∈P,N p) = (∏p∈P,(p+1)) := Finset.prod_congr rfl (fun p hp => show N p = p+1 by
    obtain ⟨hm,hp2,hp3,_⟩ := hclear hp
    rw [show N p = 1+p^n.factorization p from rfl,simple hm hp2 hp3,pow_one,Nat.add_comm])
  have PD : (∏p∈P,D p) = (∏p∈P,p) := Finset.prod_congr rfl (fun p hp => show D p = p by
    obtain ⟨hm,hp2,hp3,_⟩ := hclear hp
    simp [D,simple hm hp2 hp3])
  have eqN := Finset.prod_sdiff (f:=N) hK
  have eqD := Finset.prod_sdiff (f:=D) hK
  change (∏p∈P,N p)*(∏p∈K,N p) = (∏p∈n.primeFactors,N p) at eqN
  change (∏p∈P,D p)*(∏p∈K,D p) = (∏p∈n.primeFactors,D p) at eqD
  change (∏p∈n.primeFactors,N p)=2*n at hnum
  rw [PN,hnum] at eqN
  rw [PD,show (∏p∈n.primeFactors,D p)=n from prod_primeFactors_pow_self hn.2.ne'] at eqD
  simp only [K,Finset.prod_insert hKK,Finset.prod_insert hK3,baseN] at eqN
  simp only [K,Finset.prod_insert hKK,Finset.prod_insert hK3,baseD] at eqD
  dsimp only [N] at eqN
  dsimp only [D] at eqD
  rw [ha2,he,Nat.add_comm 1 (2^a),hZ] at eqN
  rw [ha2,he] at eqD
  refine ⟨Z,P,hZ.symm,(fun _ h => (hclear h).1),?_,?_⟩
  · intro p hp
    obtain ⟨hm,hp2,hp3,hnB⟩ := hclear hp
    have pr := Nat.prime_of_mem_primeFactors hm
    exact ⟨pr,by have := pr.two_le; omega,hnB⟩
  · change Z*2^13*(∏p∈P,(p+1)) = 2^(a+1)*3^3*(∏p∈P,p)
    rw [pow_succ 2 a]
    nlinarith only [eqN,eqD]

end E7Subset

namespace FrontierChecker

structure State where
  r : ℕ
  E : List ℕ
  u : ℕ
  low : ℕ
  deriving DecidableEq, Repr

def root : State := ⟨3, [], 13, 3⟩

def scale (s : State) : ℕ := 514 * (3 ^ s.r * s.E.prod)

def den (s : State) : ℕ := scale s * 2^262 - 2^s.u * (2^262+1)

def cap (s : State) : ℕ :=
  scale s * 2^262 * (2*s.r + 2*s.E.length + 4) / den s - 1

/-- Enumerate a consumed product with its complementary frontier. Products
    already above the limit cannot occur in a successor within the bound. -/
def splits (limit : ℕ) : List ℕ → List (ℕ × List ℕ)
  | [] => [(1, [])]
  | x :: xs =>
    (splits limit xs).flatMap fun (d, rest) =>
      (d, x :: rest) :: (if 2*(x*d) ≤ limit then [(x*d, rest)] else [])

theorem split_complete (limit : ℕ) (E : List ℕ) (use : ℕ → Bool)
    (pos : ∀ x ∈ E, 0 < x) (room : 2*(E.filter use).prod ≤ limit) :
    ((E.filter use).prod, E.filter (fun x => !use x)) ∈ splits limit E := by
  induction E with
  | nil => simp [splits]
  | cons x xs ih =>
    have px := pos x (by simp)
    have tail := fun y (h : y ∈ xs) => pos y (by simp [h])
    cases h : use x with
    | false =>
      simp [h] at room ⊢
      apply List.mem_flatMap.mpr
      exact ⟨_, ih tail room, by simp⟩
    | true =>
      simp [h] at room ⊢
      have small : 2 * (xs.filter use).prod ≤ limit := by
        have hh := Nat.mul_le_mul_right (xs.filter use).prod px
        simp at hh
        omega
      apply List.mem_flatMap.mpr
      exact ⟨_, ih tail small, by simp [room]⟩

def powers (low bound d : ℕ) : List ℕ :=
  let first := ((low + 1) / d).log2 + 1
  let last := ((bound + 1) / d).log2
  List.range' first (last + 1 - first)

theorem power_complete {low bound d k y : ℕ} (hd : 0<d) (hk : 1≤k)
    (hy : low < y) (hb : y≤bound) (shape : y+1=2^k*d) :
    k ∈ powers low bound d := by
  have upper : 2^k ≤ (bound+1)/d := (Nat.le_div_iff_mul_le hd).mpr (by omega)
  have nz : (bound+1)/d ≠ 0 := by
    have pp : 0 < 2^k := by positivity
    omega
  have l : k ≤ ((bound+1)/d).log2 := (Nat.le_log2 nz).mpr upper
  have bot : ((low+1)/d).log2 < k := by
    by_cases hz : (low+1)/d = 0
    · simp [hz]; omega
    · apply (Nat.log2_lt hz).mpr
      apply (Nat.div_lt_iff_lt_mul hd).mpr
      omega
  simp only [powers, List.mem_range'_1]
  omega

def children (passes : ℕ → Bool) (s : State) (bound : ℕ) : List State :=
  (splits (bound+1) s.E).flatMap fun (d, rest) =>
  (List.range (s.r+1)).flatMap fun j =>
  let m := 3^j*d
  (powers s.low bound m).filterMap fun k =>
    let y := 2^k*m-1
    if passes y then some ⟨s.r-j, y :: rest, s.u+k, y⟩ else none

theorem child_complete {passes : ℕ → Bool} {s : State} {bound y j k : ℕ}
    (use : ℕ → Bool) (pos : ∀ f ∈ s.E, 0<f) (hy : s.low<y)
    (hb : y≤bound) (hj : j ≤ s.r) (hk : 1≤k) (hp : passes y = true)
    (eq : y+1=2^k*3^j*(s.E.filter use).prod) :
    (⟨s.r-j, y :: s.E.filter (fun x => !use x), s.u+k, y⟩ : State)
    ∈ children passes s bound := by
  let d := (s.E.filter use).prod
  have dp : 0<d := List.prod_pos (fun x hx => pos x (List.mem_filter.mp hx).1)
  have pw : 2 ≤ 2^k := by simpa using (Nat.pow_le_pow_right (by decide : 0<2) hk)
  have pj : 0<3^j := by positivity
  have e : y+1=2^k*(3^j*d) := by simpa [d, mul_assoc] using eq
  have p2 : 2 ≤ 2^k * 3^j := le_trans pw (by simpa using (Nat.mul_le_mul_left (2^k) pj))
  have room : 2*d ≤ bound+1 := by
    have ht := Nat.mul_le_mul_right d p2
    rw [mul_assoc, ←e] at ht
    omega
  apply List.mem_flatMap.mpr
  refine ⟨_, split_complete _ _ use pos room, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨j, List.mem_range.mpr (by omega), ?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨k, power_complete (Nat.mul_pos pj dp) hk hy hb e, ?_⟩
  have zz : 2^k*(3^j*d)-1 = y := by omega
  change (if passes (2^k*(3^j*d)-1) then
    some (⟨s.r-j, (2^k*(3^j*d)-1) :: _, s.u+k, 2^k*(3^j*d)-1⟩ : State) else none) = _
  simp [zz, hp]

/-- A finite exhaustion. A zero denominator is never accepted. -/
def valid (passes : ℕ → Bool) : ℕ → State → Bool
  | 0, _ => false
  | fuel+1, s =>
    if scale s ≤ 2^s.u then true else
    if den s = 0 then false else
    if cap s ≤ s.low then true else
    (children passes s (cap s)).all (valid passes fuel)

theorem valid_sound {passes : ℕ → Bool} {Real : State → Prop}
    (overshoot : ∀s, Real s → scale s ≤ 2^s.u → False)
    (step : ∀s, Real s → 0 < den s →
      ∃ t ∈ children passes s (cap s), Real t ∧ s.low < t.low ∧ t.low ≤ cap s)
    {fuel : ℕ} {s : State} (h : valid passes fuel s = true) : ¬ Real s := by
  intro w
  induction fuel generalizing s with
  | zero => simp [valid] at h
  | succ fuel ih =>
    by_cases a : scale s ≤ 2^s.u
    · exact overshoot s w a
    by_cases z : den s = 0
    · simp [valid, a, z] at h
    obtain ⟨t, ht, wr, ls, le⟩ := step s w (Nat.pos_of_ne_zero z)
    have nc : ¬ cap s ≤ s.low := by omega
    simp only [valid, if_neg a, if_neg z, if_neg nc, List.all_eq_true] at h
    exact ih (h t ht) wr

end FrontierChecker

namespace PrimeFilter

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

def trial : List ℕ :=
  [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]

def locked : List ℕ := [11,23,43,137,257,547]

/-- Trial division and Fermat compositeness witnesses. False certifies exclusion. -/
def passes (n : ℕ) : Bool :=
  3 < n && !locked.contains n &&
  trial.all (fun d => n == d || n%d != 0) &&
  (n ≤ 5 || [2,3,5].all (fun b => powMod b (n-1) n == 1))

theorem passes_of_prime {n : ℕ} (hp : n.Prime) (h3 : 3 < n)
    (hlock : n ∉ ([11,23,43,137,257,547] : List ℕ)) : passes n = true := by
  have hl : n ∉ locked := hlock
  have htrial : ∀ d ∈ trial, 1 < d := by decide
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_eq_eq_not,
    Bool.or_eq_true, List.all_eq_true, beq_iff_eq,
    bne_iff_ne, Bool.not_true]
  refine ⟨⟨⟨h3, ?_⟩, ?_⟩, ?_⟩
  · simpa using hl
  · intro d hd
    by_cases h : n%d = 0
    · exact Or.inl (((Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)).resolve_left
        (by have := htrial d hd; omega)).symm
    · exact Or.inr h
  · by_cases h5 : n ≤ 5
    · exact Or.inl h5
    refine Or.inr ?_
    intro b hb
    have hb' : 0 < b ∧ b ≤ 5 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl|rfl|rfl <;> decide
    have hcop := (hp.coprime_iff_not_dvd.mpr
      (fun hd => by have := Nat.le_of_dvd hb'.1 hd; omega)).symm
    have hfer := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hp] at hfer
    rw [powMod_spec]
    change b^(n-1) % n = 1 % n at hfer
    simpa only [Nat.mod_eq_of_lt hp.one_lt] using hfer

end PrimeFilter

/- The squarefree frontier factorization is from @drdedge, open-math-agents PR 44080,
   theorem SevenFrontier.step_shape. The least-prime and cancellation arguments below
   adapt that construction to the residual e=7 identity. -/

namespace FrontierChecker
open Finset

theorem step_shape {y b : ℕ} {X : Finset ℕ}
    (px : ∀ x∈X, x.Prime) (n2 : 2∉X) (n3 : 3∉X) (even : 2∣y+1)
    (oddD : (y+1) / 2^((y+1).factorization 2) ∣ 3^b * ∏ x∈X,x) :
    ∃ k j : ℕ, 1≤k ∧ j≤b ∧
      y+1 = 2^k * 3^j * ∏ x∈X.filter (fun x => x∣y+1),x := by
  classical
  let k := (y+1).factorization 2
  let t := (y+1)/2^k
  have split : y+1 = 2^k*t := (Nat.ordProj_mul_ordCompl_eq_self (y+1) 2).symm
  have kp : 1≤k := (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero _)).mp even
  obtain ⟨d,e,hd,he,ht⟩ := exists_dvd_and_dvd_of_dvd_mul
    (show t ∣ 3^b * ∏x∈X,x from oddD)
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd
  have eqy : y+1 = 2^k*3^j*e := by rw [split,ht,mul_assoc]
  have sq : Squarefree (∏x∈X,x) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq ne => ?_)
      (fun p hp => (px p hp).squarefree)
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (px p hp) (px q hq)).mpr ne)
  have free : Squarefree e := sq.squarefree_of_dvd he
  have nx : (∏x∈X,x)≠0 := Finset.prod_ne_zero_iff.mpr (fun x hx => (px x hx).ne_zero)
  have sub := Nat.primeFactors_mono he nx
  rw [Nat.primeFactors_prod px] at sub
  have filt : X.filter (fun x => x∣y+1) = e.primeFactors := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx,dy⟩ := mem_filter.mp hx
      have c2 := (Nat.coprime_primes (px x hx) Nat.prime_two).mpr (fun h => n2 (h ▸ hx))
      have c3 := (Nat.coprime_primes (px x hx) Nat.prime_three).mpr (fun h => n3 (h ▸ hx))
      rw [eqy] at dy
      exact Nat.mem_primeFactors.mpr ⟨px x hx,
        ((c2.pow_right k).mul_right (c3.pow_right j)).dvd_of_dvd_mul_left dy,free.ne_zero⟩
    · intro hx
      refine mem_filter.mpr ⟨sub hx,?_⟩
      rw [eqy]
      exact (Nat.dvd_of_mem_primeFactors hx).trans (dvd_mul_left _ _)
  refine ⟨k,j,kp,hj,?_⟩
  rw [filt,Nat.prod_primeFactors_of_squarefree free]
  exact eqy

def locked : Finset ℕ := {11,23,43,137,257,547}

structure Realizes (a Z : ℕ) (s : State) (P : Finset ℕ) : Prop where
  frontNodup : s.E.Nodup
  frontPrimes : ∀ x ∈ s.E, x.Prime ∧ 3<x ∧ x≤ s.low
  primes : ∀ q ∈ P, q.Prime ∧ s.low<q ∧ 3<q ∧ q∉locked
  eqn : Z * 2^s.u * (∏ p ∈ P, (p+1)) =
    2^(a+1) * (3^s.r * s.E.prod) * (∏ p ∈ P, p)

theorem next_shape {a Z y : ℕ} {s : State} {P : Finset ℕ}
    (w : Realizes a Z s P) (hy : y∈P) (least : ∀q∈P,y≤q) :
    ∃ k j : ℕ, 1≤k ∧ j≤ s.r ∧
      y+1=2^k*3^j*(s.E.filter (fun f => decide (f∣y+1))).prod := by
  classical
  have py := w.primes _ hy
  have even : 2 ∣ y+1 := by
    rcases py.1.eq_two_or_odd with h | h <;> omega
  let t := (y+1)/2^((y+1).factorization 2)
  have dt : t ∣ y+1 := Nat.ordCompl_dvd _ _
  have d := dt.trans ((Finset.dvd_prod_of_mem (fun i => i+1) hy).trans
    (dvd_mul_left (∏ q ∈ P, (q+1)) (Z*2^s.u)))
  rw [w.eqn] at d
  have cop : t.Coprime (∏ p∈P,p) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    have pq := w.primes _ hq
    apply Nat.Coprime.symm
    apply pq.1.coprime_iff_not_dvd.mpr
    intro qd
    have co := (Nat.coprime_primes Nat.prime_two pq.1).mpr (by omega)
    have double := Nat.le_of_dvd (by omega : 0<y+1)
      (co.mul_dvd_of_dvd_of_dvd even (qd.trans dt))
    have := least q hq
    omega
  have cop2 : t.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero y))).symm
  have oddD := (cop2.pow_right (a+1)).dvd_of_dvd_mul_left (cop.dvd_of_dvd_mul_right d)
  have df : (∏ x ∈ s.E.toFinset,x) = s.E.prod := by
    simpa using (List.prod_toFinset id w.frontNodup)
  obtain ⟨k,j,hk,hj,eq⟩ := step_shape (X:=s.E.toFinset)
    (fun x hx => (w.frontPrimes _ (List.mem_toFinset.mp hx)).1)
    (fun h => by have := (w.frontPrimes _ (List.mem_toFinset.mp h)).2.1; omega)
    (fun h => by have := (w.frontPrimes _ (List.mem_toFinset.mp h)).2.1; omega)
    even (by simpa [df, t] using oddD)
  refine ⟨k,j,hk,hj,?_⟩
  let use := fun f => decide (f∣y+1)
  have fd : (s.E.filter use).toFinset = s.E.toFinset.filter (fun f => f∣y+1) := by
    ext v
    simp [use]
  have converted : (∏ x ∈ s.E.toFinset.filter (fun f => f∣y+1),x) =
      (s.E.filter use).prod := by
    rw [←fd]
    simpa using List.prod_toFinset id (w.frontNodup.filter use)
  simpa only [converted] using eq

private theorem prod_partition (E : List ℕ) (use : ℕ → Bool) :
    E.prod = (E.filter use).prod * (E.filter (fun x => !use x)).prod := by
  induction E with
  | nil => simp
  | cons x xs ih => cases h : use x <;> simp [h, ih, mul_left_comm, mul_assoc]

theorem advance {a Z y k j : ℕ} {s : State} {P : Finset ℕ}
    (w : Realizes a Z s P) (hy : y∈P) (least : ∀ q ∈ P,y≤q)
    (use : ℕ → Bool) (hj : j≤ s.r) (shape : y+1=2^k*3^j*(s.E.filter use).prod) :
    Realizes a Z ⟨s.r-j, y :: s.E.filter (fun x => !use x), s.u+k, y⟩ (P.erase y) := by
  have py := w.primes _ hy
  have fresh : y∉s.E := fun m => (Nat.not_lt_of_ge (w.frontPrimes _ m).2.2) py.2.1
  refine ⟨List.nodup_cons.mpr ⟨fun h => fresh (List.mem_filter.mp h).1, w.frontNodup.filter _⟩,
    ?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with eq | ht
    · subst x; exact ⟨py.1, py.2.2.1, le_rfl⟩
    · have p := w.frontPrimes _ (List.mem_filter.mp ht).1
      exact ⟨p.1, p.2.1, le_trans p.2.2 (Nat.le_of_lt py.2.1)⟩
  · intro q hq
    have hq' := Finset.mem_erase.mp hq
    have p := w.primes _ hq'.2
    have hle := least _ hq'.2
    exact ⟨p.1, lt_of_le_of_ne hle (Ne.symm hq'.1), p.2.2⟩
  · change Z * 2^(s.u+k) * (∏ p ∈ P.erase y, (p+1)) =
      2^(a+1) * (3^(s.r-j) * (y :: _).prod) * (∏ p ∈ P.erase y,p)
    have orig := w.eqn
    have expo : 3^s.r=3^j*3^(s.r-j) := by rw [← pow_add]; congr 1; omega
    rw [← Finset.mul_prod_erase P (fun i => i+1) hy,
      ← Finset.mul_prod_erase P (fun i => i) hy, shape, expo, prod_partition s.E use] at orig
    have pp : 0<(s.E.filter use).prod := List.prod_pos fun x hx =>
      (w.frontPrimes _ (List.mem_filter.mp hx).1).1.pos
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by positivity : 0<3^j) pp)
    simp only [List.prod_cons, pow_add]
    linear_combination orig

theorem next_child {passes : ℕ → Bool}
    (pass : ∀p, p.Prime → 3<p → p∉locked → passes p = true)
    {a Z y B : ℕ} {s : State} {P : Finset ℕ} (w : Realizes a Z s P)
    (hy : y∈P) (least : ∀q∈P,y≤q) (bound : y≤B) :
    ∃ t ∈ children passes s B, Realizes a Z t (P.erase y) ∧ s.low<t.low ∧ t.low≤B := by
  obtain ⟨k,j,hk,hj,shape⟩ := next_shape w hy least
  have py := w.primes _ hy
  let use := fun f => decide (f∣y+1)
  refine ⟨_, child_complete (s:=s) use (fun f hf => (w.frontPrimes _ hf).1.pos)
    py.2.1 bound hj hk (pass y py.1 py.2.2.1 py.2.2.2) shape, ?_,py.2.1,bound⟩
  exact advance w hy least use hj shape

end FrontierChecker

namespace FrontierChecker

/-- Check one segment. Every explicitly listed child is covered by a separate
    theorem, while all other children are checked by complete recursion. -/
def segment (passes : ℕ → Bool) (fuel : ℕ) (s : State) (delegated : List State) : Bool :=
  if scale s ≤ 2^s.u then true else
  if den s = 0 then false else
  if cap s ≤ s.low then true else
  (children passes s (cap s)).all
    (fun t => delegated.contains t || valid passes fuel t)

theorem join_segment {passes : ℕ → Bool} {fuel : ℕ} {s : State}
    (delegated : List State) (ready : delegated.all (valid passes fuel) = true)
    (here : segment passes fuel s delegated = true) : valid passes (fuel+1) s = true := by
  unfold segment at here
  simp only [valid]
  split
  · rfl
  next h =>
    rw [if_neg h] at here
    split
    next hz => simp [hz] at here
    next hz =>
      rw [if_neg hz] at here
      split
      · rfl
      next hcap =>
        rw [if_neg hcap] at here
        apply List.all_eq_true.mpr
        intro t ht
        by_cases hm : t ∈ delegated
        · exact List.all_eq_true.mp ready t hm
        · have H := List.all_eq_true.mp here t ht
          simpa [hm] using H

theorem all_cons_true {α : Type*} {v : α → Bool} {x : α} {xs : List α}
    (head : v x = true) (tail : xs.all v = true) : (x::xs).all v = true := by
  simp [head,tail]

end FrontierChecker

/- A next-prime bound for the residual seven-exponent balance. The
ordinary-chain product and the geometric Mersenne tail use @adammcarter's
master and tail theorems. -/
namespace E7Gap

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (master_gen one_add_le_B B_anti prod_le_pow_of_card tail_bound)

private def oddPart (q : ℕ) := (q+1)/2^((q+1).factorization 2)

private theorem part_nz (q : ℕ) : oddPart q ≠ 0 :=
  fun h => Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero q) (by
    change 2 ∣ oddPart q
    rw [h]
    exact dvd_zero _)

private theorem resource_mass {a Z u K : ℕ} {P T : Finset ℕ}
    (pr : ∀ q ∈ P, q.Prime) (sub : T ⊆ P)
    (term : ∀ y ∈ T, ∀ q ∈ P, ¬q∣y+1)
    (eq : Z*2^u*(∏q∈P,(q+1)) = 2^(a+1)*K*(∏q∈P,q)) :
    (∏q∈T,oddPart q) ∣ K := by
  have dv (q : ℕ) : oddPart q ∣ q+1 := Nat.ordCompl_dvd _ _
  have d := (Finset.prod_dvd_prod_of_dvd oddPart (fun q => q+1) (fun q _ => dv q)).trans
    (Finset.prod_dvd_prod_of_subset _ _ (fun q=>q+1) sub)
  have de := d.trans (dvd_mul_left (∏q∈P,(q+1)) (Z*2^u))
  rw [eq] at de
  have cp2 : (∏q∈T,oddPart q).Coprime 2 := Nat.coprime_prod_left_iff.mpr (fun q _ =>
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
      (Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero q))).symm)
  have cpP : (∏y∈T,oddPart y).Coprime (∏q∈P,q) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    exact Nat.coprime_prod_left_iff.mpr fun y hy =>
      (((pr q hq).coprime_iff_not_dvd).mpr (fun hd => term y hy q hq (hd.trans <| dv y))).symm
  exact (cp2.pow_right _).dvd_of_dvd_mul_left (cpP.dvd_of_dvd_mul_right de)

private theorem big_count {K : ℕ} {T : Finset ℕ} (hK : K ≠ 0)
    (mass : (∏ q∈T,oddPart q) ∣ K) (non : ∀q∈T, oddPart q ≠ 1) :
    T.card ≤ K.primeFactorsList.length := by
  have count (G : Finset ℕ) (hh : ∀q∈G,oddPart q ≠ 1) :
      G.card ≤ (∏q∈G,oddPart q).primeFactorsList.length := by
    induction G using Finset.induction_on with
    | empty => simp
    | @insert q G hq ih =>
      have ih' := ih (fun p hp => hh p (Finset.mem_insert_of_mem hp))
      have no := hh q (Finset.mem_insert_self q G)
      have hl : 0 < (oddPart q).primeFactorsList.length :=
        List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil _).mpr (by have := part_nz q; omega))
      have add := (Nat.perm_primeFactorsList_mul (part_nz q)
        (Finset.prod_ne_zero_iff.mpr fun p (_ : p ∈ G) => part_nz p)).length_eq
      rw [Finset.prod_insert hq,Finset.card_insert_of_notMem hq,add,List.length_append]
      omega
  exact (count T non).trans (Nat.primeFactorsList_sublist_of_dvd mass hK).length_le

private theorem inverse_cover {N : ℕ} {y z : ℚ} (hy : 4 ≤ y)
    (hm : 2 ≤ z * (((y+1)/(y-1))^N * ((y+1)/(y-3)))) :
    (y+1)*(1-z/2) ≤ 2*N+4 := by
  let d := 2/(y+1)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hd2 : 2*d ≤ 1 := by dsimp [d]; field_simp; linarith
  have hpow (n : ℕ) : 1-(n:ℚ)*d ≤ (1-d)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := mul_le_mul_of_nonneg_right ih (show 0≤1-d by linarith)
      have hn : 0≤(n:ℚ) := Nat.cast_nonneg _
      rw [pow_succ,Nat.cast_succ]
      nlinarith only [h, mul_nonneg hn (sq_nonneg d)]
  have hsub : 1-d = (y-1)/(y+1) := by dsimp [d]; field_simp; ring
  have hsub2 : 1-2*d = (y-3)/(y+1) := by dsimp [d]; field_simp; ring
  have iid : (((y+1)/(y-1))^N*((y+1)/(y-3))) * ((1-d)^N*(1-2*d)) = 1 := by
    rw [hsub,hsub2]
    rw [show ( ((y+1)/(y-1))^N*((y+1)/(y-3))) * (((y-1)/(y+1))^N*((y-3)/(y+1))) =
      (((y+1)/(y-1)) * ((y-1)/(y+1)))^N * (((y+1)/(y-3))*((y-3)/(y+1))) by
        rw [mul_pow]; ring]
    have u : ((y+1)/(y-1))*((y-1)/(y+1)) = 1 := by field_simp [show y-1≠0 by linarith,show y-3≠0 by linarith]
    have v : ((y+1)/(y-3))*((y-3)/(y+1)) = 1 := by field_simp [show y-1≠0 by linarith,show y-3≠0 by linarith]
    rw [u,v,one_pow,one_mul]
  have h := mul_le_mul_of_nonneg_right hm
    (mul_nonneg (pow_nonneg (show 0≤1-d by linarith) N) (by linarith : 0≤1-2*d))
  rw [mul_assoc z, iid, mul_one] at h
  have b := mul_le_mul_of_nonneg_right (hpow N) (show 0≤1-2*d by linarith)
  have hn : 0≤(N:ℚ) := Nat.cast_nonneg _
  have b' : 1-(N+2:ℚ)*d ≤ z/2 := by nlinarith only [b,h,mul_nonneg hn (sq_nonneg d)]
  dsimp [d] at b'
  field_simp at b'
  linarith

private theorem terminal_cover {a Z u K y : ℕ} {P : Finset ℕ}
    (hy : 4 ≤ y) (hK : 0<K) (hZ : 257*Z=2^a+1)
    (pr : ∀q∈P, q.Prime ∧ y≤q ∧ ¬q∣257*K)
    (eq : Z*2^u*(∏q∈P,(q+1))=2^(a+1)*K*(∏q∈P,q)) :
    (2:ℚ) ≤ ((1+1/(2:ℚ)^a)*((2:ℚ)^u/(257*(K:ℚ)))) *
      ((((y:ℚ)+1)/((y:ℚ)-1))^K.primeFactorsList.length * (((y:ℚ)+1)/((y:ℚ)-3))) := by
  classical
  let B := fun q : ℕ => ((q:ℚ)+1)/((q:ℚ)-1)
  have hPK : 0 < 257*K := by positivity
  have full : (2^a+1)*2^u*(∏q∈P,(q+1))=2^(a+1)*(257*K)*(∏q∈P,q) := by
    rw [←hZ]
    linear_combination 257*eq
  obtain ⟨L,hl,hs,hcover⟩ := master_gen (N := (257*K).primeFactors) (P := P)
    (fun q hq => ⟨(pr q hq).1, by have := (pr q hq).2.1; omega⟩)
    (fun q hq hd => Nat.mem_primeFactors.mpr ⟨hq,hd,hPK.ne'⟩) hPK full B
    (fun q hq => ⟨one_add_le_B (pr q hq).1.two_le,le_rfl⟩)
    (fun _ _ _ _ _ _ hne => (hne rfl).elim)
  let M := L.filter (fun p => ∃ k : ℕ, p+1=2^k)
  let T := L \ M
  have hM : M⊆L := Finset.filter_subset _ _
  have ht : ∀q∈T,q∈L := fun _ ht => (Finset.mem_sdiff.mp ht).1
  have mass := resource_mass (fun q hq => (pr q hq).1) (fun q hq => hl (ht q hq)) (by
    intro q hq z hz hd
    have hp := pr z hz
    exact hp.2.2 (Nat.dvd_of_mem_primeFactors
      (hs q (ht q hq) z hp.1 (by have := hp.2.1; omega) hd))) eq
  have size : T.card ≤ K.primeFactorsList.length := big_count hK.ne' mass (by
    intro q hq hone
    apply (Finset.mem_sdiff.mp hq).2
    refine Finset.mem_filter.mpr ⟨ht q hq,(q+1).factorization 2,?_⟩
    have h := Nat.ordProj_mul_ordCompl_eq_self (q+1) 2
    change 2^((q+1).factorization 2)*oddPart q=q+1 at h
    simpa [hone] using h.symm)
  have y2 : 2≤y := by omega
  have yQ : (4:ℚ)≤y := by exact_mod_cast hy
  have boundT : (∏ q∈T,B q) ≤ B y ^ K.primeFactorsList.length := by
    apply prod_le_pow_of_card (by dsimp [B]; rw [le_div_iff₀ (by linarith)]; linarith) _ size
    intro q hq
    obtain ⟨hp,hqy,_⟩ := pr q (hl (ht q hq))
    exact ⟨zero_le_one.trans <| (show (1:ℚ) ≤ 1+1/(q:ℚ) by linarith [show 0≤1/(q:ℚ) by positivity]).trans (one_add_le_B hp.two_le),
      B_anti y2 hqy⟩
  have boundM : (∏ q∈M,B q) ≤ ((y:ℚ)+1)/((y:ℚ)-3) := by
    refine tail_bound M.card M y rfl hy (fun q hq => (pr q (hl (hM hq))).2.1) ?_
    intro p hp q hq hlt
    obtain ⟨i,hi⟩ := (Finset.mem_filter.mp hp).2
    obtain ⟨j,hj⟩ := (Finset.mem_filter.mp hq).2
    have hij : i<j := by
      by_contra! hz
      have := Nat.pow_le_pow_right (by decide : 0<2) hz
      omega
    have hh := Nat.pow_le_pow_right (n:=2) (by decide) (show i+1≤j by omega)
    rw [pow_succ,←hi,←hj] at hh
    omega
  have bM0 : 0≤∏q∈M,B q := Finset.prod_nonneg (fun q hq =>
    (by have h := (pr q (hl (hM hq))).1.two_le
        have h' : (2:ℚ)≤q := by exact_mod_cast h
        dsimp [B]; exact div_nonneg (by linarith) (by linarith)))
  have boundAll := mul_le_mul boundT boundM bM0
    (pow_nonneg (show 0≤B y by dsimp [B]; exact div_nonneg (by linarith) (by linarith)) _)
  rw [Finset.prod_sdiff hM] at boundAll
  have Q := hcover.trans (mul_le_mul_of_nonneg_left boundAll (by positivity))
  simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, B] using Q

theorem above_impossible {a Z u K : ℕ} {P : Finset ℕ}
    (hK : 0<K) (hZ : 257*Z=2^a+1) (hP : ∀p∈P,0<p)
    (eq : Z*2^u*(∏p∈P,(p+1))=2^(a+1)*K*(∏p∈P,p)) :
    2^u < 514*K := by
  by_contra! h
  have hpos := Finset.prod_pos hP
  have le : (∏p∈P,p) ≤ ∏p∈P,(p+1) := Finset.prod_le_prod
    (fun _ _ => Nat.zero_le _) (fun _ _ => by omega)
  have lower := Nat.mul_le_mul (Nat.mul_le_mul_left (2^a+1) h) le
  have full : (2^a+1)*2^u*(∏p∈P,(p+1))=257*(2^(a+1)*K*(∏p∈P,p)) := by
    rw [←hZ]
    linear_combination 257*eq
  rw [full,pow_succ] at lower
  nlinarith only [lower,Nat.mul_pos hK hpos]

private theorem clear_denominator {x B k t R : ℚ} (hk : 0<k) (ht : 0<t)
    (h : x*(1-((1+1/t)*(B/(257*k)))/2) ≤ R) :
    x*(514*k*t-B*(t+1)) ≤ 514*k*t*R := by
  field_simp at h
  linarith only [h]

theorem next_cap {a Z u r low y : ℕ} {E : List ℕ} {P : Finset ℕ}
    (ha : 262≤a) (hZ : 257*Z=2^a+1) (hy : 4≤y)
    (he : ∀f∈E, f.Prime ∧ f≤low)
    (hp : ∀q∈P, q.Prime ∧ y≤q ∧ low<q ∧ 3<q ∧ q≠257)
    (hb : Z*2^u*(∏p∈P,(p+1))=2^(a+1)*(3^r*E.prod)*(∏p∈P,p)) :
    let K:=3^r*E.prod
    (y+1)*(514*K*2^262-2^u*(2^262+1)) ≤ 514*K*2^262*(2*r+2*E.length+4) := by
  let K:=3^r*E.prod
  change (y+1)*(514*K*2^262-2^u*(2^262+1)) ≤ 514*K*2^262*(2*r+2*E.length+4)
  have ep : 0<E.prod := List.prod_pos (fun f hf => (he f hf).1.pos)
  have kp : 0<K := Nat.mul_pos (by positivity) ep
  have nd (q) (hq:q∈P) : ¬q∣257*K := by
    intro hd
    obtain ⟨hpr,_,hlo,h3,h257⟩ := hp q hq
    rcases hpr.dvd_mul.mp hd with d|d
    · exact h257 ((Nat.prime_dvd_prime_iff_eq hpr (by norm_num : Nat.Prime 257)).mp d)
    rcases hpr.dvd_mul.mp d with d|d
    · have := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_three).mp (hpr.dvd_of_dvd_pow d)
      omega
    obtain ⟨x,hx,dx⟩ := (Prime.dvd_prod_iff hpr.prime).mp d
    have := (Nat.prime_dvd_prime_iff_eq hpr (he x hx).1).mp dx
    have := (he x hx).2
    omega
  have sz : K.primeFactorsList.length=r+E.length := by
    rw [show K = 3^r*E.prod by rfl,
      (Nat.perm_primeFactorsList_mul (by positivity : 3^r≠0) ep.ne').length_eq,
      List.length_append,Nat.prime_three.primeFactorsList_pow,List.length_replicate,
      ←(Nat.primeFactorsList_unique (n:=E.prod) rfl (fun f hf => (he f hf).1)).length_eq]
  have cv := terminal_cover (Z:=Z) hy kp hZ (fun q hq => ⟨(hp q hq).1,(hp q hq).2.1,nd q hq⟩) hb
  rw [sz] at cv
  have yq : (4:ℚ)≤y := by exact_mod_cast hy
  have kq : (0:ℚ)<K := by exact_mod_cast kp
  have up := inverse_cover yq cv
  have ap : (2:ℚ)^262 ≤ 2^a := pow_le_pow_right₀ (by norm_num) ha
  have inv := one_div_le_one_div_of_le (by positivity : (0:ℚ)<2^262) ap
  have rpos : (0:ℚ) ≤ 2^u/(257*(K:ℚ)) := by positivity
  have rle := mul_le_mul_of_nonneg_right (add_le_add (le_refl (1:ℚ)) inv) rpos
  have up' : ((y:ℚ)+1)*(1-((1+1/(2:ℚ)^262)*((2:ℚ)^u/(257*(K:ℚ))))/2) ≤
      2*((r:ℚ)+E.length)+4 := by
    push_cast at up
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left
      (div_le_div_of_nonneg_right rle (by norm_num : 0 ≤ (2:ℚ))) 1) (by positivity)).trans up
  by_cases big : 2^u*(2^262+1) ≤ 514*K*2^262
  · apply (Nat.cast_le (α:=ℚ)).mp
    rw [Nat.cast_mul, Nat.cast_sub big]
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
    rw [show 2*(r:ℚ)+2*(E.length:ℚ)+4 = 2*((r:ℚ)+E.length)+4 by ring]
    exact clear_denominator kq (pow_pos (by norm_num) 262) up'
  · rw [Nat.sub_eq_zero_of_le (by omega),mul_zero]
    exact Nat.zero_le _

end E7Gap

/- Connect an exhaustive finite frontier check to a unitary perfect number. -/

namespace E7Restricted

open FrontierChecker

theorem impossible_of_checked_for {passes : ℕ → Bool} {fuel : ℕ}
    (certificate : valid passes fuel root = true)
    {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (he : n.factorization 3=7) (ha : 262 ≤ padicValNat 2 n)
    (h16 : padicValNat 2 n % 16=8)
    (pass : ∀ p, p ∣ n → p.Prime → 3<p → p∉locked → passes p=true) : False := by
  classical
  let a := padicValNat 2 n
  obtain ⟨Z,P0,hZ,hsub,hpr,hb⟩ := E7Subset.initial_subset hn hu he ha h16
  let R := fun s : State => ∃ P : Finset ℕ, P ⊆ n.primeFactors ∧ Realizes a Z s P
  have initial : R root := by
    refine ⟨P0,hsub,?_,?_,?_,?_⟩
    · simp [root]
    · simp [root]
    · intro p hp
      obtain ⟨pr,gt,avoid⟩ := hpr p hp
      exact ⟨pr,gt,gt,avoid⟩
    · simpa [root,a] using hb
  have overshoot (s : State) (w : R s) (hs : scale s ≤ 2^s.u) : False := by
    obtain ⟨P,hsubP,w⟩ := w
    have ef : 0<s.E.prod := List.prod_pos (fun f hf => (w.frontPrimes _ hf).1.pos)
    have lt := E7Gap.above_impossible (Nat.mul_pos (by positivity : 0<3^s.r) ef) hZ
      (fun p hp => (w.primes p hp).1.pos) w.eqn
    exact (not_le_of_gt lt) hs
  have next (s : State) (w : R s) (hd : 0 < den s) :
      ∃ t ∈ children passes s (cap s), R t ∧ s.low<t.low ∧ t.low≤cap s := by
    obtain ⟨P,hsubP,w⟩ := w
    have bound {y : ℕ} (hy : 4≤y) (least : ∀q∈P,y≤q) : y≤cap s := by
      have eq := E7Gap.next_cap ha hZ hy
        (fun f hf => ⟨(w.frontPrimes f hf).1,(w.frontPrimes f hf).2.2⟩)
        (fun q hq => by
          obtain ⟨pr,gt,g3,hl⟩ := w.primes q hq
          have nd : q≠257 := by rintro rfl; exact hl (by decide)
          exact ⟨pr,least q hq,gt,g3,nd⟩) w.eqn
      change (y+1)*den s ≤ scale s*2^262*(2*s.r+2*s.E.length+4) at eq
      have d := (Nat.le_div_iff_mul_le hd).mpr eq
      unfold cap
      omega
    have ne : P.Nonempty := by
      by_contra h
      have empty := Finset.not_nonempty_iff_eq_empty.mp h
      have hh := bound (y:=cap s+5) (by omega) (by simp [empty])
      omega
    let y := P.min' ne
    have hy : y∈P := Finset.min'_mem _ _
    have least : ∀q∈P,y≤q := fun q hq => Finset.min'_le _ _ hq
    have hbnd := bound (show 4≤y from (w.primes y hy).2.2.1) least
    obtain ⟨k,j,hk,hj,shape⟩ := next_shape w hy least
    let use := fun f => decide (f∣y+1)
    have py := w.primes y hy
    have ok := pass y (Nat.dvd_of_mem_primeFactors (hsubP hy)) py.1 py.2.2.1 py.2.2.2
    have ht := child_complete (s:=s) use (fun f hf => (w.frontPrimes _ hf).1.pos)
      py.2.1 hbnd hj hk ok shape
    have wt := advance w hy least use hj shape
    exact ⟨_,ht,⟨P.erase y,(Finset.erase_subset _ _).trans hsubP,wt⟩,py.2.1,hbnd⟩
  exact valid_sound overshoot next certificate initial

end E7Restricted

/- Small necessary divisors in the exponent-seven unitary-perfect case. -/

namespace DivisorExclusions

open FrontierChecker

def keep (L : List ℕ) (p : ℕ) : Bool := PrimeFilter.passes p && !L.contains p

theorem some_dvd (L : List ℕ) {fuel n : ℕ}
    (checked : valid (keep L) fuel root = true)
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (he : n.factorization 3=7) (ha : 262 ≤ padicValNat 2 n)
    (h16 : padicValNat 2 n % 16=8) : ∃p∈L,p∣n := by
  by_contra none
  apply E7Restricted.impossible_of_checked_for checked hn hu he ha h16
  intro p hd hp gt hl
  have a : PrimeFilter.passes p = true := PrimeFilter.passes_of_prime hp gt (by simpa [locked] using hl)
  have b : p ∉ L := fun h => none ⟨p,h,hd⟩
  simp [keep,a,b]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem without_five : valid (keep [5]) 10 root = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem without_seven : valid (keep [7]) 10 root = true := by decide +kernel

theorem five_seven {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (he : n.factorization 3=7) (ha : 262 ≤ padicValNat 2 n)
    (h16 : padicValNat 2 n % 16=8) : 5∣n ∧ 7∣n := by
  exact ⟨by simpa using some_dvd [5] without_five hn hu he ha h16,
    by simpa using some_dvd [7] without_seven hn hu he ha h16⟩

end DivisorExclusions

/- Kernel certificate for an excluded prime configuration. -/

open FrontierChecker

namespace RequireThirtyOne

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s1 : valid (DivisorExclusions.keep [31]) 29 ⟨0, [6007,191,127,103,73], 49, 6007⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s2 : valid (DivisorExclusions.keep [31]) 30 ⟨0, [751,191,127,103,73], 46, 751⟩ = true := by
  exact join_segment [⟨0, [6007,191,127,103,73], 49, 6007⟩]
    (all_cons_true s1 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s3 : valid (DivisorExclusions.keep [31]) 31 ⟨0, [191,127,103,73,47], 42, 191⟩ = true := by
  exact join_segment [⟨0, [751,191,127,103,73], 46, 751⟩]
    (all_cons_true s2 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s4 : valid (DivisorExclusions.keep [31]) 30 ⟨0, [751,383,127,103,73], 47, 751⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s5 : valid (DivisorExclusions.keep [31]) 31 ⟨0, [383,127,103,73,47], 43, 383⟩ = true := by
  exact join_segment [⟨0, [751,383,127,103,73], 47, 751⟩]
    (all_cons_true s4 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s6 : valid (DivisorExclusions.keep [31]) 32 ⟨1, [127,103,73,47], 36, 127⟩ = true := by
  exact join_segment [⟨0, [191,127,103,73,47], 42, 191⟩, ⟨0, [383,127,103,73,47], 43, 383⟩]
    (all_cons_true s3 (all_cons_true s5 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s7 : valid (DivisorExclusions.keep [31]) 33 ⟨1, [103,73,47], 29, 103⟩ = true := by
  exact join_segment [⟨1, [127,103,73,47], 36, 127⟩]
    (all_cons_true s6 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s8 : valid (DivisorExclusions.keep [31]) 34 ⟨1, [73,47,13], 26, 73⟩ = true := by
  exact join_segment [⟨1, [103,73,47], 29, 103⟩]
    (all_cons_true s7 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s9 : valid (DivisorExclusions.keep [31]) 35 ⟨1, [47,37,13], 25, 47⟩ = true := by
  exact join_segment [⟨1, [73,47,13], 26, 73⟩]
    (all_cons_true s8 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s10 : valid (DivisorExclusions.keep [31]) 36 ⟨2, [37,13], 21, 37⟩ = true := by
  exact join_segment [⟨1, [47,37,13], 25, 47⟩]
    (all_cons_true s9 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s11 : valid (DivisorExclusions.keep [31]) 37 ⟨2, [19,13], 20, 19⟩ = true := by
  exact join_segment [⟨2, [37,13], 21, 37⟩]
    (all_cons_true s10 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s12 : valid (DivisorExclusions.keep [31]) 35 ⟨0, [103,19,17], 24, 103⟩ = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s13 : valid (DivisorExclusions.keep [31]) 36 ⟨0, [19,17,13], 21, 19⟩ = true := by
  exact join_segment [⟨0, [103,19,17], 24, 103⟩]
    (all_cons_true s12 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s14 : valid (DivisorExclusions.keep [31]) 37 ⟨0, [17,13,5], 19, 17⟩ = true := by
  exact join_segment [⟨0, [19,17,13], 21, 19⟩]
    (all_cons_true s13 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s15 : valid (DivisorExclusions.keep [31]) 38 ⟨2, [13,5], 18, 13⟩ = true := by
  exact join_segment [⟨2, [19,13], 20, 19⟩, ⟨0, [17,13,5], 19, 17⟩]
    (all_cons_true s11 (all_cons_true s14 rfl)) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s16 : valid (DivisorExclusions.keep [31]) 39 ⟨2, [7,5], 17, 7⟩ = true := by
  exact join_segment [⟨2, [13,5], 18, 13⟩]
    (all_cons_true s15 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem s17 : valid (DivisorExclusions.keep [31]) 40 ⟨2, [5], 14, 5⟩ = true := by
  exact join_segment [⟨2, [7,5], 17, 7⟩]
    (all_cons_true s16 rfl) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 100000000 in
theorem exhaustive : valid (DivisorExclusions.keep [31]) 41 ⟨3, [], 13, 3⟩ = true := by
  exact join_segment [⟨2, [5], 14, 5⟩]
    (all_cons_true s17 rfl) (by decide +kernel)

end RequireThirtyOne

/- Three forced divisors for the exponent-seven residue class. -/

namespace SevenDivisors

theorem forced {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (he : n.factorization 3=7) (ha : 262 ≤ padicValNat 2 n)
    (h16 : padicValNat 2 n % 16=8) : 5∣n ∧ 7∣n ∧ 31∣n := by
  obtain ⟨h5,h7⟩ := DivisorExclusions.five_seven hn hu he ha h16
  exact ⟨h5,h7,by simpa using DivisorExclusions.some_dvd [31] RequireThirtyOne.exhaustive hn hu he ha h16⟩

end SevenDivisors

#print axioms SevenDivisors.forced
