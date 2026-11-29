import FrontierChecker

/- The squarefree frontier factorization is from @drdedge, formal-conjectures PR 44080,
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

