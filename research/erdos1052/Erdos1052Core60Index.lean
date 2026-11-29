import Mathlib

/-! Restrictions on the odd index after removing the 60 core.
Every divisor of the residual seed must be one modulo three. The two
Aurifeuillean factors give an obstruction for every divisor of the index. -/

namespace Core60Index

theorem divisors_mod_three {V : ℕ} (pos : 0 < V)
    (support : ∀ p, p.Prime → p ∣ V → p % 3 = 1) :
    ∀ x : ℕ, x ∣ V → x % 3 = 1 := by
  apply induction_on_primes
  · simp [pos.ne']
  · simp
  · intro p a hp ih h
    have dp : p ∣ V := (dvd_mul_right p a).trans h
    have da : a ∣ V := (dvd_mul_left a p).trans h
    rw [Nat.mul_mod, support p hp dp, ih da]

theorem seed_support {t z e V : ℕ} {Q : Finset ℕ} (ht : 0 < t)
    (hz : z.Prime) (z3 : z ≠ 3)
    (hq : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (seed : 4 ^ t + 1 = 5 * V) (cop : ¬ z ∣ V)
    (bal : V * (1 + z ^ e) * ∏ q ∈ Q, (q + 1) = 4 ^ (t - 1) * z ^ e * ∏ q ∈ Q, q) :
    ∀ x : ℕ, x ∣ V → x % 3 = 1 := by
  have right_ne : ¬3 ∣ 4 ^ (t - 1) * z ^ e * ∏ q ∈ Q, q := by
    rw [Nat.prime_three.dvd_mul, Nat.prime_three.dvd_mul]
    rintro ((h|h)|h)
    · exact (by decide : ¬3 ∣ 4) (Nat.prime_three.dvd_of_dvd_pow h)
    · exact z3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hz).mp (Nat.prime_three.dvd_of_dvd_pow h)).symm
    · obtain ⟨q,mem,d⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp h
      exact (hq q mem).2.2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hq q mem).1).mp d).symm
  have residues (q : ℕ) (mem : q∈Q) : q%3=1 := by
    have not_zero : ¬3∣q := fun d => (hq q mem).2.2
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hq q mem).1).mp d).symm
    have not_two : ¬3∣q+1 := by
      intro d
      apply right_ne
      rw [← bal]
      exact (d.trans (Finset.dvd_prod_of_mem (fun x : ℕ => x+1) mem)).trans (dvd_mul_left _ _)
    omega
  have Vpos : 0<V := by have := Nat.pow_pos (by decide : 0<4) (n:=t); omega
  apply divisors_mod_three Vpos
  intro p hp d
  have nd2 : p≠2 := by
    intro eq
    subst p
    have ds : 2∣4^t+1 := seed ▸ d.trans (dvd_mul_left V 5)
    have de : 2∣4^t := dvd_trans (by decide : 2∣4) (dvd_pow_self 4 ht.ne')
    omega
  have rd : p ∣ 4 ^ (t - 1) * z ^ e * ∏ q ∈ Q, q :=
    bal ▸ (d.trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
  rcases hp.dvd_mul.mp rd with lhs|prod
  · rcases hp.dvd_mul.mp lhs with four|zz
    · have : p∣2*2 := hp.dvd_of_dvd_pow four
      have d2 : p∣2 := (hp.dvd_mul.mp this).elim id id
      exact (nd2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp d2)).elim
    · exact (cop (((Nat.prime_dvd_prime_iff_eq hp hz).mp (hp.dvd_of_dvd_pow zz)) ▸ d)).elim
  · obtain ⟨q,mem,pq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp prod
    exact ((Nat.prime_dvd_prime_iff_eq hp (hq q mem).1).mp pq) ▸ residues q mem

private theorem obstruction {V f : ℕ} (clean : ∀ x : ℕ, x ∣ V → x%3=1)
    (hf : f ∣ 5*V) (h3 : f%3=2) (h5 : f%5≠0) : False := by
  have cp : f.Coprime 5 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_five).2
    (fun h => h5 (Nat.mod_eq_zero_of_dvd h)) |>.symm
  have := clean f (cp.dvd_of_dvd_mul_left hf)
  omega

private theorem factors (x : ℕ) (positive : 0<x) :
    4*x^4+1=(2*x*(x-1)+1)*(2*x*x+2*x+1) := by
  cases x with
  | zero => omega
  | succ y => simp only [Nat.succ_sub_one]; ring

theorem allowed_divisors {t V : ℕ} (odd : Odd t)
    (seed : 4^t+1=5*V) (clean : ∀ x : ℕ, x∣V → x%3=1) :
    ∀ d : ℕ, d∣t → d%8=1 ∨ d%8=3 := by
  intro d dd
  obtain ⟨m,hm⟩ := dd
  have ho : Odd (d*m) := hm ▸ odd
  have hd := (Nat.odd_mul.mp ho).1
  have hmOdd := (Nat.odd_mul.mp ho).2
  have div : 4^d+1 ∣ 5*V := by
    rw [←seed, hm, pow_mul]
    simpa using hmOdd.nat_add_dvd_pow_add_pow (x:=4^d) (y:=1)
  let k := d/8
  have split : d%8=1 ∨ d%8=3 ∨ d=8*k+5 ∨ d=8*k+7 := by
    dsimp [k]; obtain ⟨u,hu⟩ := hd; omega
  rcases split with yes|yes|h|h
  · exact Or.inl yes
  · exact Or.inr yes
  all_goals
    exfalso
    let u := 16^k
    have up : 0<u := pow_pos (by decide) _
    have ur : u % 15 = 1 := by
      change (16:ℕ)^k % 15=1
      rw [Nat.pow_mod]; norm_num
    have pow4 : 4^(8*k) = u^4 := by
      dsimp [u]
      calc
        4^(8*k) = (4^8)^k := pow_mul _ _ _
        _ = ((16:ℕ)^4)^k := rfl
        _ = (16^k)^4 := by rw [←pow_mul, mul_comm 4 k, pow_mul]
  · let x := 4*u
    have xp : 0<x := by dsimp [x]; omega
    have iden : 4^d+1 = (2*x*(x-1)+1)*(2*x*x+2*x+1) := by
      rw [←factors x xp, h, pow_add, pow4]; dsimp [x]; ring
    have xr : x%15=4 := by dsimp [x]; rw [Nat.mul_mod,ur]
    have c : x ≡ 4 [MOD 15] := xr
    have t2 := (Nat.ModEq.refl (n:=15) 2).mul c
    have fr : (2*x*x+2*x+1)%15=11 := ((t2.mul c).add t2).add (Nat.ModEq.refl 1)
    apply obstruction clean ((iden ▸ dvd_mul_left _ _).trans div)
    · omega
    · omega
  · let x := 8*u
    have xp : 0<x := by dsimp [x]; omega
    have iden : 4^d+1 = (2*x*(x-1)+1)*(2*x*x+2*x+1) := by
      rw [←factors x xp, h, pow_add, pow4]; dsimp [x]; ring
    have xr : x%15=8 := by dsimp [x]; rw [Nat.mul_mod,ur]
    have yr : (x-1)%15=7 := by omega
    have c : x ≡ 8 [MOD 15] := xr
    have b : x-1 ≡ 7 [MOD 15] := yr
    have fr : (2*x*(x-1)+1)%15=8 := (((Nat.ModEq.refl 2).mul c).mul b).add (Nat.ModEq.refl 1)
    apply obstruction clean ((iden ▸ dvd_mul_right _ _).trans div)
    · omega
    · omega

end Core60Index

namespace Core60Index

private theorem forced_mem {p a z e : ℕ} {Q : Finset ℕ}
    (prime : p.Prime) (odd : p≠2) (hz : z.Prime) (other : p≠z)
    (hq : ∀ q∈Q, q.Prime)
    (dvd : p∣4^a*z^e*∏q∈Q,q) : p∈Q := by
  rcases prime.dvd_mul.mp dvd with h|h
  · rcases prime.dvd_mul.mp h with h|h
    · have hd : p∣2*2 := prime.dvd_of_dvd_pow h
      have d2 := (prime.dvd_mul.mp hd).elim id id
      exact (odd ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp d2)).elim
    · exact (other ((Nat.prime_dvd_prime_iff_eq prime hz).mp (prime.dvd_of_dvd_pow h))).elim
  · obtain ⟨q,mem,pq⟩ := (Prime.dvd_finsetProd_iff prime.prime _).mp h
    exact ((Nat.prime_dvd_prime_iff_eq prime (hq q mem)).mp pq) ▸ mem

private def sieve : List (ℕ × ℕ × ℕ) :=
  [(11,2113,151),(17,137,3),(19,229,5),(41,10169,3),(43,173,3),
   (59,1181,3),(67,269,3),(73,293,3),(83,997,499),(89,1069,5),
   (97,389,3),(107,857,3),(113,58309,5)]

private theorem covers : ∀ d : Fin 131, d.val.Prime → d.val≠3 →
    (d.val%8=1 ∨ d.val%8=3) → ∃ row ∈ sieve, row.1=d.val := by decide +kernel

private theorem checked : ∀ row ∈ sieve, row.2.1.Prime ∧ row.2.1≠2 ∧ row.2.1≠5 ∧
    row.2.1∣4^row.1+1 ∧ row.2.2∣row.2.1+1 ∧
    row.2.2∈({3,5,151,499} : Finset ℕ) := by
  intro row h
  simp only [sieve,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst row <;>
    exact ⟨by norm_num1, by decide +kernel⟩

/-- All prime factors of the odd index are at least 131. This result
only requires three of the listed exclusions on the repeated prime. -/
theorem index_floor {t z e V : ℕ} {Q : Finset ℕ} (ht : 1<t) (odd : Odd t)
    (t3 : ¬3∣t) (hz : z.Prime) (large : 23≤z) (z151 : z≠151) (z499 : z≠499)
    (hq : ∀ q∈Q, q.Prime ∧ q≠2 ∧ q≠3 ∧ q≠5)
    (seed : 4^t+1=5*V) (cop : ¬z∣V)
    (bal : V*(1+z^e)*(∏ q∈Q,(q+1))=4^(t-1)*z^e*(∏q∈Q,q)) :
    131≤t.minFac := by
  let d := t.minFac
  have dp : d.Prime := Nat.minFac_prime (by omega)
  have dt : d∣t := Nat.minFac_dvd t
  have clean := seed_support (by omega : 0<t) hz (by omega)
    (fun q mem => ⟨(hq q mem).1,(hq q mem).2.1,(hq q mem).2.2.1⟩) seed cop bal
  have residues := allowed_divisors odd seed clean d dt
  by_contra! low
  have d3 : d≠3 := fun h => t3 (h ▸ dt)
  obtain ⟨row, rowmem, idx⟩ := covers ⟨d,low⟩ dp d3 residues
  obtain ⟨hp,h2,h5,dv,ds,tail⟩ := checked row rowmem
  obtain ⟨m,hm⟩ := dt
  have hom : Odd (d*m) := hm ▸ odd
  have div : 4^d+1∣5*V := by
    rw [←seed,hm,pow_mul]
    simpa using (Nat.odd_mul.mp hom).2.nat_add_dvd_pow_add_pow (x:=4^d) (y:=1)
  rw [idx] at dv
  have inV := (hp.dvd_mul.mp (dv.trans div)).resolve_left
    (fun w => h5 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp w))
  have pr := fun q (h : q∈Q) => (hq q h).1
  have mem : row.2.1∈Q := forced_mem hp h2 hz (by intro h; exact cop (h ▸ inV)) pr
    (bal ▸ (inV.trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _))
  have child {p q : ℕ} (pm : p∈Q) (qp : q.Prime) (q2 : q≠2) (qz : q≠z)
      (qd : q∣p+1) : q∈Q := by
    apply forced_mem qp q2 hz qz pr
    rw [←bal]
    exact (qd.trans (Finset.dvd_prod_of_mem (fun k : ℕ => k+1) pm)).trans (dvd_mul_left _ _)
  have n3 : 3∉Q := fun w => (hq 3 w).2.2.1 rfl
  have n5 : 5∉Q := fun w => (hq 5 w).2.2.2 rfl
  have n19 : 19∉Q := fun h => n5 (child h (by decide) (by decide) (by omega) (by decide))
  have n151 : 151∉Q := fun h => n19 (child h (by decide) (by decide) (by omega) (by decide))
  have n499 : 499∉Q := fun h => n5 (child h (by decide) (by decide) (by omega) (by decide))
  simp only [Finset.mem_insert,Finset.mem_singleton] at tail
  rcases tail with h|h|h|h <;> rw [h] at ds
  · exact n3 (child mem (by decide) (by decide) (by omega) ds)
  · exact n5 (child mem (by decide) (by decide) (by omega) ds)
  · exact n151 (child mem (by decide) (by decide) (by omega) ds)
  · exact n499 (child mem (by norm_num1) (by decide) (by omega) ds)

end Core60Index

namespace Core60Index

/-- Removing 5 removes its entire contribution when the odd index is
coprime to 5. -/
theorem five_absent {t V : ℕ} (ht : Odd t) (ht5 : ¬5∣t) (seed : 4^t+1=5*V) :
    ¬5∣V := by
  rintro ⟨m,hm⟩
  have pd : 25∣4^t+1 := ⟨m,by rw [seed,hm]; ring⟩
  have zero := Nat.mod_eq_zero_of_dvd pd
  let a := t/10
  let b := t%10
  have exp : t=10*a+b := by dsimp [a,b]; omega
  have one : (4^10)^a ≡ 1 [MOD 25] := by
    simpa using (show (4:ℕ)^10 ≡ 1 [MOD 25] by decide).pow a
  have red : 4^t+1 ≡ 4^b+1 [MOD 25] := by
    rw [exp,pow_add,pow_mul]
    simpa using (one.mul (Nat.ModEq.refl (4^b))).add (Nat.ModEq.refl 1)
  have impossible : ∀ k : Fin 10, Odd k.val → ¬5∣k.val → (4^k.val+1)%25≠0 := by decide
  have hb : b<10 := Nat.mod_lt _ (by decide)
  have bh : Odd b := by obtain ⟨w,hw⟩ := ht; exact ⟨b/2,by omega⟩
  exact impossible ⟨b,hb⟩ bh (by change ¬5∣b; omega) (Eq.trans (show (4^b+1)%25=(4^t+1)%25 from red.symm) zero)

/-- Every prime in the residual numerator has an arithmetic progression
condition whose modulus includes a prime divisor of the index. -/
theorem residual_order {t V p : ℕ} (odd : Odd t) (t3 : ¬3∣t)
    (seed : 4^t+1=5*V) (hp : p.Prime) (dp : p∣V) (not5 : p≠5)
    (clean : ∀ x : ℕ, x∣V → x%3=1) :
    ∃ d : ℕ, d.Prime ∧ d∣t ∧ 12*d∣p-1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have ds : p∣4^t+1 := seed ▸ dp.trans (dvd_mul_left V 5)
  have hz : (4 : ZMod p)^t+1=0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (4^t+1) p).2 ds
  have hpow : (-(4 : ZMod p))^t=1 := by rw [odd.neg_pow]; linear_combination -hz
  have hn : -(4 : ZMod p) ≠ 0 := by
    intro h
    simp [h,zero_pow odd.pos.ne'] at hpow
  have hnot : -(4 : ZMod p) ≠ 1 := by
    intro h
    apply not5
    apply (Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp
    apply (ZMod.natCast_eq_zero_iff 5 p).mp
    push_cast
    linear_combination -h
  let o := orderOf (-(4:ZMod p))
  have ot : o∣t := orderOf_dvd_of_pow_eq_one hpow
  have op : o∣p-1 := ZMod.orderOf_dvd_card_sub_one hn
  have on : o≠1 := fun h => hnot (orderOf_eq_one_iff.mp h)
  let d := o.minFac
  have pr : d.Prime := Nat.minFac_prime on
  have dt : d∣t := (Nat.minFac_dvd o).trans ot
  have dv : d∣p-1 := (Nat.minFac_dvd o).trans op
  have d2 : d≠2 := by intro h; have := h ▸ dt; obtain ⟨w,hw⟩ := odd; omega
  have d3 : d≠3 := fun h => t3 (h ▸ dt)
  have d12 : d.Coprime 12 := pr.coprime_iff_not_dvd.mpr (by
    intro h
    have : d∣2*(2*3) := h
    rcases pr.dvd_mul.mp this with hh|hh
    · exact d2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp hh)
    · rcases pr.dvd_mul.mp hh with h2|h3
      · exact d2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h2)
      · exact d3 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp h3))
  have h4 : p%4≠3 := ZMod.mod_four_ne_three_of_sq_eq_neg_one (y := (2:ZMod p)^t) (by
    rw [←pow_mul,mul_comm t 2,pow_mul]
    norm_num at hz ⊢
    linear_combination hz)
  have h3 := clean p dp
  have p2 : p≠2 := by rintro rfl; contradiction
  obtain ⟨w,hw⟩ := hp.odd_of_ne_two p2
  exact ⟨d,pr,dt,d12.symm.mul_dvd_of_dvd_of_dvd (by omega) dv⟩

end Core60Index

namespace Core60Index

private theorem residual_factor {a W : ℕ} (big : 5<a) (div : a∣5*W) (no5 : ¬5∣W) :
    ∃ p : ℕ, p.Prime ∧ p∣a ∧ p∣W ∧ p≠5 := by
  by_cases five : 5∣a
  · obtain ⟨b,rfl⟩ := five
    have bw : b∣W := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<5) div
    have prime := Nat.minFac_prime (show b≠1 by omega)
    have db := Nat.minFac_dvd b
    have dw := db.trans bw
    exact ⟨_,prime,db.trans (dvd_mul_left _ _),dw,fun h => no5 (h ▸ dw)⟩
  · have prime := Nat.minFac_prime (show a≠1 by omega)
    have da := Nat.minFac_dvd a
    have ne : a.minFac≠5 := fun h => five (h ▸ da)
    have dw := (prime.dvd_mul.mp (da.trans div)).resolve_left
      (fun h => ne ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_five).mp h))
    exact ⟨_,prime,da,dw,ne⟩

/-- Each prime index divisor s produces two distinct prime divisors of the
residual seed. Both lie in the progression 1 modulo 12s and neither exceeds
the larger of the two Aurifeuillean factors. -/
theorem two_residual_primes {s t V : ℕ} (todd : Odd t) (t3 : ¬3∣t) (t5 : ¬5∣t)
    (seed : 4^t+1=5*V) (clean : ∀ x : ℕ, x∣V → x%3=1)
    (spr : s.Prime) (st : s∣t) (s7 : 7 ≤ s) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣V ∧ q∣V ∧
      12*s∣p-1 ∧ 12*s∣q-1 ∧ max p q≤2^s+2^((s+1)/2)+1 := by
  obtain ⟨m,hm⟩ := st
  have om : Odd (s*m) := hm ▸ todd
  have hs := (Nat.odd_mul.mp om).1
  have div : 4^s+1∣5*V := by
    rw [←seed,hm,pow_mul]
    simpa using (Nat.odd_mul.mp om).2.nat_add_dvd_pow_add_pow (x:=4^s) (y:=1)
  have five : 5∣4^s+1 := by simpa using hs.nat_add_dvd_pow_add_pow (x:=4) (y:=1)
  obtain ⟨W,hW⟩ := five
  rw [hW] at div
  have wv := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<5) div
  have w5 : ¬5∣W := fun h => five_absent todd t5 seed (h.trans wv)
  obtain ⟨k,hk⟩ := hs
  let x := 2^k
  have kg : 2≤k := by omega
  have xg : 4≤x := Nat.pow_le_pow_right (by decide : 0<2) kg
  let A := 2*x*(x-1)+1
  let B := 2*x*x+2*x+1
  have rel : B=A+4*x := by
    dsimp [A,B]
    have xx : x-1+1=x := by omega
    generalize x-1=y at *
    nlinarith only [congrArg (fun n : ℕ => 2*x*n) xx]
  have eqA : 4^s+1=A*B := by
    change 4^s+1=(2*x*(x-1)+1)*(2*x*x+2*x+1)
    rw [←factors x (by omega),hk,pow_succ]
    have aux : (4:ℕ)^(2*k)=x^4 := by
      dsimp [x]
      calc
        4^(2*k) = (4^2)^k := pow_mul _ _ _
        _ = ((2:ℕ)^4)^k := rfl
        _ = (2^k)^4 := by rw [←pow_mul,mul_comm 4 k,pow_mul]
    rw [aux]; ring
  have bigA : 5<A := by
    have yy : 2≤x-1 := by omega
    have bound := Nat.mul_le_mul (show 4≤2*x by omega) yy
    dsimp [A]; omega
  have eqb : B=2^s+2^((s+1)/2)+1 := by
    have half : (s+1)/2=k+1 := by omega
    rw [half,hk,pow_succ,pow_succ,pow_mul]
    dsimp [B,x]
    rw [show (4:ℕ)=2*2 by decide,mul_pow]
    ring
  have ab : A*B=5*W := eqA.symm.trans hW
  obtain ⟨p,pp,pa,pw,p5⟩ := residual_factor bigA (ab ▸ dvd_mul_right A B) w5
  obtain ⟨q,qp,qb,qw,q5⟩ := residual_factor (by omega : 5<B) (ab ▸ dvd_mul_left B A) w5
  have ne : p≠q := by
    rintro rfl
    rw [rel] at qb
    have sub : p∣4*x := (Nat.dvd_add_iff_right pa).mpr qb
    have not2 : p≠2 := by
      have := clean p (pw.trans wv)
      omega
    have odd {i : ℕ} (h : p∣2^i) : False := not2
      ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow h))
    rcases pp.dvd_mul.mp sub with a|b
    · exact odd (i:=2) a
    · exact odd (i:=k) b
  have ord (p' : ℕ) (pp' : p'.Prime) (dw : p'∣W) (ne5 : p'≠5) : 12*s∣p'-1 := by
    obtain ⟨d,dpr,dd,ord⟩ := residual_order (show Odd s from ⟨k,hk⟩)
      (fun h => t3 (h.trans (show s∣t from ⟨m,hm⟩))) hW pp' dw ne5
      (fun a h => clean a (h.trans wv))
    exact ((Nat.prime_dvd_prime_iff_eq dpr spr).mp dd) ▸ ord
  exact ⟨p,q,pp,qp,ne,pw.trans wv,qw.trans wv,ord _ pp pw p5,ord _ qp qw q5,
    eqb ▸ max_le ((Nat.le_of_dvd (by omega) pa).trans (by omega)) (Nat.le_of_dvd (by omega) qb)⟩

end Core60Index

namespace Core60Index

set_option maxRecDepth 4000 in
/-- Necessary conditions for the exact core-60 hypothesis in PR 45770. -/
theorem constraints : ∀ t z e V : ℕ, ∀ Q : Finset ℕ,
    1 < t → Odd t → ¬ 3 ∣ t → z.Prime → (z ∈ ({23, 37, 41, 53} : Finset ℕ) ∨ (61 ≤ z ∧ z < 823 ∧
      z ∉ ({67, 73, 89, 101, 103, 107, 109, 113, 127, 131, 149, 151, 163, 167, 179, 181, 191, 193, 197,
      211, 223, 227, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313,
      317, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
      439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557,
      563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
      661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787,
      797, 809, 811, 821} : Finset ℕ))) →
    0 < e → e % 32 = 0 → (2 * t) % 20 ≠ 10 → (2 * t) % 28 ≠ 14 →
    (∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ z ∧ q ∉ ({3, 5} : Finset ℕ)) →
    4 ^ t + 1 = 5 * V → ¬ z ∣ V →
    V * (1 + z ^ e) * ∏ q ∈ Q, (q + 1) = 4 ^ (t - 1) * z ^ e * ∏ q ∈ Q, q →
    131 ≤ t.minFac ∧
    (∀ d : ℕ, d∣t → d%8=1 ∨ d%8=3) ∧
    (∀ p : ℕ, p.Prime → p∣V → 12*t.minFac+1≤p) ∧
    (∀ s : ℕ, s.Prime → s∣t → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧
      p∣V ∧ q∣V ∧ 12*s∣p-1 ∧ 12*s∣q-1 ∧ max p q≤2^s+2^((s+1)/2)+1) := by
  intro t z e V Q ht odd t3 hz listed _ _ t5mod _ hQ seed cop bal
  have info : 23≤z ∧ z≠151 ∧ z≠499 := by
    rcases listed with small|tail
    · simp only [Finset.mem_insert,Finset.mem_singleton] at small
      omega
    · refine ⟨by omega, ?_, ?_⟩ <;> rintro rfl <;> apply tail.2.2 <;>
        simp only [Finset.mem_insert, Finset.mem_singleton] <;>
        repeat' first | exact Or.inl rfl | exact Or.inl True.intro | exact True.intro | apply Or.inr
  have t5 : ¬5∣t := by obtain ⟨k,hk⟩ := odd; omega
  have small := fun q (m : q∈Q) => (hQ q m).2.2.2
  have qs : ∀q∈Q, q.Prime ∧ q≠2 ∧ q≠3 ∧ q≠5 := by
    intro q m
    have h := small q m
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h
    exact ⟨(hQ q m).1,(hQ q m).2.1,h⟩
  have clean := seed_support (by omega : 0<t) hz (by omega)
    (fun q m => ⟨(qs q m).1,(qs q m).2.1,(qs q m).2.2.1⟩) seed cop bal
  have floor := index_floor ht odd t3 hz info.1 info.2.1 info.2.2 qs seed cop bal
  refine ⟨floor,allowed_divisors odd seed clean,?_,?_⟩
  · intro p pp dv
    obtain ⟨d,dp,dt,dd⟩ := residual_order odd t3 seed pp dv
      (fun h => five_absent odd t5 seed (h ▸ dv)) clean
    have low := Nat.minFac_le_of_dvd dp.two_le dt
    have up := Nat.le_of_dvd (show 0<p-1 by have := pp.two_le; omega) dd
    omega
  · intro s sp st
    exact two_residual_primes odd t3 t5 seed clean sp st
      (by have := Nat.minFac_le_of_dvd sp.two_le st; omega)

end Core60Index

#print axioms Core60Index.seed_support
#print axioms Core60Index.allowed_divisors
#print axioms Core60Index.index_floor
#print axioms Core60Index.five_absent
#print axioms Core60Index.residual_order
#print axioms Core60Index.two_residual_primes
#print axioms Core60Index.constraints
