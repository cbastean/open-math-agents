import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-! A next-prime bound for the residual seven-exponent balance. The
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
