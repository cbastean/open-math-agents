import PrimitivePair
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-! Binary roots in the odd-exponent 5 branch. @gregplumbly first recorded
the parity and clean-3 arguments in notes #199682–199685. The factorization
behind the primitive pair is due to Sophie Germain and was applied to this
branch by @leirosario97-debug in PR #39851. -/

namespace FivePrimitivePair

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (prod_eq_two_mul two_dvd_of_isUnitaryPerfect three_dvd_two_pow_add_one exists_prime_mod3)

private theorem binary_data {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (he : Odd (n.factorization 5))
    (hclean : ∀ p ∈ n.primeFactors, p≠2 → p≠5 → ¬3∣p+1) :
    padicValNat 2 n % 4=2 ∧
    ∀ p : ℕ, p.Prime → p≠2 → p ∣ 2^padicValNat 2 n+1 → p∈n.primeFactors := by
  let F := fun p : ℕ => 1+p^n.factorization p
  let m := padicValNat 2 n
  have hm2 : n.factorization 2=m := Nat.factorization_def n Nat.prime_two
  have hpos := Nat.prime_two.factorization_pos_of_dvd hn.2.ne' (two_dvd_of_isUnitaryPerfect hn)
  have hm : 0 < m := hm2 ▸ hpos
  have h2P : 2∈n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  have h5n := (dvd_pow_self 5 two_ne_zero).trans ((hS 5).mpr rfl).2.2
  have h5P : 5∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,h5n,hn.2.ne'⟩
  have E : ∏p∈n.primeFactors,F p=2*n := prod_eq_two_mul hn
  have F2 : F 2=2^m+1 := by dsimp [F]; rw [hm2,add_comm]
  have d2 : F 2∣2*n := E ▸ Finset.dvd_prod_of_mem F h2P
  have support {p : ℕ} (hp : p.Prime) (hp2 : p≠2) (hd : p∣2^m+1) :
      p∈n.primeFactors := by
    have h := hp.dvd_mul.mp ((F2 ▸ hd).trans d2)
    exact Nat.mem_primeFactors.mpr ⟨hp,h.resolve_left (fun eq => hp2
      ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp eq)),hn.2.ne'⟩
  refine ⟨?_,fun _ hp hp2 hd => support hp hp2 hd⟩
  have evenm : m%2=0 := by
    by_contra! h
    have h32 : 3∣F 2 := F2 ▸ three_dvd_two_pow_add_one (by omega)
    have h35 : 3∣F 5 := by
      have h6 := Odd.nat_add_dvd_pow_add_pow 5 1 he
      simp only [one_pow] at h6
      dsimp [F]; rw [add_comm]
      exact (by decide : 3∣5+1).trans h6
    have hsubset : ({2,5}:Finset ℕ)⊆n.primeFactors := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | h
      · exact h2P
      · exact Finset.mem_singleton.mp h ▸ h5P
    have d := Finset.prod_dvd_prod_of_subset _ _ F hsubset
    rw [Finset.prod_pair (by decide : (2:ℕ)≠5), E] at d
    have bad : 9∣2*n := (Nat.mul_dvd_mul h32 h35).trans d
    have bad' : 9∣n := (by decide : Nat.Coprime 9 2).dvd_of_dvd_mul_left bad
    have := (hS 3).mp ⟨Nat.prime_three,by decide,bad'⟩
    contradiction
  have mhalf : m=2*(m/2) := by omega
  have h3 : (2^m+1)%3=2 := by
    rw [mhalf,pow_mul,Nat.add_mod,Nat.pow_mod]
    norm_num
  obtain ⟨q,hq,hqd,hq3⟩ := exists_prime_mod3 _ h3
  have hq2 : q≠2 := by
    rintro rfl
    exact (by decide : ¬2∣1) ((Nat.dvd_add_right (dvd_pow_self 2 hm.ne')).mp hqd)
  have hq5 : q=5 := by
    by_contra h
    exact hclean q (support hq hq2 hqd) hq2 h (by omega)
  subst q
  change m%4=2
  by_contra! h
  have m4 : m=4*(m/4) := by omega
  have five := Nat.mod_eq_zero_of_dvd hqd
  rw [m4,pow_mul,Nat.add_mod,Nat.pow_mod] at five
  norm_num at five

private theorem sorted_bounds {r p q : ℕ} (hp : 2≤p) (hlt : p<q)
    (hdp : 12*r∣p-1) (hdq : 12*r∣q-1) : 12*r+1≤p ∧ 24*r+1≤q := by
  obtain ⟨u,hu⟩ := hdp
  obtain ⟨v,hv⟩ := hdq
  have hp' : p=12*r*u+1 := by omega
  have hq' : q=12*r*v+1 := by omega
  have hu0 : 0<u := by
    by_contra! h
    have hu0 : u=0 := by omega
    rw [hu0, mul_zero] at hp'
    omega
  have hvu : u<v := by
    by_contra! h
    have := Nat.mul_le_mul_left (12*r) h
    omega
  have h1 := Nat.mul_le_mul_left (12*r) (show 1≤u by omega)
  have h2 := Nat.mul_le_mul_left (12*r) (show 2≤v by omega)
  omega

/-- Each prime divisor r≥7 of half the binary exponent forces two different
simple prime factors of n, both congruent to 1 modulo 12r. Their exact orders
distinguish the pairs arising from different r. -/
theorem binary_prime_pair {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (he : Odd (n.factorization 5))
    (hclean : ∀ p ∈ n.primeFactors, p≠2 → p≠5 → ¬3∣p+1)
    (hr : r.Prime) (h7 : 7≤r) (hrd : r∣padicValNat 2 n / 2) :
    ∃ p q : ℕ, p<q ∧ p∈n.primeFactors ∧ q∈n.primeFactors ∧
      p∣2^(2*r)+1 ∧ q∣2^(2*r)+1 ∧ orderOf (2 : ZMod p)=4*r ∧
      orderOf (2 : ZMod q)=4*r ∧ (p%8=5 ∨ q%8=5) ∧
      12*r∣p-1 ∧ 12*r∣q-1 ∧ 12*r+1≤p ∧ 24*r+1≤q := by
  have ⟨hm,support⟩ := binary_data hn hS he hclean
  let m := padicValNat 2 n
  change m%4=2 at hm
  obtain ⟨j,hj⟩ := hrd
  change m/2=r*j at hj
  have oddj : j%2=1 := by
    have ht : (r*j)%2=1 := by omega
    rw [Nat.mul_mod] at ht
    by_contra! h
    have h0 : j%2=0 := by omega
    simp [h0] at ht
  have root : 2^(2*r)+1 ∣ 2^m+1 := by
    have mj : m=2*(r*j) := by omega
    rw [mj,←Nat.mul_assoc,pow_mul 2 (2*r) j]
    simpa only [one_pow] using Odd.nat_add_dvd_pow_add_pow (2^(2*r)) 1 (Nat.odd_iff.mpr oddj)
  have info {p : ℕ} (hp : p.Prime) (hd : p∣2^(2*r)+1) (ho : orderOf (2:ZMod p)=4*r) :
      p∈n.primeFactors ∧ 12*r∣p-1 := by
    let _ : Fact p.Prime := ⟨hp⟩
    have np2 : ¬p∣2 := by
      intro h
      have eq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
      subst p
      exact (by decide : ¬2∣1) ((Nat.dvd_add_right (dvd_pow_self 2 (by omega : 2*r≠0))).mp hd)
    have nz : (2:ZMod p)≠0 :=
      fun h => np2 ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h))
    have h4 := ZMod.orderOf_dvd_card_sub_one nz
    rw [ho] at h4
    have pp := hp.two_le
    have large := Nat.le_of_dvd (show 0<p-1 by omega) h4
    have hP := support p hp (by omega) (hd.trans root)
    have h3 := hclean p hP (by omega) (by omega)
    have n3 : ¬3∣p := fun h => (show p≠3 by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
    have nr3 : ¬3∣r := fun h => (show r≠3 by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp h).symm
    have cop : Nat.Coprime 3 (4*r) := (by decide : Nat.Coprime 3 4).mul_right
      (Nat.prime_three.coprime_iff_not_dvd.mpr nr3)
    have d := cop.mul_dvd_of_dvd_of_dvd (show 3∣p-1 by omega) h4
    exact ⟨hP,by simpa [←Nat.mul_assoc] using d⟩
  obtain ⟨p,q,hp,hq,hne,hdp,hdq,col,hop,hoq⟩ := pair_with_color hr h7
  obtain ⟨hP,dp⟩ := info hp hdp hop
  obtain ⟨hQ,dq⟩ := info hq hdq hoq
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨p,q,h,hP,hQ,hdp,hdq,hop,hoq,Or.inl col,dp,dq,sorted_bounds hp.two_le h dp dq⟩
  · exact ⟨q,p,h,hQ,hP,hdq,hdp,hoq,hop,Or.inr col,dq,dp,sorted_bounds hq.two_le h dq dp⟩

end FivePrimitivePair
