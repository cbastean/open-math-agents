import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! The powers of two and the odd core available to binary seed primes. -/
namespace SeedCapacity
open Finset

theorem seed_dyadic {p a : ℕ} (hp : p.Prime) (hseed : p ∣ 2^a+1) :
    ¬8 ∣ p+1 := by
  intro h8
  have hp8 : p % 8 = 7 := by omega
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨z,hz⟩ := (ZMod.exists_sq_eq_two_iff (p := p) (by omega)).mpr (Or.inr hp8)
  have hzero := (ZMod.natCast_eq_zero_iff (2^a+1) p).mpr hseed
  push_cast at hzero
  have he : (2 : ZMod p)^a = -1 := eq_neg_of_add_eq_zero_left hzero
  have hs : IsSquare (-1 : ZMod p) := ⟨z^a, by rw [←he,hz,mul_pow]⟩
  have := ZMod.exists_sq_eq_neg_one_iff.mp hs
  omega

/-- For any set of seed primes, all their odd shifts together draw on the core
and on the distinct support primes dividing at least one of the shifts. -/
theorem joint_capacity {a c u : ℕ} {S P : Finset ℕ}
    (hPS : P ⊆ S) (hprime : ∀ p ∈ S, p.Prime)
    (hseed : ∀ p ∈ P, p ∣ 2^a+1)
    (hbal : u * (∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ q ∈ S, q)) :
    (∏ p ∈ P, (p+1)) ∣ 4^P.card * c * (∏ q ∈ S.filter (fun q => ∃ p ∈ P, q ∣ p+1), q) := by
  classical
  let C := S.filter (fun q => ∃ p ∈ P, q ∣ p+1)
  have hm (p : ℕ) (hp : p ∈ P) : ∃ k m : ℕ, Odd m ∧ p+1 = 2^k*m ∧ k ≤ 2 := by
    obtain ⟨k,m,ho,h⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : p+1 ≠ 0)
    refine ⟨k,m,ho,h,?_⟩
    by_contra! hk
    have hd : 2^3 ∣ 2^k := pow_dvd_pow _ (by omega)
    exact seed_dyadic (hprime p (hPS hp)) (hseed p hp) (h ▸ dvd_mul_of_dvd_left hd m)
  choose k m hodd he hsmall using hm
  let O := ∏ p ∈ P.attach, m p.val p.property
  let D := ∏ p ∈ P.attach, 2^(k p.val p.property)
  have hsplit : (∏ p ∈ P, (p+1)) = D*O := by
    rw [← Finset.prod_attach P (fun p => p+1)]
    unfold D O
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun p _ => he p.val p.property)
  have hD : D ∣ 4^P.card := by
    have h := Finset.prod_dvd_prod_of_dvd (s := P.attach)
      (fun p : P => 2^(k p.val p.property)) (fun _ => 4) (fun p _ =>
        (pow_dvd_pow 2 (hsmall p.val p.property) : 2^(k p.val p.property) ∣ 2^2))
    simpa [D] using h
  have hO : O ∣ ∏ p ∈ P, (p+1) := hsplit ▸ dvd_mul_left _ _
  have hprod : (∏ p ∈ P, (p+1)) ∣ ∏ p ∈ S, (1+p) := by
    simpa only [Nat.add_comm 1] using Finset.prod_dvd_prod_of_subset P S (fun p => p+1) hPS
  have hfull := dvd_mul_of_dvd_right (hO.trans hprod) u
  rw [hbal] at hfull
  have htwo : Nat.Coprime O 2 :=
    Nat.coprime_prod_left_iff.mpr (fun p _ => (hodd p.val p.property).coprime_two_right)
  have hremaining : Nat.Coprime O (∏ q ∈ S \ C, q) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    obtain ⟨hqS,hqC⟩ := Finset.mem_sdiff.mp hq
    apply Nat.Coprime.symm
    apply (hprime q hqS).coprime_iff_not_dvd.mpr
    intro hqO
    obtain ⟨p,hp,hqp⟩ := ((hprime q hqS).prime.dvd_finsetProd_iff (fun p : ℕ => p+1)).mp
      (hqO.trans hO)
    exact hqC (Finset.mem_filter.mpr ⟨hqS,p,hp,hqp⟩)
  have hC : C ⊆ S := filter_subset _ _
  have hrew : 2*(2^a*c)*(∏ q ∈ S, q) =
      (c*(∏ q ∈ C, q)) * ((2*2^a)*(∏ q ∈ S \ C, q)) := by
    rw [← Finset.prod_sdiff hC (f := fun q : ℕ => q)]
    ring
  rw [hrew] at hfull
  have hoddPart := ((htwo.mul_right (htwo.pow_right a)).mul_right hremaining).dvd_of_dvd_mul_right hfull
  rw [hsplit, Nat.mul_assoc]
  exact Nat.mul_dvd_mul hD hoddPart

/-- A seed larger than the fixed cutoff must pass a large prime to the next
level of its own component. This is uniform in the exponent and in the support. -/
theorem large_seed_has_large_child {a c u p B : ℕ} {S : Finset ℕ} (hc : 0<c)
    (hprime : ∀ q ∈ S, q.Prime) (hp : p ∈ S) (hd : p ∣ 2^a+1)
    (hbal : u * (∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S, q))
    (hlarge : 4*c*B.factorial ≤ p) : ∃ q ∈ S, B < q ∧ q ∣ p+1 := by
  classical
  by_contra! h
  have hsub : {p} ⊆ S := Finset.singleton_subset_iff.mpr hp
  have hdiv := joint_capacity hsub hprime (by simpa using hd) hbal
  simp only [Finset.prod_singleton, Finset.card_singleton, pow_one, Finset.mem_singleton,
    exists_eq_left] at hdiv
  have hinc : S.filter (fun q => q ∣ p+1) ⊆ Finset.Ico 1 (B+1) := by
    intro q hq
    obtain ⟨hmem,hqd⟩ := Finset.mem_filter.mp hq
    have hpos := (hprime q hmem).pos
    exact Finset.mem_Ico.mpr ⟨hpos, by by_contra! hh; exact h q hmem (by omega) hqd⟩
  have hfactor := Finset.prod_dvd_prod_of_subset _ _ (fun q : ℕ => q) hinc
  rw [Finset.prod_Ico_id_eq_factorial] at hfactor
  have := Nat.le_of_dvd (by positivity : 0 < 4*c*B.factorial)
    (hdiv.trans (Nat.mul_dvd_mul_left (4*c) hfactor))
  omega

end SeedCapacity
