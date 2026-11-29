import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-! An integer test for incompatible sets of simple primes of a unitary perfect number. -/
namespace SevenAbundance
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem simple_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {S : Finset ℕ} (sub : S ⊆ n.primeFactors)
    (single : ∀p∈S,n.factorization p=1) :
    (∏p∈S,(p+1)) ≤ 2*(∏p∈S,p) := by
  let N := fun p : ℕ => 1+p^n.factorization p
  let D := fun p : ℕ => p^n.factorization p
  let T := n.primeFactors \ S
  have prodN := Finset.prod_sdiff (f:=N) sub
  have prodD := Finset.prod_sdiff (f:=D) sub
  have hh := (sum_udiv_of_isUnitaryPerfect hn).2
  rw [sum_udiv_eq_prod hn.2.ne'] at hh
  change (∏p∈T,N p)*(∏p∈S,N p) = _ at prodN
  change (∏p∈T,D p)*(∏p∈S,D p) = _ at prodD
  rw [show (∏p∈n.primeFactors,N p) = 2*n from hh] at prodN
  rw [show (∏p∈n.primeFactors,D p) = n from prod_primeFactors_pow_self hn.2.ne'] at prodD
  have hSN : (∏p∈S,N p) = ∏p∈S,(p+1) := Finset.prod_congr rfl (fun p hp => by simp [N,single p hp,Nat.add_comm])
  have hSD : (∏p∈S,D p) = ∏p∈S,p := Finset.prod_congr rfl (fun p hp => by simp [D,single p hp])
  rw [hSN] at prodN
  rw [hSD] at prodD
  have small : (∏p∈T,D p) ≤ ∏p∈T,N p := Finset.prod_le_prod
    (fun _ _ => Nat.zero_le _) (fun p _ => by simp [D,N])
  have pos : 0 < ∏p∈T,D p := Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).pos _
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    (∏p∈T,D p)*(∏p∈S,(p+1)) ≤ (∏p∈T,N p)*(∏p∈S,(p+1)) := Nat.mul_le_mul_right _ small
    _ = 2*n := prodN
    _ = (∏p∈T,D p)*(2*∏p∈S,p) := by rw [←prodD]; ring

def forbidden : Finset ℕ := {5,7,11,13,17,19,23,31,43,137,257,547}

set_option maxRecDepth 4096 in
theorem exclude {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (sub : forbidden ⊆ n.primeFactors) : False := by
  have small := simple_product hn sub (fun p hp => by
    have hm := sub hp
    have pr := Nat.prime_of_mem_primeFactors hm
    have pos := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hm)
    have other : ∀p∈forbidden,p≠2 ∧ p≠3 := by decide +kernel
    by_contra h
    exact (other p hp).2 ((hu p).mp ⟨pr,(other p hp).1,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩))
  exact (show ¬ (∏p∈forbidden,(p+1)) ≤ 2*(∏p∈forbidden,p) by decide +kernel) small
end SevenAbundance
#print axioms SevenAbundance.exclude
