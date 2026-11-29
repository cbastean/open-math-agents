import Mathlib

/-! For odd s the number b^s+1 is a product of exactly τ(s)
nontrivial cyclotomic values. The factor at index 2 is b+1. -/

namespace ElevenCyclotomicSeeds
open Finset Polynomial

def indices (s : ℕ) : Finset ℕ := (2*s).divisors \ s.divisors

noncomputable def value (b d : ℕ) : ℕ := ((cyclotomic d ℤ).eval (b : ℤ)).natAbs

theorem factorization {b s : ℕ} (hb : 2≤b) (hs : Odd s) :
    (indices s).card = s.divisors.card ∧ 2∈indices s ∧ value b 2=b+1 ∧
    (∀ d∈indices s, 1<value b d) ∧ (∏ d ∈ indices s, value b d)=b^s+1 := by
  have hs0 : 0<s := by obtain ⟨j,hj⟩ := hs; omega
  have nonzero : 2*s≠0 := by omega
  have sd : s ∣ 2*s := dvd_mul_left _ _
  have subset : s.divisors ⊆ (2*s).divisors := by
    intro r hr
    exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hr).trans sd,nonzero⟩
  have cop : Nat.Coprime 2 s := Nat.coprime_two_left.mpr hs
  have card := cop.card_divisors_mul
  have two : (2 : ℕ).divisors.card=2 := by decide
  have one : 1∈s.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,hs0.ne'⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [indices,card_sdiff_of_subset subset,card,two]; omega
  · exact mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,nonzero⟩,
      fun h => hs.not_two_dvd_nat (Nat.dvd_of_mem_divisors h)⟩
  · simp only [value,Polynomial.cyclotomic_two,eval_add,eval_X,eval_one]
    exact congrArg Int.natAbs (show (b:ℤ)+1=((b+1:ℕ):ℤ) by push_cast; rfl)
  · intro d hd
    have hn := (mem_sdiff.mp hd).2
    have pos := Nat.pos_of_mem_divisors (mem_sdiff.mp hd).1
    have h2 : 1<d := by
      by_contra! h
      have hd1 : d=1 := by omega
      exact hn (hd1 ▸ one)
    exact (show 1≤b-1 by omega).trans_lt (sub_one_lt_natAbs_cyclotomic_eval h2 (by omega))
  · have he := congrArg (fun f : ℤ[X] => f.eval (b : ℤ))
        (X_pow_sub_one_mul_prod_cyclotomic_eq_X_pow_sub_one_of_dvd ℤ sd nonzero)
    simp only [eval_mul,eval_sub,eval_pow,eval_X,eval_one,eval_prod] at he
    have hp : (1:ℤ)<(b:ℤ)^s := one_lt_pow₀ (by exact_mod_cast (show 1<b by omega)) hs0.ne'
    have prod : (∏ d ∈ indices s, (cyclotomic d ℤ).eval (b : ℤ))=(b:ℤ)^s+1 := by
      apply mul_left_cancel₀ (a:=(b:ℤ)^s-1) (by omega)
      change ((b:ℤ)^s-1)*(∏ d ∈ (2*s).divisors \ s.divisors, _) = _
      rw [he, Nat.mul_comm 2 s, pow_mul, pow_two]
      ring
    have habs := congrArg Int.natAbsHom prod
    simp only [map_prod] at habs
    have aa := congrArg Int.natAbs (show (b:ℤ)^s+1=((b^s+1:ℕ):ℤ) by push_cast; rfl)
    exact habs.trans aa

end ElevenCyclotomicSeeds

#print axioms ElevenCyclotomicSeeds.factorization
