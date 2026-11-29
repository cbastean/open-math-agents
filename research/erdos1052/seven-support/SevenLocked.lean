import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-! The exact residual identity after the two forced prime chains for exponent seven,
using the parent unitary divisor product formula of @adammcarter. -/

namespace SevenLocked

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

def base : Finset ℕ := {11,23,43,137,257,547}

set_option maxRecDepth 4096 in
theorem forced {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (he : n.factorization 3=7) (ha : 262 ≤ padicValNat 2 n) (h16 : padicValNat 2 n % 16=8) : base ⊆ n.primeFactors := by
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
  exact hbase

end SevenLocked
#print axioms SevenLocked.forced
