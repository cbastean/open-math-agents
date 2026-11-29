import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import Mathlib

/-! Each of the two exceptional components must supply a nonbasic odd prime,
and they cannot supply the same prime. This turns any simultaneous exclusion
of small seed primes into two distinct large members of the simple support. -/

namespace ElevenTwoSeeds
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem witnesses {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*(1+11^e)*∏ p ∈ P,(p+1) = 2^(m+1)*11^e*∏ p ∈ P,p)
    (hm : 6 ≤ m) (he : 6 ≤ e) (hm4 : m%4=2) (he4 : e%4=2) :
    ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ p ≠ 5 ∧ q ≠ 61 ∧
      p ∣ (2^m+1)/5 ∧ q ∣ (1+11^e)/122 := by
  have square {c : ℕ} (hc : c.Prime) (h2 : c ≠ 2) (h11 : c ≠ 11) :
      ¬ c*c ∣ (2^m+1)*(1+11^e) := fun hd =>
    S_sq hP (prime_dvd_prime_pow (z:=11) (e:=e) (by decide)) E hc h2
      (fun h => h11 (Finset.mem_singleton.mp h)) (hd.mul_right _)
  have bin := five_dvd_two_pow_add_one hm4
  have oddSeed : 122 ∣ 1+11^e :=
    (show 122 ∣ 1+11^2 by decide).trans (one_add_pow_dvd_of_odd_mul (e0:=2) he4)
  obtain ⟨a,ha⟩ := bin
  obtain ⟨b,hb⟩ := oddSeed
  have hA : 2^6 ≤ 2^m := Nat.pow_le_pow_right (by decide) hm
  have hB : 11^6 ≤ 11^e := Nat.pow_le_pow_right (by decide) he
  obtain ⟨p,hp,pa⟩ := Nat.exists_prime_and_dvd (show a ≠ 1 by omega)
  obtain ⟨q,hq,qb⟩ := Nat.exists_prime_and_dvd (show b ≠ 1 by omega)
  have dp : p ∣ 2^m+1 := ha ▸ pa.mul_left 5
  have dq : q ∣ 1+11^e := hb ▸ qb.mul_left 122
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (show ¬2 ∣ 2^m+1 by have := dvd_pow_self 2 (show m≠0 by omega); omega) dp
  have hm' : m=2*(m/2) := by omega
  have hp11 : p ≠ 11 := by
    rintro rfl
    rw [hm',pow_mul] at dp
    have hpow : (2^2:ℕ)^(m/2) = (2^(m/2))^2 := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    rw [hpow] at dp
    have no11 : ∀ j : Fin 11, (j.val^2+1)%11 ≠ 0 := by decide
    have h := no11 ⟨2^(m/2)%11, Nat.mod_lt _ (by decide)⟩
    exact h (((Nat.mod_modEq (2^(m/2)) 11).pow 2).add_right 1 |>.trans
      (show (2^(m/2))^2+1 ≡ 0 [MOD 11] from Nat.dvd_iff_mod_eq_zero.mp dp))
  have q2 : q ≠ 2 := by
    rintro rfl
    have hev : e=2*(e/2) := by omega
    have hmod : (1+11^e)%4=2 := by
      have hz := ((show 11^2 ≡ 1 [MOD 4] by decide).pow (e/2)).add_left 1
      rw [hev,pow_mul]
      calc
        (1+(11^2)^(e/2))%4 = (1+(1:ℕ)^(e/2))%4 := hz
        _ = 2 := by rw [one_pow]; decide
    omega
  have q11 : q ≠ 11 := by
    rintro rfl
    have := dvd_pow_self 11 (show e≠0 by omega)
    omega
  have p5 : p≠5 := by
    rintro rfl
    apply square (by decide : Nat.Prime 5) (by decide) (by decide)
    exact (ha ▸ Nat.mul_dvd_mul_left 5 pa : 5*5 ∣ 2^m+1).mul_right _
  have q61 : q≠61 := by
    rintro rfl
    have sq : 61*61 ∣ 122*b :=
      (Nat.mul_dvd_mul (by decide : 61 ∣ 122) qb)
    exact square (by decide : Nat.Prime 61) (by decide) (by decide) ((hb ▸ sq : 61*61 ∣ 1+11^e).mul_left _)
  have distinct : p≠q := by
    rintro rfl
    exact square hp hp2 hp11 (Nat.mul_dvd_mul dp dq)
  obtain ⟨_,binMem,_,_,_,_,oddMem,_⟩ :=
    facts hP (prime_dvd_prime_pow (z:=11) (e:=e) (by decide)) E
  refine ⟨p,binMem p hp hp2 (by simpa using hp11) dp,
    q,oddMem q hq q2 (by simpa using q11) dq,distinct,p5,q61,?_,?_⟩
  · simpa [ha] using pa
  · simpa [hb] using qb

end ElevenTwoSeeds

#print axioms ElevenTwoSeeds.witnesses
