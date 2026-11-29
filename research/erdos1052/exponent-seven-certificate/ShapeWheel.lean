import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-! A twelve-exponent residue pattern rejects divisibility by three, five, or
seven. The packed table is certified on its 105 by 12 residue domain. -/
namespace ShapeWheel

def mask (m : ℕ) : ℕ :=
  let bits := 0x11188836544428a9b2555222eee145aaa4d9514aaafff1118087774408a2bbb555222a6c55528ad94555aaafff101888653404aaabbb555220eee4518a2ddd555aaab6d111088536444aaabbb1452226ca514aaaddd555a28fff011880777444aaab29555202ca6555aaaddd145aaa6db110888777444a28bbb451022eee555aaa94d55528adb6111888777044aaa29b514222eee555a28ddd4518a2fff
  (bits >>> ((m % 105) * 12)) % 4096

def accepts (row k y : ℕ) : Bool := y ≤ 7 || (row >>> (k % 12)) % 2 == 1

private theorem row_correct :
    ∀ m : Fin 105, ∀ k : Fin 12,
      (2^k.val * m.val) % 3 ≠ 1 → (2^k.val * m.val) % 5 ≠ 1 →
      (2^k.val * m.val) % 7 ≠ 1 → (mask m.val >>> k.val) % 2 = 1 := by
  decide +kernel

theorem accepts_of_prime {m k y : ℕ} (hy : y.Prime) (shape : y+1=2^k*m) :
    accepts (mask m) k y = true := by
  by_cases hs : y ≤ 7
  · simp [accepts, hs]
  have hp : 2^k ≡ 2^(k%12) [MOD 105] := by
    calc
      2^k = (2^12)^(k/12)*2^(k%12) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
      _ ≡ 1^(k/12)*2^(k%12) [MOD 105] :=
        ((show 2^12 ≡ 1 [MOD 105] by decide).pow _).mul_right _
      _ = _ := by simp
  have hc := hp.mul (Nat.mod_modEq m 105).symm
  rw [← shape] at hc
  have hn3 : y%3 ≠ 0 := by
    intro h
    rcases (Nat.dvd_prime hy).mp (Nat.dvd_of_mod_eq_zero h) with h1 | h1 <;> omega
  have hn5 : y%5 ≠ 0 := by
    intro h
    rcases (Nat.dvd_prime hy).mp (Nat.dvd_of_mod_eq_zero h) with h1 | h1 <;> omega
  have hn7 : y%7 ≠ 0 := by
    intro h
    rcases (Nat.dvd_prime hy).mp (Nat.dvd_of_mod_eq_zero h) with h1 | h1 <;> omega
  have H := row_correct ⟨m%105,Nat.mod_lt _ (by decide)⟩ ⟨k%12,Nat.mod_lt _ (by decide)⟩
    (by have h : (y+1)%3 = _ := hc.of_dvd (by decide : 3 ∣ 105); dsimp; omega)
    (by have h : (y+1)%5 = _ := hc.of_dvd (by decide : 5 ∣ 105); dsimp; omega)
    (by have h : (y+1)%7 = _ := hc.of_dvd (by decide : 7 ∣ 105); dsimp; omega)
  simpa only [mask,Nat.mod_mod_of_dvd _ (dvd_refl _),accepts,hs,decide_false,
    Bool.false_or,beq_iff_eq] using H

end ShapeWheel
