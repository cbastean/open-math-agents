import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Uses the one-prime extension identity and its gap bound from @npnelson, note 216933. -/

namespace OMA.StrippedLift

/-- A Mersenne number that divides a successor of a power of two has exponent at most two. -/
theorem mersenne_gap {h b : ℕ} (hd : 2 ^ h - 1 ∣ 2 ^ b + 1) : h ≤ 2 := by
  by_contra! hh
  have hbig : 8 ≤ (2 : ℕ) ^ h := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ h)
  have hbase : (2 : ℕ)^h ≡ 1 [MOD 2 ^ h - 1] := by
    symm
    apply (Nat.modEq_iff_dvd' (by omega : 1 ≤ (2:ℕ)^h)).2
    exact dvd_refl _
  have hred : (2 : ℕ)^b ≡ 2^(b % h) [MOD 2^h-1] := by
    calc
      2^b = 2^(b%h) * (2^h)^(b/h) := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      _ ≡ 2^(b%h) * 1^(b/h) [MOD 2^h-1] :=
        (Nat.ModEq.refl _).mul (hbase.pow _)
      _ = _ := by simp
  have hzero : (2:ℕ)^b+1 ≡ 0 [MOD 2^h-1] := Nat.modEq_zero_iff_dvd.mpr hd
  have hr := Nat.modEq_zero_iff_dvd.mp ((hred.add_right 1).symm.trans hzero)
  have hrem : b%h < h := Nat.mod_lt _ (by omega)
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show b%h ≤ h-1 by omega)
  have heq : (2:ℕ)^h = 2^(h-1)*2 := by
    conv_lhs => rw [show h = (h-1)+1 by omega, pow_succ]
  have := Nat.le_of_dvd (show 0 < (2:ℕ)^(b%h)+1 by positivity) hr
  omega

/-- Two solutions at exponents a and a+h whose prime supports differ by one new prime. -/
theorem one_prime_extension {a h k d q : ℕ} {T : Finset ℕ}
    (hka : k ≤ a) (hq : q ∉ T)
    (hA : (2^a+1) * (∏ p ∈ T, (1+p)) = 2^(a+1-k) * d * (∏ p ∈ T, p))
    (hB : (2^(a+h)+1) * (∏ p ∈ insert q T, (1+p)) =
      2^(a+h+1-k) * d * (∏ p ∈ insert q T, p)) :
    h ≤ 2 ∧ (2^h-1)*q = 2^(a+h)+1 := by
  rw [Finset.prod_insert hq, Finset.prod_insert hq,
    show a+h+1-k = (a+1-k)+h by omega, pow_add (2:ℕ) (a+1-k) h] at hB
  have hz : (2^(a+h)+1)*(1+q) = 2^h*q*(2^a+1) := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < ∏ p ∈ T, (1+p) from
      Finset.prod_pos fun p _ => by omega)
    calc
      _ = (2^(a+h)+1) * ((1+q) * ∏ p ∈ T, (1+p)) := by ring
      _ = _ := hB
      _ = 2^h*q*(2^(a+1-k)*d*(∏ p ∈ T, p)) := by ring
      _ = _ := by rw [← hA]; ring
  have hs : 2^h-1+1 = (2:ℕ)^h := Nat.sub_add_cancel (Nat.one_le_two_pow)
  have heq : (2^h-1)*q = 2^(a+h)+1 := by
    rw [pow_add] at hz ⊢
    nlinarith only [hz, congrArg (fun n : ℕ => n*q) hs]
  exact ⟨mersenne_gap (heq ▸ dvd_mul_right _ _), heq⟩

end OMA.StrippedLift

namespace OMA.StrippedLift

/-- The rank counts the remaining possible positive one-prime extensions. -/
def extensionRank (a : ℕ) : ℕ :=
  if a % 6 = 3 then 3 else if a % 6 = 5 then 2 else if a % 6 = 1 then 1 else 0

theorem pow_two_mod_nine (b : ℕ) : 2^b ≡ 2^(b % 6) [MOD 9] := by
  calc
    2^b = 2^(b%6) * (2^6)^(b/6) := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ 2^(b%6) * 1^(b/6) [MOD 9] :=
      (Nat.ModEq.refl _).mul ((by decide : 2^6 ≡ 1 [MOD 9]).pow _)
    _ = _ := by simp

theorem lower_rank_of_prime_step {a h q : ℕ} (ha : 5 ≤ a) (hh : 0 < h) (ht : h ≤ 2)
    (hp : Nat.Prime q) (heq : (2^h-1)*q = 2^(a+h)+1) :
    extensionRank (a+h) < extensionRank a := by
  have hlarge : 2^6 ≤ 2^(a+h) := Nat.pow_le_pow_right (by decide) (by omega)
  have hq : q % 3 ≠ 0 := by
    intro hz
    have hEqThree := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero hz)
    have hcases : h = 1 ∨ h = 2 := by omega
    rcases hcases with rfl | rfl <;> norm_num at heq hlarge <;> omega
  have modNine : (2^h-1)*q % 9 = (2^((a+h)%6)+1) % 9 :=
    (congrArg (fun x : ℕ => x%9) heq).trans ((pow_two_mod_nine _).add_right 1)
  have modThree : (2^h-1)*q % 3 = (2^((a+h)%6)+1) % 3 :=
    (congrArg (fun x : ℕ => x%3) heq).trans (((pow_two_mod_nine _).of_dvd (by decide : 3 ∣ 9)).add_right 1)
  have rem := Nat.mod_lt (a+h) (by decide : 0 < 6)
  have hcases : h = 1 ∨ h = 2 := by omega
  have rr : (a+h)%6=0 ∨ (a+h)%6=1 ∨ (a+h)%6=2 ∨ (a+h)%6=3 ∨ (a+h)%6=4 ∨ (a+h)%6=5 := by omega
  rcases rr with re | re | re | re | re | re <;> rcases hcases with rfl | rfl
  all_goals rw [re] at modThree modNine
  all_goals try norm_num1 at modThree
  all_goals try norm_num1 at modNine
  all_goals unfold extensionRank; split_ifs <;> omega

theorem balanced_step_lowers_rank {a h k d q : ℕ} {T : Finset ℕ}
    (ha : 5 ≤ a) (hh : 0 < h) (hp : q.Prime) (hk : k ≤ a) (hq : q ∉ T)
    (hA : (2^a+1) * (∏ p ∈ T, (1+p)) = 2^(a+1-k) * d * (∏ p ∈ T, p))
    (hB : (2^(a+h)+1) * (∏ p ∈ insert q T, (1+p)) =
      2^(a+h+1-k) * d * (∏ p ∈ insert q T, p)) :
    extensionRank (a+h) < extensionRank a := by
  have ⟨hcap, heq⟩ := one_prime_extension hk hq hA hB
  exact lower_rank_of_prime_step ha hh hcap hp heq

theorem chain_length {d k m : ℕ} (a : ℕ → ℕ) (T : ℕ → Finset ℕ)
    (hstart : ∀ i ≤ m, 5 ≤ a i ∧ k ≤ a i)
    (hbal : ∀ i ≤ m, (2^(a i)+1) * (∏ p ∈ T i, (1+p)) =
      2^(a i+1-k) * d * (∏ p ∈ T i, p))
    (hstep : ∀ i < m, ∃ h q : ℕ, 0 < h ∧ a (i+1) = a i + h ∧ q.Prime ∧
      q ∉ T i ∧ T (i+1) = insert q (T i)) :
    m ≤ extensionRank (a 0) ∧ extensionRank (a 0) ≤ 3 := by
  have htotal (j : ℕ) (hj : j ≤ m) : j + extensionRank (a j) ≤ extensionRank (a 0) := by
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨h,q,hh,ha,hq,hout,hT⟩ := hstep j (by omega)
      obtain ⟨hl,hk⟩ := hstart j (by omega)
      have hnext := hbal (j+1) hj
      rw [ha,hT] at hnext
      have hdrop := balanced_step_lowers_rank (d := d) (T := T j) hl hh hq hk hout
        (hbal j (by omega)) hnext
      have := ih (by omega)
      rw [ha]
      omega
  constructor
  · have := htotal m le_rfl
    omega
  · unfold extensionRank
    split_ifs <;> decide

end OMA.StrippedLift
