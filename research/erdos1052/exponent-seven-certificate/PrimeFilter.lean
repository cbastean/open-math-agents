import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

namespace PrimeFilter

/-- Binary exponentiation with primitive recursion on the number of exponent bits. -/
def powLoop (b m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, e =>
    let v := powLoop b m fuel (e / 2)
    let s := v*v % m
    if e%2 = 0 then s else s*b % m

theorem powLoop_spec (b m f e : ℕ) (h : e < 2^f) :
    powLoop b m f e = b^e % m := by
  induction f generalizing e with
  | zero =>
    have : e = 0 := by simpa using h
    simp [this,powLoop]
  | succ f ih =>
    have hl : e/2 < 2^f := by rw [pow_succ] at h; omega
    simp only [powLoop,ih _ hl,Nat.mod_mul_mod,Nat.mul_mod_mod]
    split <;> rename_i hh
    · have he : e = e/2+e/2 := by omega
      conv_rhs => rw [he,pow_add]
    · have he : e = (e/2+e/2)+1 := by omega
      conv_rhs => rw [he,pow_succ,pow_add]

def powMod (b e m : ℕ) : ℕ := powLoop b m (e.log2 + 1) e

theorem powMod_spec (b e m : ℕ) : powMod b e m = b^e % m :=
  powLoop_spec _ _ _ _ Nat.lt_log2_self

def trial : List ℕ :=
  [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]

def locked : List ℕ := [11,23,43,137,257,547]

/-- Trial division and Fermat compositeness witnesses. False certifies exclusion. -/
def passes (n : ℕ) : Bool :=
  3 < n && !locked.contains n &&
  trial.all (fun d => n == d || n%d != 0) &&
  (n ≤ 5 || [2,3,5].all (fun b => powMod b (n-1) n == 1))

theorem passes_of_prime {n : ℕ} (hp : n.Prime) (h3 : 3 < n)
    (hlock : n ∉ ([11,23,43,137,257,547] : List ℕ)) : passes n = true := by
  have hl : n ∉ locked := hlock
  have htrial : ∀ d ∈ trial, 1 < d := by decide
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_eq_eq_not,
    Bool.or_eq_true, List.all_eq_true, beq_iff_eq,
    bne_iff_ne, Bool.not_true]
  refine ⟨⟨⟨h3, ?_⟩, ?_⟩, ?_⟩
  · simpa using hl
  · intro d hd
    by_cases h : n%d = 0
    · exact Or.inl (((Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)).resolve_left
        (by have := htrial d hd; omega)).symm
    · exact Or.inr h
  · by_cases h5 : n ≤ 5
    · exact Or.inl h5
    refine Or.inr ?_
    intro b hb
    have hb' : 0 < b ∧ b ≤ 5 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl|rfl|rfl <;> decide
    have hcop := (hp.coprime_iff_not_dvd.mpr
      (fun hd => by have := Nat.le_of_dvd hb'.1 hd; omega)).symm
    have hfer := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hp] at hfer
    rw [powMod_spec]
    change b^(n-1) % n = 1 % n at hfer
    simpa only [Nat.mod_eq_of_lt hp.one_lt] using hfer

end PrimeFilter
