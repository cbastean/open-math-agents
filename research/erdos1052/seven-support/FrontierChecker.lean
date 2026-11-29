import Mathlib

namespace FrontierChecker

structure State where
  r : ℕ
  E : List ℕ
  u : ℕ
  low : ℕ
  deriving DecidableEq, Repr

def root : State := ⟨3, [], 13, 3⟩

def scale (s : State) : ℕ := 514 * (3 ^ s.r * s.E.prod)

def den (s : State) : ℕ := scale s * 2^262 - 2^s.u * (2^262+1)

def cap (s : State) : ℕ :=
  scale s * 2^262 * (2*s.r + 2*s.E.length + 4) / den s - 1

/-- Enumerate a consumed product with its complementary frontier. Products
    already above the limit cannot occur in a successor within the bound. -/
def splits (limit : ℕ) : List ℕ → List (ℕ × List ℕ)
  | [] => [(1, [])]
  | x :: xs =>
    (splits limit xs).flatMap fun (d, rest) =>
      (d, x :: rest) :: (if 2*(x*d) ≤ limit then [(x*d, rest)] else [])

theorem split_complete (limit : ℕ) (E : List ℕ) (use : ℕ → Bool)
    (pos : ∀ x ∈ E, 0 < x) (room : 2*(E.filter use).prod ≤ limit) :
    ((E.filter use).prod, E.filter (fun x => !use x)) ∈ splits limit E := by
  induction E with
  | nil => simp [splits]
  | cons x xs ih =>
    have px := pos x (by simp)
    have tail := fun y (h : y ∈ xs) => pos y (by simp [h])
    cases h : use x with
    | false =>
      simp [h] at room ⊢
      apply List.mem_flatMap.mpr
      exact ⟨_, ih tail room, by simp⟩
    | true =>
      simp [h] at room ⊢
      have small : 2 * (xs.filter use).prod ≤ limit := by
        have hh := Nat.mul_le_mul_right (xs.filter use).prod px
        simp at hh
        omega
      apply List.mem_flatMap.mpr
      exact ⟨_, ih tail small, by simp [room]⟩

def powers (low bound d : ℕ) : List ℕ :=
  let first := ((low + 1) / d).log2 + 1
  let last := ((bound + 1) / d).log2
  List.range' first (last + 1 - first)

theorem power_complete {low bound d k y : ℕ} (hd : 0<d) (hk : 1≤k)
    (hy : low < y) (hb : y≤bound) (shape : y+1=2^k*d) :
    k ∈ powers low bound d := by
  have upper : 2^k ≤ (bound+1)/d := (Nat.le_div_iff_mul_le hd).mpr (by omega)
  have nz : (bound+1)/d ≠ 0 := by
    have pp : 0 < 2^k := by positivity
    omega
  have l : k ≤ ((bound+1)/d).log2 := (Nat.le_log2 nz).mpr upper
  have bot : ((low+1)/d).log2 < k := by
    by_cases hz : (low+1)/d = 0
    · simp [hz]; omega
    · apply (Nat.log2_lt hz).mpr
      apply (Nat.div_lt_iff_lt_mul hd).mpr
      omega
  simp only [powers, List.mem_range'_1]
  omega

def children (passes : ℕ → Bool) (s : State) (bound : ℕ) : List State :=
  (splits (bound+1) s.E).flatMap fun (d, rest) =>
  (List.range (s.r+1)).flatMap fun j =>
  let m := 3^j*d
  (powers s.low bound m).filterMap fun k =>
    let y := 2^k*m-1
    if passes y then some ⟨s.r-j, y :: rest, s.u+k, y⟩ else none

theorem child_complete {passes : ℕ → Bool} {s : State} {bound y j k : ℕ}
    (use : ℕ → Bool) (pos : ∀ f ∈ s.E, 0<f) (hy : s.low<y)
    (hb : y≤bound) (hj : j ≤ s.r) (hk : 1≤k) (hp : passes y = true)
    (eq : y+1=2^k*3^j*(s.E.filter use).prod) :
    (⟨s.r-j, y :: s.E.filter (fun x => !use x), s.u+k, y⟩ : State)
    ∈ children passes s bound := by
  let d := (s.E.filter use).prod
  have dp : 0<d := List.prod_pos (fun x hx => pos x (List.mem_filter.mp hx).1)
  have pw : 2 ≤ 2^k := by simpa using (Nat.pow_le_pow_right (by decide : 0<2) hk)
  have pj : 0<3^j := by positivity
  have e : y+1=2^k*(3^j*d) := by simpa [d, mul_assoc] using eq
  have p2 : 2 ≤ 2^k * 3^j := le_trans pw (by simpa using (Nat.mul_le_mul_left (2^k) pj))
  have room : 2*d ≤ bound+1 := by
    have ht := Nat.mul_le_mul_right d p2
    rw [mul_assoc, ←e] at ht
    omega
  apply List.mem_flatMap.mpr
  refine ⟨_, split_complete _ _ use pos room, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨j, List.mem_range.mpr (by omega), ?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨k, power_complete (Nat.mul_pos pj dp) hk hy hb e, ?_⟩
  have zz : 2^k*(3^j*d)-1 = y := by omega
  change (if passes (2^k*(3^j*d)-1) then
    some (⟨s.r-j, (2^k*(3^j*d)-1) :: _, s.u+k, 2^k*(3^j*d)-1⟩ : State) else none) = _
  simp [zz, hp]

/-- A finite exhaustion. A zero denominator is never accepted. -/
def valid (passes : ℕ → Bool) : ℕ → State → Bool
  | 0, _ => false
  | fuel+1, s =>
    if scale s ≤ 2^s.u then true else
    if den s = 0 then false else
    if cap s ≤ s.low then true else
    (children passes s (cap s)).all (valid passes fuel)

theorem valid_sound {passes : ℕ → Bool} {Real : State → Prop}
    (overshoot : ∀s, Real s → scale s ≤ 2^s.u → False)
    (step : ∀s, Real s → 0 < den s →
      ∃ t ∈ children passes s (cap s), Real t ∧ s.low < t.low ∧ t.low ≤ cap s)
    {fuel : ℕ} {s : State} (h : valid passes fuel s = true) : ¬ Real s := by
  intro w
  induction fuel generalizing s with
  | zero => simp [valid] at h
  | succ fuel ih =>
    by_cases a : scale s ≤ 2^s.u
    · exact overshoot s w a
    by_cases z : den s = 0
    · simp [valid, a, z] at h
    obtain ⟨t, ht, wr, ls, le⟩ := step s w (Nat.pos_of_ne_zero z)
    have nc : ¬ cap s ≤ s.low := by omega
    simp only [valid, if_neg a, if_neg z, if_neg nc, List.all_eq_true] at h
    exact ih (h t ht) wr

end FrontierChecker
