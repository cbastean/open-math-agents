import FrontierChecker

namespace FrontierChecker

/-- Check one segment. Every explicitly listed child is covered by a separate
    theorem, while all other children are checked by complete recursion. -/
def segment (passes : ℕ → Bool) (fuel : ℕ) (s : State) (delegated : List State) : Bool :=
  if scale s ≤ 2^s.u then true else
  if den s = 0 then false else
  if cap s ≤ s.low then true else
  (children passes s (cap s)).all
    (fun t => delegated.contains t || valid passes fuel t)

theorem join_segment {passes : ℕ → Bool} {fuel : ℕ} {s : State}
    (delegated : List State) (ready : delegated.all (valid passes fuel) = true)
    (here : segment passes fuel s delegated = true) : valid passes (fuel+1) s = true := by
  unfold segment at here
  simp only [valid]
  split
  · rfl
  next h =>
    rw [if_neg h] at here
    split
    next hz => simp [hz] at here
    next hz =>
      rw [if_neg hz] at here
      split
      · rfl
      next hcap =>
        rw [if_neg hcap] at here
        apply List.all_eq_true.mpr
        intro t ht
        by_cases hm : t ∈ delegated
        · exact List.all_eq_true.mp ready t hm
        · have H := List.all_eq_true.mp here t ht
          simpa [hm] using H

theorem all_cons_true {α : Type*} {v : α → Bool} {x : α} {xs : List α}
    (head : v x = true) (tail : xs.all v = true) : (x::xs).all v = true := by
  simp [head,tail]

end FrontierChecker
