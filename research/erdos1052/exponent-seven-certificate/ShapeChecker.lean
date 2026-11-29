import Transition
import Segments

namespace ShapeChecker
open FrontierChecker

/-- Enumerate only the products of affordable subsets, without carrying a
    complement through the enumeration. -/
def products : List ℕ → ℕ → List ℕ
  | [], _ => [1]
  | x :: xs, limit =>
    if x ≤ limit then
      products xs limit ++ (products xs (limit/x)).map (x*·)
    else products xs limit

theorem products_complete (E : List ℕ) (use : ℕ → Bool)
    (pos : ∀x∈E,0<x) (limit : ℕ) (room : (E.filter use).prod ≤ limit) :
    (E.filter use).prod ∈ products E limit := by
  induction E generalizing limit with
  | nil => simp [products]
  | cons x xs ih =>
    have xpos := pos x (by simp)
    have tail := fun q (hq : q ∈ xs) => pos q (by simp [hq])
    cases hh : use x with
    | false =>
      simp [hh] at room ⊢
      by_cases hx : x ≤ limit
      · simp [products, hx, ih tail _ room]
      · simpa [products, hx] using ih tail _ room
    | true =>
      simp [hh] at room ⊢
      have tailpos : 0 < (xs.filter use).prod :=
        List.prod_pos fun q hq => tail _ (List.mem_filter.mp hq).1
      have hx : x ≤ limit := le_trans (by simpa using Nat.mul_le_mul_left x tailpos) room
      unfold products
      rw [if_pos hx]
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨_, ih tail _ ((Nat.le_div_iff_mul_le xpos).mpr
        (by simpa [mul_comm] using room)), rfl⟩

def children (window : ℕ → ℕ → ℕ → List ℕ) (passes : ℕ → Bool) (s : State) (bound : ℕ) : List State :=
  (products s.E ((bound+1)/2)).flatMap fun d =>
  (List.range (s.r+1)).flatMap fun j =>
    let m := 3^j*d
    (window s.low bound m).filterMap fun k =>
      let v := 2^k*m
      let y := v-1
      if passes y then some ⟨s.r-j, y :: s.E.filter (fun q => v%q != 0), s.u+k, y⟩ else none

def valid (window : ℕ → ℕ → ℕ → List ℕ) (passes : ℕ → Bool) : ℕ → State → Bool
  | 0, _ => false
  | fuel+1, s =>
    let scale := 514*(3^s.r*s.E.prod)
    let binary := 2^s.u
    if scale ≤ binary then true else
    let den := scale*2^262 - binary*(2^262+1)
    if den = 0 then false else
    let bound := scale*2^262*(2*s.r+2*s.E.length+4)/den - 1
    if bound ≤ s.low then true else
    (children window passes s bound).all (valid window passes fuel)

def segment (window : ℕ → ℕ → ℕ → List ℕ) (passes : ℕ → Bool) (fuel : ℕ) (s : State) (delegated : List State) : Bool :=
  if scale s ≤ 2^s.u then true else
  if den s = 0 then false else
  if cap s ≤ s.low then true else
  (children window passes s (cap s)).all (fun t => delegated.contains t || valid window passes fuel t)

theorem next_child {window : ℕ → ℕ → ℕ → List ℕ}
    (complete : ∀ {low B m k y : ℕ}, 0 < m → 1 ≤ k → low < y → y ≤ B → 3 < y → y ∉ locked → y.Prime →
      y + 1 = 2^k*m → k ∈ window low B m) {passes : ℕ → Bool}
    (pass : ∀p, p.Prime → 3<p → p∉locked → passes p = true)
    {a Z y B : ℕ} {s : State} {P : Finset ℕ} (w : Realizes a Z s P)
    (hy : y∈P) (least : ∀q∈P,y≤q) (hb : y≤B) :
    ∃ t ∈ ShapeChecker.children window passes s B,
      Realizes a Z t (P.erase y) ∧ s.low<t.low ∧ t.low≤B := by
  obtain ⟨k,j,hk,hj,shape⟩ := FrontierChecker.next_shape w hy least
  let use := fun f => decide (f∣y+1)
  let d := (s.E.filter use).prod
  have py := w.primes _ hy
  have hp := pass y py.1 py.2.2.1 py.2.2.2
  have pos := fun x (hx : x ∈ s.E) => (w.frontPrimes _ hx).1.pos
  have dp : 0<d := List.prod_pos (fun x hx => pos x (List.mem_filter.mp hx).1)
  have pk : 2 ≤ 2^k := by simpa using (Nat.pow_le_pow_right (by decide : 0<2) hk)
  have pj : 0<3^j := by positivity
  have eq : y+1=2^k*(3^j*d) := by simpa [d,use,mul_assoc] using shape
  have p2 : 2 ≤ 2^k * 3^j := le_trans pk (by simpa using (Nat.mul_le_mul_left (2^k) pj))
  have room : d ≤ (B+1)/2 := by
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    have ht := Nat.mul_le_mul_right d p2
    rw [mul_assoc,←eq] at ht
    omega
  refine ⟨_, ?_, FrontierChecker.advance w hy least use hj shape, py.2.1, hb⟩
  apply List.mem_flatMap.mpr
  refine ⟨d, products_complete s.E use pos _ room, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨j,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨k, complete (Nat.mul_pos pj dp) hk py.2.1 hb py.2.2.1 py.2.2.2 py.1 eq, ?_⟩
  change (if passes (2^k*(3^j*d)-1) then some _ else none) = _
  rw [←eq]
  simp [hp, use, Nat.dvd_iff_mod_eq_zero]
  congr 1

theorem valid_sound {window : ℕ → ℕ → ℕ → List ℕ} {passes : ℕ → Bool} {Real : State → Prop}
    (overshoot : ∀s, Real s → scale s ≤ 2^s.u → False)
    (step : ∀s, Real s → 0 < den s →
      ∃ t ∈ ShapeChecker.children window passes s (cap s), Real t ∧ s.low < t.low ∧ t.low ≤ cap s)
    {fuel : ℕ} {s : State} (h : ShapeChecker.valid window passes fuel s = true) : ¬ Real s := by
  intro w
  induction fuel generalizing s with
  | zero => simp [ShapeChecker.valid] at h
  | succ fuel ih =>
    change (if scale s ≤ 2^s.u then true else if den s = 0 then false else
      if cap s ≤ s.low then true else
      (ShapeChecker.children window passes s (cap s)).all (ShapeChecker.valid window passes fuel)) = true at h
    by_cases a : scale s ≤ 2^s.u
    · exact overshoot s w a
    by_cases z : den s = 0
    · simp [a, z] at h
    obtain ⟨t, ht, wr, ls, le⟩ := step s w (Nat.pos_of_ne_zero z)
    have nc : ¬ cap s ≤ s.low := by omega
    simp only [if_neg a, if_neg z, if_neg nc, List.all_eq_true] at h
    exact ih (h t ht) wr

theorem join_segment {window : ℕ → ℕ → ℕ → List ℕ} {passes : ℕ → Bool} {fuel : ℕ} {s : State}
    (delegated : List State) (ready : delegated.all (ShapeChecker.valid window passes fuel) = true)
    (here : ShapeChecker.segment window passes fuel s delegated = true) : ShapeChecker.valid window passes (fuel+1) s = true := by
  unfold ShapeChecker.segment at here
  change (if scale s ≤ 2^s.u then true else if den s = 0 then false else
    if cap s ≤ s.low then true else
    (ShapeChecker.children window passes s (cap s)).all (ShapeChecker.valid window passes fuel)) = true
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

end ShapeChecker
