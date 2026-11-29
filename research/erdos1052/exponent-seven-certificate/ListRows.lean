import ShapeRows

/-! Store every potentially admissible exponent together with its actual
successor prime candidate, so hot rows need no logarithms or exponentiation. -/
namespace ListRows
open ShapeRows

structure Row where
  key : ℕ
  through : ℕ
  hits : List (ℕ × ℕ)
  sound : ∀ k y, 1≤k → y≤through → y+1=2^k*key → eligible y → (k,y)∈hits

def checked (s : ShapeRows.Row) (cut : ℕ) (hits : List (ℕ × ℕ)) : Bool :=
  (List.range (cut+1)).all fun k => k == 0 || (k<64 && s.bits.testBit k) ||
    hits.contains (k,2^k*s.key-1)

def make (s : ShapeRows.Row) (cut bound : ℕ) (hits : List (ℕ × ℕ))
    (check : checked s cut hits = true)
    (limit : bound+1 < 2^(cut+1)*s.key) : Row := ⟨s.key,bound,hits,by
  intro k y hk hy ey elig
  have hc : k≤cut := by
    by_contra! h
    have hh : 2^(cut+1)*s.key ≤ 2^k*s.key :=
      Nat.mul_le_mul_right s.key (Nat.pow_le_pow_right (by decide : 0<2) h)
    omega
  have eqv : 2^k*s.key-1=y := by omega
  have a := List.all_eq_true.mp check k (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,decide_eq_true_eq,
    List.contains_iff_mem,eqv] at a
  rcases a with (h|⟨h64,hm⟩)|h
  · omega
  · exact False.elim (s.sound k h64 hm (by simpa only [eqv] using elig))
  · exact h⟩

def window (cold : ℕ → ℕ → ℕ → List ℕ) (lookup : ℕ → Row) (low bound d : ℕ) : List ℕ :=
  if bound+1 < 2*d then [] else
  let r := lookup d
  if r.key == d && bound ≤ r.through then
    r.hits.filterMap (fun (k,y) => if low<y && y≤bound then some k else none)
  else cold low bound d

theorem mem_window {lookup : ℕ → Row} {cold : ℕ → ℕ → ℕ → List ℕ}
    (complete : ∀ {lo hi d k y : ℕ}, 0<d → 1≤k → lo<y → y≤hi → y+1=2^k*d →
      eligible y → k ∈ cold lo hi d)
    {lo hi d k y : ℕ} (hd : 0<d) (hk : 1≤k) (hlo : lo<y) (hhi : y≤hi)
    (hs : y+1=2^k*d) (he : eligible y) : k∈window cold lookup lo hi d := by
  have two : 2≤2^k := Nat.pow_le_pow_right (by decide : 0<2) hk
  have room := Nat.mul_le_mul_right d two
  have enough : ¬hi+1<2*d := by omega
  simp only [window,if_neg enough]
  split
  · rename_i h
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    obtain ⟨eqr,hc⟩ := h
    have hit := (lookup d).sound k y hk (hhi.trans hc) (by rwa [eqr]) he
    exact List.mem_filterMap.mpr ⟨(k,y),hit,by simp [hlo,hhi]⟩
  · exact complete hd hk hlo hhi hs he

end ListRows
