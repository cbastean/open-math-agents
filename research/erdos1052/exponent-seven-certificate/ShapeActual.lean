import ShapeChecker
import FrontierChecker
import Transition
import PrimeFilter
import E7Gap
import E7Bridge

/-! Connect an exhaustive finite frontier check to a unitary perfect number. -/

namespace ShapeActual

open FrontierChecker

theorem impossible_of_checked_with {window : ℕ → ℕ → ℕ → List ℕ}
    (complete : ∀ {low B m k y : ℕ}, 0 < m → 1 ≤ k → low < y → y ≤ B → 3 < y → y ∉ locked → y.Prime →
      y + 1 = 2^k*m → k ∈ window low B m) {passes : ℕ → Bool} {fuel : ℕ}
    (pass : ∀ p, p.Prime → 3<p → p∉locked → passes p=true)
    (certificate : ShapeChecker.valid window passes fuel root = true)
    {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (he : n.factorization 3=7) (ha : 262 ≤ padicValNat 2 n)
    (h16 : padicValNat 2 n % 16=8) : False := by
  classical
  let a := padicValNat 2 n
  obtain ⟨Z,P0,hZ,hpr,hb⟩ := E7Bridge.initial hn hu he ha h16
  let R := fun s : State => ∃ P : Finset ℕ, Realizes a Z s P
  have initial : R root := by
    refine ⟨P0,?_,?_,?_,?_⟩
    · simp [root]
    · simp [root]
    · intro p hp
      obtain ⟨pr,gt,avoid⟩ := hpr p hp
      exact ⟨pr,gt,gt,avoid⟩
    · simpa [root,a] using hb
  have overshoot (s : State) (w : R s) (hs : scale s ≤ 2^s.u) : False := by
    obtain ⟨P,w⟩ := w
    have ef : 0<s.E.prod := List.prod_pos (fun f hf => (w.frontPrimes _ hf).1.pos)
    have lt := E7Gap.above_impossible (Nat.mul_pos (by positivity : 0<3^s.r) ef) hZ
      (fun p hp => (w.primes p hp).1.pos) w.eqn
    exact (not_le_of_gt lt) hs
  have next (s : State) (w : R s) (hd : 0 < den s) :
      ∃ t ∈ ShapeChecker.children window passes s (cap s), R t ∧ s.low<t.low ∧ t.low≤cap s := by
    obtain ⟨P,w⟩ := w
    have bound {y : ℕ} (hy : 4≤y) (least : ∀q∈P,y≤q) : y≤cap s := by
      have eq := E7Gap.next_cap ha hZ hy
        (fun f hf => ⟨(w.frontPrimes f hf).1,(w.frontPrimes f hf).2.2⟩)
        (fun q hq => by
          obtain ⟨pr,gt,g3,hl⟩ := w.primes q hq
          have nd : q≠257 := by rintro rfl; exact hl (by decide)
          exact ⟨pr,least q hq,gt,g3,nd⟩) w.eqn
      change (y+1)*den s ≤ scale s*2^262*(2*s.r+2*s.E.length+4) at eq
      have d := (Nat.le_div_iff_mul_le hd).mpr eq
      unfold cap
      omega
    have ne : P.Nonempty := by
      by_contra h
      have empty := Finset.not_nonempty_iff_eq_empty.mp h
      have hh := bound (y:=cap s+5) (by omega) (by simp [empty])
      omega
    let y := P.min' ne
    have hy : y∈P := Finset.min'_mem _ _
    have least : ∀q∈P,y≤q := fun q hq => Finset.min'_le _ _ hq
    have hbnd := bound (show 4≤y from (w.primes y hy).2.2.1) least
    obtain ⟨t,ht,wt,lt,le⟩ := ShapeChecker.next_child complete pass w hy least hbnd
    exact ⟨t,ht,⟨P.erase y,wt⟩,lt,le⟩
  exact ShapeChecker.valid_sound overshoot next certificate initial

end ShapeActual
