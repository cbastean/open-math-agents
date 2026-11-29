import AffineSampler
import MinMoment

/-! A finite version of Albert (@archodev)'s minimizing-core argument in
https://github.com/lefttosolve2/open-math-agents/pull/51046#issuecomment-7248489475.
Random affine maps into a prime field replace the circle. -/

namespace AlbertCore
open Finset AlbertAffine

/-- Uniform over every minimizer and every finite ambient set. -/
theorem triples_le_of_mask {A S : Finset ℕ} {N p : ℕ} [Fact p.Prime] (hp : N<p)
    (F : Finset (ZMod p)) (hd : p ≤ 103*F.card) (hg : 2*(good F).card*p ≤ F.card^3)
    (hSA : S ⊆ A) (hs : S.Nonempty)
    (hmin : ∀ B ⊆ A, B.Nonempty →
      (S.card+(triples N S).card)*B.card^3 ≤ (B.card+(triples N B).card)*S.card^3) :
    (triples N S).card ≤ 21218*S.card := by
  classical
  let ρ : ℝ := F.card / (p : ℝ)
  let X (w : line p) : ℝ := (sample F S w).card
  let Y (w : line p) : ℝ := (triples N (sample F S w)).card
  let I : Finset (line p) := univ
  have ppos : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hr : 1 ≤ 103*ρ := by
    dsimp [ρ]
    rw [←mul_div_assoc]
    apply (le_div_iff₀ ppos).mpr
    simpa using (show (p:ℝ) ≤ 103*(F.card:ℝ) by exact_mod_cast hd)
  have hc : (I.card:ℝ) = (p:ℝ)^2 := by simp [I,line,pow_two]
  have vx : (∑ w ∈ I, X w) = (S.card:ℝ)*(F.card*p) := by
    dsimp [I,X]
    exact_mod_cast vertex_total F S
  have tx : (∑ w ∈ I, Y w) = ((triples N S).card:ℝ)*(good F).card := by
    dsimp [I,Y]
    exact_mod_cast triple_total (by omega : N<p) F S
  have hsize : (∑ w ∈ I, X w)/I.card = ρ*S.card := by
    rw [hc,vx]; dsimp [ρ]; field_simp
  have rare : (2:ℝ)*(good F).card*p ≤ (F.card:ℝ)^3 := by exact_mod_cast hg
  have hcount : (∑ w ∈ I, Y w)/I.card ≤ ρ^3/2*(triples N S).card := by
    rw [tx,hc, mul_div_assoc]
    calc ((triples N S).card:ℝ)*((good F).card/(p:ℝ)^2) ≤ (triples N S).card*(ρ^3/2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          dsimp [ρ]
          rw [div_pow,div_div]
          apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
          nlinarith only [mul_le_mul_of_nonneg_right rare (sq_nonneg (p:ℝ))]
         _ = _ := mul_comm _ _
  have opt (w : line p) (_ : w ∈ I) :
      ((S.card:ℝ)+(triples N S).card)*(X w)^3 ≤ (S.card:ℝ)^3*(X w+Y w) := by
    let B := sample F S w
    have sub : B ⊆ A := (filter_subset _ _).trans hSA
    change ((S.card:ℝ)+(triples N S).card)*(B.card:ℝ)^3 ≤
      (S.card:ℝ)^3*((B.card:ℝ)+(triples N B).card)
    rcases B.eq_empty_or_nonempty with h | h
    · rw [h]; simp [triples]
    · rw [mul_comm ((S.card:ℝ)^3)]
      exact_mod_cast hmin B sub h
  have hs' : (0:ℝ)<S.card := by exact_mod_cast card_pos.mpr hs
  have h := AlbertMoment.sharp_bound I X Y hs' (by positivity) (by linarith : 0<ρ)
    (fun w _ => by dsimp [X]; positivity) opt hsize hcount
  have hlin : ρ^2*((triples N S).card:ℝ) ≤ 2*(S.card:ℝ) := by
    nlinarith only [h,mul_nonneg (sq_nonneg ρ) hs'.le]
  have hsq : (1:ℝ) ≤ (103*ρ)^2 := one_le_pow₀ hr
  have res : ((triples N S).card:ℝ) ≤ 21218*(S.card:ℝ) := calc
    _ ≤ (103*ρ)^2*((triples N S).card:ℝ) := le_mul_of_one_le_left (by positivity) hsq
    _ = 10609*(ρ^2*((triples N S).card:ℝ)) := by ring
    _ ≤ 10609*(2*(S.card:ℝ)) := by linarith only [hlin]
    _ = _ := by ring
  exact_mod_cast res

#print axioms triples_le_of_mask
end AlbertCore
