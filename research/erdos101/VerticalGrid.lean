import Mathlib

/-! A rectangular set of parameters on four vertical lines gives quadratically
many four-fold concurrencies. Its parameters lie on a reducible quartic.
This tests the exact nonvertical incidence condition in @Dolcruz's PR #47523. -/

namespace Erdos101Vertical
open Finset MvPolynomial
noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def pt (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]
@[simp] private theorem pt_zero (x y : ℝ) : pt x y 0 = x := rfl
@[simp] private theorem pt_one (x y : ℝ) : pt x y 1 = y := rfl

private def lineParam (z : ℕ × ℕ) : Plane := pt z.1 z.2
private def vertex (z : ℕ × ℕ) : Plane := pt z.1 (-(z.2 : ℝ))

private theorem lineParam_inj : Function.Injective lineParam := by
  intro z w he
  apply Prod.ext
  · have hx : (z.1 : ℝ) = (w.1 : ℝ) := congrArg (fun p : Plane => p 0) he
    exact_mod_cast hx
  · have hy : (z.2 : ℝ) = (w.2 : ℝ) := congrArg (fun p : Plane => p 1) he
    exact_mod_cast hy

private theorem vertex_inj : Function.Injective vertex := by
  intro z w he
  apply Prod.ext
  · have hx : (z.1 : ℝ) = (w.1 : ℝ) := congrArg (fun p : Plane => p 0) he
    exact_mod_cast hx
  · have hy := congrArg (fun p : Plane => p 1) he
    change -(z.2 : ℝ) = -(w.2 : ℝ) at hy
    exact_mod_cast neg_inj.mp hy

def parameters (m : ℕ) : Finset Plane := ((range 4) ×ˢ range (4*m)).image lineParam
def queries (m : ℕ) : Finset Plane := ((range m) ×ˢ range m).image vertex

theorem parameters_card (m : ℕ) : (parameters m).card = 16*m := by
  simp only [parameters,card_image_of_injective _ lineParam_inj,card_product,card_range]
  ring

theorem queries_card (m : ℕ) : (queries m).card = m^2 := by
  simp [queries,card_image_of_injective _ vertex_inj,pow_two]

/-- Every query uses at most one parameter on each of the four vertical lines. -/
theorem all_at_most_four (m : ℕ) (q : Plane) :
    ((parameters m).filter (fun a => q 1 = a 0*q 0-a 1)).card ≤ 4 := by
  classical
  let f (i : ℕ) := pt i ((i : ℝ)*q 0-q 1)
  have incl : (parameters m).filter (fun a => q 1 = a 0*q 0-a 1) ⊆ (range 4).image f := by
    intro a ha
    obtain ⟨hs,he⟩ := mem_filter.mp ha
    obtain ⟨⟨i,j⟩,hw,rfl⟩ := mem_image.mp hs
    change q 1 = (i : ℝ)*q 0-(j : ℝ) at he
    exact mem_image.mpr ⟨i,(mem_product.mp hw).1,congrArg (pt i) (by linarith)⟩
  exact (card_le_card incl).trans (card_image_le.trans (by simp))

/-- A query indexed by (u,v) meets the parameters (i,iu+v) for all four i. -/
theorem each_exactly_four (m : ℕ) {q : Plane} (hq : q∈queries m) :
    ((parameters m).filter (fun a => q 1 = a 0*q 0-a 1)).card = 4 := by
  classical
  apply Nat.le_antisymm (all_at_most_four _ _)
  obtain ⟨⟨u,v⟩,hpair,rfl⟩ := mem_image.mp hq
  obtain ⟨hu,hv⟩ := mem_product.mp hpair
  have hu' := mem_range.mp hu
  have hv' := mem_range.mp hv
  let f (i : ℕ) := lineParam (i,i*u+v)
  have lower : (range 4).card ≤ ((parameters m).filter
      (fun a => vertex (u,v) 1 = a 0*vertex (u,v) 0-a 1)).card := by
    apply card_le_card_of_injOn f
    · intro i hi
      have hlt := mem_range.mp hi
      have hprod := Nat.mul_le_mul_right u (show i≤3 by omega)
      apply mem_filter.mpr
      refine ⟨mem_image.mpr ⟨(i,i*u+v),mem_product.mpr ⟨hi,mem_range.mpr (by omega)⟩,rfl⟩,?_⟩
      change -(v : ℝ) = (i : ℝ)*(u : ℝ)-((i*u+v : ℕ) : ℝ)
      push_cast
      ring
    · intro a _ b _ he
      exact congrArg Prod.fst (lineParam_inj he)
  simpa using lower

private def factor (c : ℝ) : MvPolynomial (Fin 2) ℝ := X 0 + C (-c)

private theorem factor_degree (c : ℝ) : (factor c).totalDegree = 1 := by
  rw [factor, totalDegree_add_eq_left_of_totalDegree_lt (by simp)]
  simp

private theorem factor_ne (c : ℝ) : factor c ≠ 0 := by
  intro he
  have h := factor_degree c
  simp [he] at h

def quartic : MvPolynomial (Fin 2) ℝ := factor 0 * factor 1 * factor 2 * factor 3

theorem quartic_ne : quartic ≠ 0 := by simp [quartic,factor_ne]

theorem quartic_degree : quartic.totalDegree = 4 := by
  simp [quartic,totalDegree_mul_of_isDomain,factor_ne,factor_degree]

theorem quartic_vanishes (m : ℕ) {a : Plane} (ha : a ∈ parameters m) :
    MvPolynomial.eval (fun i => a i) quartic = 0 := by
  obtain ⟨⟨i,j⟩,hw,rfl⟩ := mem_image.mp ha
  have hi := mem_range.mp (mem_product.mp hw).1
  interval_cases i <;> norm_num [quartic,factor,lineParam]

/-- The exact four-fold concurrency sparsity statement in the parent fails at
degree 4 and density constant 1/256, with arbitrarily many line parameters. -/
theorem not_quartic_sparsity : ¬(∀ d : ℕ, ∀ c : ℝ, 0<c → ∃ N : ℕ,
    ∀ S Q : Finset Plane, N ≤ S.card →
      (∀ q : Plane, (S.filter (fun a => q 1 = a 0*q 0-a 1)).card ≤ 4) →
      (∀ q∈Q, (S.filter (fun a => q 1 = a 0*q 0-a 1)).card = 4) →
      ∀ F : MvPolynomial (Fin 2) ℝ, F≠0 → 4≤F.totalDegree → F.totalDegree≤d →
      (∀ a∈S, MvPolynomial.eval (fun i => a i) F=0) →
      (Q.card : ℝ) < c * (S.card : ℝ)^2) := by
  intro claim
  obtain ⟨N,hN⟩ := claim 4 (1/256) (by norm_num)
  let m := N+1
  have hs : N ≤ (parameters m).card := by rw [parameters_card]; dsimp [m]; omega
  have bad := hN (parameters m) (queries m) hs (all_at_most_four m)
    (fun _ hq => each_exactly_four _ hq) quartic quartic_ne quartic_degree.ge quartic_degree.le
    (fun _ ha => quartic_vanishes _ ha)
  rw [parameters_card,queries_card] at bad
  push_cast at bad
  nlinarith

end
end Erdos101Vertical
