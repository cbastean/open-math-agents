import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1
import Mathlib.Combinatorics.HalesJewett

/-! A four-term progression-free set need not admit a three-term progression-free
refinement with any fixed number of colors. This formalizes the k=3 case of
Joel Spencer, Restricted Ramsey Configurations, Theorem 1 (1975),
doi:10.1016/0097-3165(75)90053-9, using Mathlib's Hales--Jewett theorem. -/

namespace Erdos142Cube

open Finset Combinatorics
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1 (free_of_noAP)

private def good : ℕ→ℕ→Prop
  | 0, n => n=0
  | k+1, n => n%5≤2 ∧ good k (n/5)

private theorem no_four {k a d : ℕ} (hd : 0<d) (hm : ∀ i<4,good k (a+i*d)) : False := by
  induction k generalizing a d with
  | zero =>
    have ha := hm 0 (by decide)
    have hb := hm 1 (by decide)
    simp [good] at ha hb
    omega
  | succ k ih =>
    have residue : ∀ x y : Fin 5, (∀ i : Fin 4, (x.val+i.val*y.val)%5≤2) → y.val=0 := by decide
    have reduced (i : ℕ) : (a%5+i*(d%5))%5=(a+i*d)%5 :=
      (Nat.mod_modEq a 5).add ((Nat.ModEq.refl i).mul (Nat.mod_modEq d 5))
    have d0 := residue ⟨a%5,Nat.mod_lt _ (by decide)⟩ ⟨d%5,Nat.mod_lt _ (by decide)⟩
      (fun i => (reduced i).trans_le (hm i i.isLt).1)
    have divisible : 5∣d := Nat.dvd_of_mod_eq_zero d0
    obtain ⟨e,rfl⟩ := divisible
    apply ih (a:=a/5) (d:=e) (by omega)
    intro i hi
    have h := (hm i hi).2
    rw [show a+i*(5*e)=a+(i*e)*5 by ring,Nat.add_mul_div_right _ _ (by decide : 0<5)] at h
    exact h

private def pack {ι : Type} : List ι → (ι→ℕ) → ℕ
  | [], _ => 0
  | i::s, w => w i+5*pack s w

private theorem good_pack {ι : Type} (s : List ι) (w : ι→Fin 3) :
    good s.length (pack s (fun i => w i)) := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    change ((w i : ℕ)+5*pack s (fun i => w i))%5≤2 ∧ good s.length (((w i : ℕ)+5*pack s (fun i => w i))/5)
    have hi := (w i).isLt
    constructor
    · omega
    · rw [show ((w i : ℕ)+5*pack s (fun i => w i))/5=pack s (fun i => w i) by omega]
      exact ih

private theorem pack_pos {ι : Type} {i : ι} (s : List ι) (w : ι→ℕ) (hi : i∈s) (hw : 0<w i) :
    0<pack s w := by
  induction s with
  | nil => simp at hi
  | cons j s ih =>
    obtain e|h := List.mem_cons.mp hi
    · subst j; simp only [pack]; omega
    · have := ih h; simp only [pack]; omega

/-- For any proposed fixed number of refinements, some finite four-free set
still has a monochromatic triple under every such refinement. -/
theorem finite_free_four_requires_arbitrarily_many_three_colors (q : ℕ) :
    ∃ S : Finset ℕ, (S : Set ℕ).IsAPOfLengthFree 4 ∧
      ∀ f : ℕ→Fin q, ∃ a d : ℕ, 0<d ∧ ∀ i<3,
        a+i*d∈S ∧ f (a+i*d)=f a := by
  classical
  obtain ⟨ι,fi,hj⟩ := Line.exists_mono_in_high_dimension (Fin 3) (Fin q)
  let _ := fi
  let s := (univ : Finset ι).toList
  let enc := fun x : ι→Fin 3 => pack s (fun i => x i)
  let S := univ.image enc
  refine ⟨S,free_of_noAP (by decide) ?_,?_⟩
  · rintro ⟨a,d,hd,hh⟩
    apply no_four (k:=s.length) hd
    intro i hi
    obtain ⟨w,_,hw⟩ := mem_image.mp (hh i hi)
    rw [←hw]
    exact good_pack s w
  · intro f
    obtain ⟨l,c,mono⟩ := hj (fun x => f (enc x))
    let base (i : ι) := ((l.idxFun i).getD (0:Fin 3)).val
    let wt (i : ι) : ℕ := if (l.idxFun i).isNone then 1 else 0
    have coord (i : ι) (v : Fin 3) : (l v i).val = base i + v.val*wt i := by
      cases h : l.idxFun i <;> simp [base,wt,h]
    have eval (V : List ι) (v : Fin 3) : pack V (fun i => (l v i).val) = pack V base+v.val*pack V wt := by
      induction V with
      | nil => simp [pack]
      | cons i V ih => simp only [pack]; rw [ih,coord i v]; ring
    have dp : 0<pack s wt := by
      obtain ⟨i,hi⟩ := l.proper
      apply pack_pos (i:=i)
      · simp [s]
      · simp [wt,hi]
    refine ⟨pack s base,pack s wt,dp,?_⟩
    intro i hi
    let v : Fin 3 := ⟨i,hi⟩
    have e : enc (l v)=pack s base+i*pack s wt := eval s v
    have e0 : enc (l 0)=pack s base := by simpa [enc] using eval s 0
    exact ⟨e ▸ mem_image.mpr ⟨l v,mem_univ _,rfl⟩,e ▸ e0 ▸ (mono v).trans (mono 0).symm⟩

/-- In the covering formulation, even allowing the covering sets to extend
outside the original set does not give a uniform per-class palette. -/
theorem no_uniform_per_class_cover (q : ℕ) :
    ∃ S : Finset ℕ, (S : Set ℕ).IsAPOfLengthFree 4 ∧
      ∀ B : Fin q → Finset ℕ, (∀ i,(B i : Set ℕ).IsAPOfLengthFree 3) →
        ¬ S ⊆ univ.biUnion B := by
  classical
  obtain ⟨S,h4,critical⟩ := finite_free_four_requires_arbitrarily_many_three_colors (q+1)
  refine ⟨S,h4,?_⟩
  intro B hf cov
  have has (x : ℕ) (hx : x∈S) : ∃ i : Fin q,x∈B i := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp (cov hx)
    exact ⟨i,hi⟩
  let f (x : ℕ) : Fin (q+1) := if hx : x∈S then (has x hx).choose.castSucc else Fin.last q
  obtain ⟨a,d,hd,mono⟩ := critical f
  have ha : a∈S := by simpa using (mono 0 (by decide)).1
  let c := (has a ha).choose
  apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1.no_positive_step
    (by decide : 1<3) (hf c)
  refine ⟨a,d,hd,?_⟩
  intro i hi
  obtain ⟨hm,heq⟩ := mono i hi
  have hc : (has (a+i*d) hm).choose = c := by
    apply Fin.castSucc_injective
    simpa only [f,dif_pos hm,dif_pos ha,c] using heq
  exact hc ▸ (has (a+i*d) hm).choose_spec

end Erdos142Cube

#print axioms Erdos142Cube.finite_free_four_requires_arbitrarily_many_three_colors
#print axioms Erdos142Cube.no_uniform_per_class_cover

