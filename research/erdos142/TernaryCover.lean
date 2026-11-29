import Mathlib

/-! Balanced ternary gives a three-progression-free set of linear diameter
whose positive differences contain a whole prescribed interval. -/

namespace Erdos142Ternary
open Finset

private def upper (m : ℕ) (C : Finset ℕ) := C.image (fun x => 2*m+1+x)

/-- The three-term-free ternary digit sets have no gaps in their difference sets. -/
theorem difference_cover (Q : ℕ) :
    ∃ (C : Finset ℕ) (m : ℕ), Q ≤ m ∧ m ≤ 3*Q+1 ∧ (∀ x∈C, x ≤ m) ∧
      (∀ x∈C, ∀ y∈C, ∀ z∈C, x+z=2*y → x=y) ∧
      ∀ d ≤ m, ∃ u∈C, ∃ v∈C, u+d=v := by
  induction Q with
  | zero =>
    refine ⟨{0},0,by decide,by decide,by simp,by simp,?_⟩
    intro d hd
    exact ⟨0,by simp,0,by simp,by omega⟩
  | succ q ih =>
    obtain ⟨C,m,hq,hm,hb,hfree,hcover⟩ := ih
    by_cases enough : q+1 ≤ m
    · exact ⟨C,m,enough,by omega,hb,hfree,hcover⟩
    have hmq : m=q := by omega
    let E := C ∪ upper m C
    have low {x : ℕ} (hx : x∈C) : x∈E := mem_union.mpr (Or.inl hx)
    have hi {x : ℕ} (hx : x∈C) : 2*m+1+x∈E :=
      mem_union.mpr (Or.inr (mem_image_of_mem _ hx))
    have split {x : ℕ} (hx : x∈E) : ∃ a∈C, x=a ∨ x=2*m+1+a := by
      rcases mem_union.mp hx with h|h
      · exact ⟨_,h,Or.inl rfl⟩
      · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
        exact ⟨_,ha,Or.inr rfl⟩
    refine ⟨E,3*m+1,by omega,by omega,?_,?_,?_⟩
    · intro x hx
      obtain ⟨a,ha,he⟩ := split hx
      have := hb _ ha
      omega
    · intro x hx y hy z hz eq
      obtain ⟨a,ha,ea⟩ := split hx
      obtain ⟨b,hb',eb⟩ := split hy
      obtain ⟨c,hc,ec⟩ := split hz
      have ba := hb _ ha
      have bb := hb _ hb'
      have bc := hb _ hc
      have same := hfree _ ha _ hb' _ hc
      omega
    · intro d hd
      by_cases small : d ≤ m
      · obtain ⟨a,ha,b,hb',hab⟩ := hcover d small
        exact ⟨a,low ha,b,low hb',hab⟩
      by_cases mid : d ≤ 2*m+1
      · obtain ⟨a,ha,b,hb',hab⟩ := hcover (2*m+1-d) (by omega)
        exact ⟨b,low hb',2*m+1+a,hi ha,by omega⟩
      · obtain ⟨a,ha,b,hb',hab⟩ := hcover (d-(2*m+1)) (by omega)
        exact ⟨a,low ha,2*m+1+b,hi hb',by omega⟩

end Erdos142Ternary
