import TernaryCover
import ResiduePatterns
import ShiftFamily
import IndexedAmalgamation

/-! Simultaneously realizing all displacements up to Q in an interval of linear size.
The high digits realize every required difference. At each of 64 residues the low
digits supply two short triples, with no four-term progression and no carries.
This addresses the parallel-triple configurations of @yhay81's PR #43300.
Their PR #50248 uses cyclic palettes and independent affine samples for a
density-squared bound. Here the lower bound is linear in the extremal number
at the smaller scale, and the shift range is an independent parameter.
The no-carry block observation also appears in @survexman's note #231526. -/

namespace Erdos142LinearShifts
open Finset Erdos142ShiftFamily Erdos142Residues

private def piece (C : Finset ℕ) (r : ℕ) := liftDigits (radix r) C (digits r)

private theorem piece_free {C : Finset ℕ} (hc : Free C) {r : ℕ} (hr : r<64) :
    Free (piece C r) := by
  obtain ⟨_,_,_,_,_,_,_,_,hgap,hbound,hfree⟩ := residue_data r (mem_range.mpr hr)
  apply lift_free hgap hbound hc
  intro x t ht h₀ h₁ h₂ h₃
  exact hfree _ h₀ _ h₁ (by omega)
    ⟨by convert h₂ using 1; omega,by convert h₃ using 1; omega⟩

private theorem piece_bound {C : Finset ℕ} {m r : ℕ} (hC : ∀ x∈C, x ≤ m) (hr : r<64) :
    ∀ x∈piece C r, x ≤ 64*m+26 := by
  obtain ⟨_,hb,_,_,_,_,_,ht,_,hz,_⟩ := residue_data r (mem_range.mpr hr)
  intro x hx
  obtain ⟨⟨u,v⟩,huv,rfl⟩ := mem_image.mp hx
  obtain ⟨hu,hv⟩ := mem_product.mp huv
  exact Nat.add_le_add (Nat.mul_le_mul hb (hC _ hu)) ((hz _ hv).trans ht)

private theorem piece_witness {C : Finset ℕ} {d m : ℕ}
    (hc : ∀ h ≤ m, ∃ u∈C, ∃ v∈C, u+h=v) (hm : d/32+1 ≤ m) :
    (starts (piece C (d%64)) d (spacing (d%64))).Nonempty := by
  let r := d%64
  change (starts (piece C r) d (spacing r)).Nonempty
  have hr : r<64 := Nat.mod_lt _ (by decide)
  obtain ⟨hfactor,_,hf,hcarry,hbalance,_⟩ := residue_data r (mem_range.mpr hr)
  have hh : factor r*(d/64)+carry r ≤ m := by
    have := Nat.mul_le_mul_right (d/64) hf
    omega
  obtain ⟨u,hu,v,hv,e⟩ := hc _ hh
  have pos : radix r*v+second r = radix r*u+first r+d := by
    calc radix r*v+second r =
          radix r*u+(radix r*factor r)*(d/64)+(radix r*carry r+second r) := by rw [← e]; ring
         _ = _ := by rw [hfactor,hbalance]; dsimp [r]; omega
  have put {u z : ℕ} (hu : u∈C) (hz : z∈digits r) : radix r*u+z∈piece C r :=
    mem_image.mpr ⟨(u,z),mem_product.mpr ⟨hu,hz⟩,rfl⟩
  refine ⟨radix r*u+first r,mem_filter.mpr ⟨put hu (by simp [digits]),?_,?_,?_,?_,?_⟩⟩
  · simpa only [add_assoc] using put hu (z:=first r+spacing r) (by simp [digits])
  · simpa only [add_assoc] using put hu (z:=first r+2*spacing r) (by simp [digits])
  · rw [← pos]; exact put hv (by simp [digits])
  · rw [← pos,add_assoc]; exact put hv (by simp [digits])
  · rw [← pos,add_assoc]; exact put hv (by simp [digits])

/-- The constant is independent of both the menu size and the extremizer scale. -/
theorem linear_shift_lower (Q N : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 ((4644*Q+218655)*(N+1)) ∧
      (A : Set ℕ).IsAPOfLengthFree 4 ∧ ∀ d : ℕ, 0<d → d ≤ Q →
      ∃ s : ℕ, 0<s ∧ s ≤ 4 ∧ Erdos142.r 4 N ≤ (starts A d s).card := by
  obtain ⟨C,m,hq,hm,hbound,h3,hdiff⟩ := Erdos142Ternary.difference_cover (Q/32+1)
  have hC : Free C := by
    intro x t ht h₀ h₁ h₂ _
    have := h3 _ h₀ _ h₁ _ h₂ (by omega)
    omega
  let V := 64*m+26
  obtain ⟨D,hD,hd,contain⟩ := amalgamate64 V (fun i : Fin 64 => piece C i.val)
    (fun i => piece_free hC i.isLt) (fun i => piece_bound hbound i.isLt)
  obtain ⟨A,hA,hfree,hcount⟩ := lift_to_extremizer N _ D hD hd
  refine ⟨A,?_,hfree,?_⟩
  · apply hA.trans
    apply Icc_subset_Icc_right
    apply Nat.mul_le_mul_right (N+1)
    dsimp [V]
    omega
  · intro d _ hsmall
    let r := d%64
    have hr : r<64 := Nat.mod_lt _ (by decide)
    obtain ⟨p,hp⟩ := contain ⟨r,hr⟩
    obtain ⟨_,_,_,_,_,hs,hs',_⟩ := residue_data r (mem_range.mpr hr)
    obtain ⟨x,hx⟩ := piece_witness hdiff (show d/32+1 ≤ m by omega)
    exact ⟨spacing r,hs,hs',hcount d _ ⟨p+x,starts_mono hp d _ (shift_start (p:=p) hx)⟩⟩

end Erdos142LinearShifts
