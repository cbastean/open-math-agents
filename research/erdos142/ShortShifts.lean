import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1

/-! Finite shift tests for the parallel-triple question in PR #43300. -/

namespace Erdos142ShortShifts
open Finset

/-- The starting points of pairs of triples at spacing s and displacement d. -/
def starts (A : Finset ℕ) (d s : ℕ) : Finset ℕ :=
  A.filter fun x => x+s∈A ∧ x+2*s∈A ∧ x+d∈A ∧ x+d+s∈A ∧ x+d+2*s∈A

private theorem no_four {A : Finset ℕ} (h : (A : Set ℕ).IsAPOfLengthFree 4)
    {x t : ℕ} (ht : 0<t) (ha : x∈A) (hb : x+t∈A) (hc : x+2*t∈A) (hd : x+3*t∈A) : False := by
  apply OMA.R_Erdos142_erdos_142_variants_lower_R2.no_positive_step (k:=4) (by decide) h
  refine ⟨x,t,ht,?_⟩
  intro i hi
  interval_cases i <;> simp_all

private def offsets (d s : ℕ) : Finset ℕ := {0,s,2*s,d,d+s,d+2*s}

/-- Each listed pair forces a four-term progression among its six offsets. -/
theorem excluded_shifts {A : Finset ℕ} (hA : (A : Set ℕ).IsAPOfLengthFree 4)
    {d s : ℕ} (hds : (d,s) ∈ ({(2,1),(2,2),(2,4),(3,1),(3,2),(3,3),
      (6,2),(6,3),(6,4)} : Finset (ℕ × ℕ))) : starts A d s = ∅ := by
  have cert : ∀ p ∈ ({(2,1),(2,2),(2,4),(3,1),(3,2),(3,3),(6,2),(6,3),(6,4)} :
      Finset (ℕ × ℕ)), ∃ a ∈ range 5, ∃ b ∈ Icc 1 3,
      ∀ i ∈ range 4, a+i*b ∈ offsets p.1 p.2 := by decide
  obtain ⟨a,_,b,hb,h⟩ := cert _ hds
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := mem_filter.mp hx
  have incl {u : ℕ} (hu : u∈offsets d s) : x+u∈A := by
    simp only [offsets, mem_insert, mem_singleton] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all [Nat.add_assoc]
  apply OMA.R_Erdos142_erdos_142_variants_lower_R2.no_positive_step (k:=4) (by decide) hA
  exact ⟨x+a,b,(mem_Icc.mp hb).1,fun i hi => by
    change x+a+i*b ∈ A
    simpa only [Nat.add_assoc] using incl (h i (mem_range.mpr hi))⟩

/-- A single digit set contains six-point witnesses for each displacement from one through six. -/
private def motif : Finset ℕ :=
  {0,2,3,5,6,8,14,17,18,19,21,22,24,25,37,38,39,43,44,45,64,67,68,70,71,74,76,78,79,81,83}

private theorem digit_bound : ∀ a ∈ motif, a ≤ 83 := by decide

set_option maxRecDepth 10000 in
private theorem digit_free : ∀ a ∈ motif, ∀ b ∈ motif, a < b →
    ¬ (2*b-a ∈ motif ∧ 3*b-2*a ∈ motif) := by decide

private def liftDigits (U : Finset ℕ) : Finset ℕ :=
  (U ×ˢ motif).image (fun w => 167*w.1+w.2)

private theorem unpack {U : Finset ℕ} {x : ℕ} (hx : x ∈ liftDigits U) :
    ∃ u∈U, ∃ v∈motif, v ≤ 83 ∧ 167*u+v=x := by
  obtain ⟨⟨u,v⟩,huv,he⟩ := mem_image.mp hx
  obtain ⟨hu,hv⟩ := mem_product.mp huv
  exact ⟨u,hu,v,hv,digit_bound _ hv,he⟩

private theorem lift_free {U : Finset ℕ} (hU : (U : Set ℕ).IsAPOfLengthFree 4) :
    (liftDigits U : Set ℕ).IsAPOfLengthFree 4 := by
  apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (k:=4) (by decide)
  rintro ⟨x,t,ht,h⟩
  obtain ⟨a,ha,i,hi,hi',ei⟩ := unpack (h 0 (by decide))
  obtain ⟨b,hb,j,hj,hj',ej⟩ := unpack (h 1 (by decide))
  obtain ⟨c,hc,k,hk,hk',ek⟩ := unpack (h 2 (by decide))
  obtain ⟨d,hd,l,hl,hl',el⟩ := unpack (h 3 (by decide))
  have hab : a ≤ b := by omega
  have habc : a+c = 2*b := by omega
  have hbcd : b+d = 2*c := by omega
  by_cases hh : a=b
  · exact digit_free i hi j hj (by omega) ⟨by convert hk using 1; omega,
      by convert hl using 1; omega⟩
  · exact no_four hU (x:=a) (t:=b-a) (by omega) ha
      (by convert hb using 1; omega) (by convert hc using 1; omega)
      (by convert hd using 1; omega)

private theorem realize_shift {U : Finset ℕ} {d s z : ℕ}
    (witness : z∈starts motif d s) : U.card ≤ (starts (liftDigits U) d s).card := by
  have liftmem (u : ℕ) (hu : u ∈ U) (v : ℕ) (hv : v ∈ motif) : 167*u+v ∈ liftDigits U :=
    mem_image.mpr ⟨(u,v),mem_product.mpr ⟨hu,hv⟩,rfl⟩
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := mem_filter.mp witness
  apply card_le_card_of_injOn (fun u => 167*u+z)
  · intro u hu
    exact mem_filter.mpr ⟨liftmem u hu z h₀,
      by simpa only [Nat.add_assoc] using liftmem u hu _ h₁,
      by simpa only [Nat.add_assoc] using liftmem u hu _ h₂,
      by simpa only [Nat.add_assoc] using liftmem u hu _ h₃,
      by simpa only [Nat.add_assoc] using liftmem u hu _ h₄,
      by simpa only [Nat.add_assoc] using liftmem u hu _ h₅⟩
  · intro u _ v _ h
    change 167*u+z = 167*v+z at h
    omega

/-- All six fixed displacements can have as many surviving pairs as a largest
four-progression-free set at the smaller scale. -/
theorem six_shift_lower (N : ℕ) : ∃ A : Finset ℕ, A ⊆ Icc 1 (167*N+83) ∧
    (A : Set ℕ).IsAPOfLengthFree 4 ∧ ∀ d : ℕ, 0<d → d≤6 →
    ∃ s : ℕ, 0<s ∧ s≤4 ∧ Erdos142.r 4 N ≤ (starts A d s).card := by
  obtain ⟨U,hU,hu,he⟩ := OMA.R_Erdos142_erdos_142_variants_lower_R2.extremizer (k:=4) (by decide) N
  refine ⟨liftDigits U,?_,lift_free hu,?_⟩
  · intro x hx
    obtain ⟨u,h,v,_,hv,rfl⟩ := unpack hx
    obtain ⟨_,_⟩ := mem_Icc.mp (hU h)
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro d hd hmax
    rw [← he]
    interval_cases d
    · exact ⟨3,by decide,by decide,realize_shift (z:=18) (by decide)⟩
    · exact ⟨3,by decide,by decide,realize_shift (z:=0) (by decide)⟩
    · exact ⟨4,by decide,by decide,realize_shift (z:=14) (by decide)⟩
    · exact ⟨3,by decide,by decide,realize_shift (z:=64) (by decide)⟩
    · exact ⟨2,by decide,by decide,realize_shift (z:=74) (by decide)⟩
    · exact ⟨1,by decide,by decide,realize_shift (z:=37) (by decide)⟩

end Erdos142ShortShifts
