import ShiftFamily

/-! Put a different low-digit motif at each high-digit anchor. A sufficiently
large radix makes the high digits of a four-term progression either constant
or themselves a nonconstant four-term progression. -/

namespace Erdos142ShiftFamily
open Finset

private theorem high_le {K a b i j : ℕ} (hb : j<K) (he : K*a+i ≤ K*b+j) : a≤b := by
  by_contra! bad
  have h := Nat.mul_le_mul_left K (show b+1≤a from bad)
  rw [Nat.mul_succ] at h
  omega

/-- Each indexed motif occupies a different high digit. The conclusion keeps
the exact translation of each motif. -/
theorem amalgamate_indexed {n V H : ℕ} {anchors : Finset ℕ} (index : Fin n ↪ ℕ)
    (hm : ∀ i, index i∈anchors) (height : ∀ i, index i≤H) (hAnchors : Free anchors)
    (T : Fin n → Finset ℕ) (hf : ∀ i, Free (T i)) (bound : ∀ i, ∀ x∈T i, x≤V) :
    ∃ D : Finset ℕ, Free D ∧ (∀ x∈D, x≤(2*V+1)*H+V) ∧
      ∀ i, shift ((2*V+1)*index i) (T i) ⊆ D := by
  classical
  let K := 2*V+1
  let D := univ.biUnion (fun i => shift (K*index i) (T i))
  have unpack {x : ℕ} (hx : x∈D) : ∃ i, ∃ a∈T i, K*index i+a=x := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    obtain ⟨a,ha,he⟩ := mem_image.mp hi
    exact ⟨i,a,ha,he⟩
  have mid {a b c i j k : ℕ} (hi : i≤V) (hj : j≤V) (hk : k≤V)
      (he : (K*a+i)+(K*c+k)=(K*b+j)+(K*b+j)) : a+c=2*b := by
    have eq : K*(a+c)+(i+k)=K*(2*b)+2*j := by
      calc K*(a+c)+(i+k) = (K*a+i)+(K*c+k) := by ring
           _ = (K*b+j)+(K*b+j) := he
           _ = K*(2*b)+2*j := by ring
    exact Nat.le_antisymm (high_le (by dsimp [K]; omega) eq.le)
      (high_le (by dsimp [K]; omega) eq.ge)
  refine ⟨D,?_,?_,?_⟩
  · intro x t ht h₀ h₁ h₂ h₃
    obtain ⟨a,i,hi,e₀⟩ := unpack h₀
    obtain ⟨b,j,hj,e₁⟩ := unpack h₁
    obtain ⟨c,k,hk,e₂⟩ := unpack h₂
    obtain ⟨f,l,hl,e₃⟩ := unpack h₃
    have mi := bound _ _ hi
    have mj := bound _ _ hj
    have mk := bound _ _ hk
    have ml := bound _ _ hl
    have abc : index a+index c=2*index b := mid mi mj mk (by omega)
    have bcf : index b+index f=2*index c := mid mj mk ml (by omega)
    have ab : index a ≤ index b :=
      high_le (show j<K by dsimp [K]; omega) (show K*index a+i≤K*index b+j by omega)
    by_cases eql : index a=index b
    · have eqa : a=b := index.injective eql
      have eqc : c=a := index.injective (by omega)
      have eqf : f=a := index.injective (by omega)
      subst b c f
      exact hf a i t ht hi (by convert hj using 1; omega)
        (by convert hk using 1; omega) (by convert hl using 1; omega)
    · exact hAnchors (index a) (index b-index a) (by omega) (hm a)
        (by convert hm b using 1; omega) (by convert hm c using 1; omega)
        (by convert hm f using 1; omega)
  · intro x hx
    obtain ⟨i,a,ha,rfl⟩ := unpack hx
    exact Nat.add_le_add (Nat.mul_le_mul_left K (height _)) (bound _ _ ha)
  · intro i x hx
    exact mem_biUnion.mpr ⟨i,mem_univ _,hx⟩

/-- A bit marks each of the 64 chosen anchors. -/
private def bits : ℕ := 12854730959989902089239703154626763016397952872078224245687

private def anchors64 := (range 194).filter (fun x => bits.testBit x)

private theorem anchor_count : anchors64.card = 64 := by decide

private theorem anchor_bound {x : ℕ} (hx : x∈anchors64) : x≤193 :=
  Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hx).1)

/-- For every possible positive step, the four shifted masks have empty intersection. -/
private theorem anchor_free : Free anchors64 := by
  have cert : ∀ t∈Icc 1 64,
      bits &&& (bits >>> t) &&& (bits >>> (2*t)) &&& (bits >>> (3*t)) = 0 := by decide
  intro x t ht h₀ h₁ h₂ h₃
  have last := anchor_bound h₃
  have ht' : t∈Icc 1 64 := mem_Icc.mpr (by omega)
  have bit := congrArg (fun z : ℕ => z.testBit x) (cert _ ht')
  have b₀ := (mem_filter.mp h₀).2
  have b₁ := (mem_filter.mp h₁).2
  have b₂ := (mem_filter.mp h₂).2
  have b₃ := (mem_filter.mp h₃).2
  simp only [Nat.testBit_and,Nat.testBit_shiftRight] at bit
  simp [Nat.add_comm t x,Nat.add_comm (2*t) x,Nat.add_comm (3*t) x,b₀,b₁,b₂,b₃] at bit

/-- Sixty-four motifs of width V fit in one four-free set of width 193(2V+1)+V. -/
theorem amalgamate64 (V : ℕ) (T : Fin 64 → Finset ℕ) (hf : ∀ i, Free (T i))
    (bound : ∀ i, ∀ x∈T i, x≤V) :
    ∃ D : Finset ℕ, Free D ∧ (∀ x∈D, x≤(2*V+1)*193+V) ∧
      ∀ i, ∃ p : ℕ, shift p (T i) ⊆ D := by
  let e := anchors64.orderEmbOfFin anchor_count
  have mem (i : Fin 64) : e i∈anchors64 := orderEmbOfFin_mem _ _ _
  obtain ⟨D,hD,hM,hinc⟩ := amalgamate_indexed e.toEmbedding mem (fun i => anchor_bound (mem i))
    anchor_free T hf bound
  exact ⟨D,hD,hM,fun i => ⟨_,hinc i⟩⟩

end Erdos142ShiftFamily
