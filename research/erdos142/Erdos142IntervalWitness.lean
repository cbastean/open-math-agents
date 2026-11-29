import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3

/-! @aptimass identified witness removal using (4N,4r) on the event desk. Here the ambient interval stays fixed and the optimal universal enlargement is exactly 2r. -/

namespace Erdos142Interval

def witness (N r : ℕ) (A : Finset ℕ) : Prop :=
  ∃ t M : ℕ, N ≤ 2*r*M ∧ 2*M < r*(A ∩ Finset.Icc t (t+M)).card

/-- The endpoint N-1 gives strict local density even at exact global density. -/
theorem witness_double {N r : ℕ} {A : Finset ℕ} (hN : 2 ≤ N) (hr : 0 < r)
    (hs : A ⊆ Finset.range N) (hd : N ≤ r*A.card) : witness N (2*r) A := by
  have hsub : A ⊆ Finset.Icc 0 (0+(N-1)) := by
    intro x hx
    have := Finset.mem_range.mp (hs hx)
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le _,by omega⟩
  refine ⟨0,N-1,?_,?_⟩
  · have hone : 1 ≤ 2*r := by omega
    have hm := Nat.mul_le_mul_right (N-1) (show 2 ≤ 2*(2*r) by omega)
    omega
  · rw [Finset.inter_eq_left.mpr hsub]
    nlinarith [Nat.sub_add_cancel (show 1 ≤ N by omega)]

def grid (r L : ℕ) := (Finset.range L).image (fun j => r*j)

theorem grid_subset {r L : ℕ} (hr : 0 < r) : grid r L ⊆ Finset.range (r*L) := by
  rintro x hx
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_range.mpr (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hj) hr)

theorem grid_card {r L : ℕ} (hr : 0 < r) : (grid r L).card = L := by
  unfold grid
  rw [Finset.card_image_of_injective _ (fun x y e => Nat.eq_of_mul_eq_mul_left hr e),Finset.card_range]

/-- Counting grid points between the two endpoint quotients loses at most two spacings. -/
theorem grid_interval {r L t M : ℕ} (hr : 0 < r) :
    r * (grid r L ∩ Finset.Icc t (t+M)).card ≤ M + 2*r := by
  let E := grid r L ∩ Finset.Icc t (t+M)
  have hd {x : ℕ} (hx : x ∈ E) : r ∣ x := by
    obtain ⟨j,_,e⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx).1
    exact ⟨j,e.symm⟩
  have hc : E.card ≤ (Finset.Icc (t/r) ((t+M)/r)).card := by
    apply Finset.card_le_card_of_injOn (fun x : ℕ => x/r)
    · intro x hx
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp (Finset.mem_inter.mp hx).2
      exact Finset.mem_Icc.mpr ⟨Nat.div_le_div_right hl,Nat.div_le_div_right hu⟩
    · intro x hx y hy eq
      change x/r = y/r at eq
      exact (Nat.mul_div_cancel' (hd hx)).symm.trans
        ((congrArg (fun z => r*z) eq).trans (Nat.mul_div_cancel' (hd hy)))
  rw [Nat.card_Icc] at hc
  have hdiv : t/r ≤ (t+M)/r := Nat.div_le_div_right (by omega)
  have hcount : E.card+t/r ≤ (t+M)/r+1 := by omega
  have hmul := Nat.mul_le_mul_left r hcount
  have hb := Nat.div_add_mod t r
  have he := Nat.div_add_mod (t+M) r
  have hmod := Nat.mod_lt t hr
  change r*E.card ≤ _
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at hmul
  omega

/-- Even on examples of arbitrarily large size, no multiplier smaller than 2r
    universally provides an interval at density strictly greater than 2/r'. -/
theorem double_is_sharp {r s : ℕ} (hr : 2 ≤ r) (hs : s < 2*r) (N₀ : ℕ) :
    ∃ (N : ℕ) (A : Finset ℕ), N₀ ≤ N ∧ A ⊆ Finset.range N ∧
      N = r*A.card ∧ ¬ witness N s A := by
  let L := N₀ + 4*s*s + 1
  let N := r*L
  have hp : 0 < r := by omega
  refine ⟨N,grid r L,?_,grid_subset hp,by rw [grid_card hp],?_⟩
  · have h := Nat.le_mul_of_pos_left L hp
    dsimp [N,L] at *
    omega
  · rintro ⟨t,M,hN,hc⟩
    have hb := grid_interval (L:=L) (t:=t) (M:=M) hp
    let C := (grid r L ∩ Finset.Icc t (t+M)).card
    change 2*M < s*C at hc
    change r*C ≤ M+2*r at hb
    have he1 := Nat.mul_lt_mul_of_pos_left hc hp
    have he2 := Nat.mul_le_mul_left s hb
    have hM : M < 2*r*s := by
      have hgap := Nat.mul_le_mul_right M (show s+1 ≤ 2*r by omega)
      nlinarith
    have hlast := Nat.mul_le_mul_left (2*s) hM.le
    dsimp [N,L] at hN
    nlinarith

end Erdos142Interval

namespace Erdos142Interval

def Unrestricted : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ (K : ℝ) (D : ℕ), 1 ≤ K ∧ 0 < D ∧
    ∀ N r : ℕ, 2 ≤ r → K*(2+Real.log (r:ℝ))^D ≤ Real.log (N:ℝ) →
      ∀ A : Finset ℕ, A ⊆ Finset.range N → N ≤ r*A.card →
        ∃ a d : ℕ, 0 < d ∧ a + (k-1)*d < N ∧ ∀ i : Fin k, a+i.val*d ∈ A

/-- The loss in r is exactly a factor of two for the universal interval-witness
    construction, while the ambient interval is unchanged. -/
theorem unrestricted_iff :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3.H2 ↔ Unrestricted := by
  constructor
  · intro h k hk
    obtain ⟨K,D,hK,hD,force⟩ := h k hk
    have hK0 : 0 < K := by linarith
    have htwo : 1 ≤ (2:ℝ)^D := one_le_pow₀ (by norm_num)
    refine ⟨K*2^D,D,?_,hD,?_⟩
    · exact one_le_mul_of_one_le_of_one_le hK htwo
    intro N r hr hlog A hs hd
    have hr0 : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have hlr : 0 ≤ Real.log (r:ℝ) := Real.log_nonneg (by linarith [show (2:ℝ) ≤ r by exact_mod_cast hr])
    have hNlog : 0 < Real.log (N:ℝ) :=
      lt_of_lt_of_le (mul_pos (mul_pos hK0 (by positivity)) (pow_pos (by linarith) _)) hlog
    have hN : 2 ≤ N := by
      by_contra! hN
      have hc : N = 0 ∨ N = 1 := by omega
      rcases hc with rfl | rfl <;> simp at hNlog
    have hupper : K*(2+Real.log ((2*r:ℕ):ℝ))^D ≤ Real.log (N:ℝ) := by
      have hl2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
      push_cast
      rw [Real.log_mul (by norm_num) hr0.ne']
      calc
        K*(2+(Real.log 2+Real.log (r:ℝ)))^D ≤ K*(2*(2+Real.log (r:ℝ)))^D := by
          apply mul_le_mul_of_nonneg_left _ hK0.le
          apply pow_le_pow_left₀ (by linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)])
            (by linarith)
        _ = (K*2^D)*(2+Real.log (r:ℝ))^D := by rw [mul_pow]; ring
        _ ≤ _ := hlog
    apply force N (2*r) (by omega) hupper A hs _ (witness_double hN (by omega) hs hd)
    nlinarith
  · intro h k hk
    obtain ⟨K,D,hK,hD,force⟩ := h k hk
    exact ⟨K,D,hK,hD,fun N r hr hlog A hs hd _ => force N r hr hlog A hs hd⟩

end Erdos142Interval

#print axioms Erdos142Interval.witness_double
#print axioms Erdos142Interval.double_is_sharp
#print axioms Erdos142Interval.unrestricted_iff
