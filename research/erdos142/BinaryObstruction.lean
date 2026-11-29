import Mathlib

/-!
The radix-19 digit family is due to @dongbei-vb (project notes #218158 and #240264).
The alternating-block route is due to @keiichisince1986-bot and @pmcao (notes #238048,
#240010, #240057, #240238 and #240455). We prove that arbitrary independently
translated binary palettes obey the same obstruction, allowing any number of bits.
-/

namespace Erdos142Palette
open Finset

/-- The autocorrelation of a real weight on a finite group, without normalization. -/
def corr {G : Type*} [Fintype G] [Add G] (w : G → ℚ) (d : G) : ℚ :=
  ∑ u, w u * w (u+d)

/-- A distribution of differences of a multiset of locations sees at least the
constant Fourier mode of every autocorrelation. This uses elementary Cauchy--Schwarz
and applies even when locations coincide. -/
theorem difference_collision {α G : Type*} [Fintype G] [AddCommGroup G]
    (A : Finset α) (f : α → G) (w : G → ℚ) :
    ((A.card : ℚ) * ∑ u, w u)^2 ≤
      (Fintype.card G : ℚ) * ∑ x ∈ A, ∑ y ∈ A, corr w (f y - f x) := by
  let mass := fun u : G => ∑ x ∈ A, w (u + f x)
  have shift (z : G) (v : G → ℚ) : (∑ u, v (u+z)) = ∑ u, v u :=
    Fintype.sum_equiv (Equiv.addRight z) _ _ (fun _ => rfl)
  have total : (∑ u, mass u) = (A.card : ℚ) * ∑ u, w u := by
    dsimp only [mass]
    rw [sum_comm]
    simp only [shift, sum_const, nsmul_eq_mul]
  have square : (∑ u, mass u ^ 2) = ∑ x ∈ A, ∑ y ∈ A, corr w (f y - f x) := by
    calc
      (∑ u, mass u ^ 2) = ∑ u, ∑ x ∈ A, ∑ y ∈ A, w (u+f x) * w (u+f y) := by
        simp only [mass, pow_two, sum_mul, mul_sum]
        simp only [mul_comm]
      _ = ∑ x ∈ A, ∑ y ∈ A, ∑ u, w (u+f x) * w (u+f y) := by
        rw [sum_comm]
        exact sum_congr rfl (fun _ _ => sum_comm)
      _ = ∑ x ∈ A, ∑ y ∈ A, corr w (f y - f x) := by
        apply sum_congr rfl
        intro x _
        apply sum_congr rfl
        intro y _
        simpa [corr, add_sub_cancel_left, add_assoc, add_comm, add_left_comm] using
          shift (f x) (fun u => w u * w (u+(f y-f x)))
  have cs := sum_mul_sq_le_sq_mul_sq (R := ℚ) (univ : Finset G) (fun _ => 1) mass
  simpa [total, square] using cs

/-- Separate overlap kernels on two cyclic palettes can be handled together
on the product group, regardless of correlations between the input locations. -/
theorem rectangle_collision {α G H : Type*} [Fintype G] [AddCommGroup G]
    [Fintype H] [AddCommGroup H] (A : Finset α) (f : α → G) (g : α → H)
    (w : G → ℚ) (v : H → ℚ) :
    ((A.card : ℚ) * ((∑ i, w i) * (∑ j, v j))) ^ 2 ≤
      ((Fintype.card G : ℚ) * Fintype.card H) *
        ∑ x ∈ A, ∑ y ∈ A, corr w (f y-f x) * corr v (g y-g x) := by
  let box := fun z : G × H => w z.1 * v z.2
  have mass : (∑ z, box z) = (∑ i, w i) * (∑ j, v j) := by
    simp only [box, Fintype.sum_prod_type, sum_mul, mul_sum]
    exact sum_comm
  have factor (d : G) (e : H) : corr box (d,e) = corr w d * corr v e := by
    simp only [corr, box, Fintype.sum_prod_type, Prod.fst_add, Prod.snd_add, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  simpa only [mass, Fintype.card_prod, Nat.cast_mul, Prod.mk_sub_mk, factor] using
    difference_collision A (fun a => (f a, g a)) box

end Erdos142Palette

namespace Erdos142Palette
open Finset

/-- A lower bound for the average of a kernel on all pair differences of a
finite list of locations. Distinct labels may have the same location. -/
def DifferenceLower (F : ℤ → ℚ) (l : ℚ) : Prop :=
  ∀ {α : Type} (A : Finset α) (u : α → ℤ),
    l * (A.card : ℚ)^2 ≤ ∑ x ∈ A, ∑ y ∈ A, F (u y-u x)

def digitBox (l : ℤ) (D : Finset ℤ) (F : ℤ → ℚ) (t : ℤ) : ℚ :=
  ∑ a ∈ D, ∑ b ∈ D, F (t + l*(b-a))

theorem box_lift {F : ℤ → ℚ} {c : ℚ} (hl : DifferenceLower F c) (D : Finset ℤ) (l : ℤ) :
    DifferenceLower (digitBox l D F) (c*(D.card : ℚ)^2) := by
  intro α A u
  have h := hl (A ×ˢ D) (fun x => u x.1 + l*x.2)
  rw [card_product, Nat.cast_mul] at h
  calc
    c * (D.card : ℚ)^2 * (A.card : ℚ)^2 = c * ((A.card : ℚ)*D.card)^2 := by ring
    _ ≤ _ := h
    _ = ∑ x ∈ A, ∑ y ∈ A, digitBox l D F (u y-u x) := by
      simp only [sum_product, digitBox]
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      congr 1
      ring

private theorem plus_lift {F H : ℤ → ℚ} {a b : ℚ}
    (hF : DifferenceLower F a) (hH : DifferenceLower H b) :
    DifferenceLower (fun t => F t+H t) (a+b) := by
  intro α A u
  simpa only [add_mul, sum_add_distrib] using add_le_add (hF A u) (hH A u)

def mask₁ : Finset ℤ := {0,1,3,4}
def mask₂ : Finset ℤ := {0,2}
def mask₃ : Finset ℤ := {0,4}
def alphabet : Finset ℤ := {0,1,2,4,5,7,8,9}

/-- Work with ordered triples, including the diagonal and both signs of the step. -/
def digitStepSum (l : ℤ) (F : ℤ → ℚ) (t : ℤ) : ℚ :=
  ∑ a ∈ alphabet, ∑ b ∈ alphabet, if 2*b-a ∈ alphabet then F (t+l*(b-a)) else 0

set_option maxHeartbeats 2400000 in
theorem digit_box_decomposition (l : ℤ) (F : ℤ → ℚ) (t : ℤ) :
    digitStepSum l F t = digitBox l mask₁ F t + digitBox l mask₂ F t + digitBox l mask₃ F t := by
  norm_num [digitStepSum, alphabet, digitBox, mask₁, mask₂, mask₃,
    Finset.sum_insert, Finset.sum_singleton]
  ring

theorem digit_lift {F : ℤ → ℚ} {c : ℚ} (hl : DifferenceLower F c) (l : ℤ) :
    DifferenceLower (digitStepSum l F) (24*c) := by
  intro α A u
  have h := add_le_add (add_le_add (box_lift hl mask₁ l A u) (box_lift hl mask₂ l A u))
    (box_lift hl mask₃ l A u)
  have val : c*(mask₁.card : ℚ)^2+c*(mask₂.card : ℚ)^2+c*(mask₃.card : ℚ)^2 = 24*c := by
    rw [show mask₁.card = 4 by decide, show mask₂.card = 2 by decide, show mask₃.card = 2 by decide]
    push_cast
    ring
  rw [← val]
  simpa only [digit_box_decomposition, sum_add_distrib, add_mul] using h

def digitWordSum (F : ℤ → ℚ) : ℕ → ℤ → ℚ
  | 0 => F
  | d+1 => digitStepSum (19^d) (digitWordSum F d)

theorem digit_word_lower {F : ℤ → ℚ} {c : ℚ} (h : DifferenceLower F c) (d : ℕ) :
    (24:ℚ)^d*c ≤ digitWordSum F d 0 := by
  have lift : ∀ k : ℕ, DifferenceLower (digitWordSum F k) ((24:ℚ)^k*c) := by
    intro k
    induction k with
    | zero =>
      intro α A u
      simpa only [digitWordSum, pow_zero, one_mul] using h A u
    | succ k ih =>
      intro α A u
      rw [show (24:ℚ)^(k+1)*c = 24*(24^k*c) by ring]
      exact digit_lift ih (19^k) A u
  simpa using lift d ({0} : Finset ℕ) (fun _ => 0)

end Erdos142Palette

namespace Erdos142Palette
open Finset

private theorem corr_lower {G H : Type} [Fintype G] [AddCommGroup G] [Fintype H] [AddCommGroup H]
    (f : ℤ →+ G) (g : ℤ →+ H) (w : G → ℚ) (v : H → ℚ) :
    DifferenceLower (fun t => corr w (f t)*corr v (g t))
      (((∑ i, w i)^2*(∑ j, v j)^2)/((Fintype.card G : ℚ)*Fintype.card H)) := by
  intro α A u
  have h := rectangle_collision A (fun x => f (u x)) (fun x => g (u x)) w v
  have gh : (0 : ℚ) < (Fintype.card G : ℚ) * Fintype.card H := by positivity
  simp only [map_sub]
  rw [div_mul_eq_mul_div, div_le_iff₀ gh]
  nlinarith only [h]

/-- The two halves of each alternating palette give two overlap masks of total
length half a period. Their product, averaged over both independent shifts,
retains at least a sixteenth of the signed digit triples in every dimension. -/
theorem four_mask_obstruction {G H : Type} [Fintype G] [AddCommGroup G] [Fintype H] [AddCommGroup H]
    (f : ℤ →+ G) (g : ℤ →+ H) (w₀ w₁ : G → ℚ) (v₀ v₁ : H → ℚ)
    (hw : (∑ i, w₀ i)+(∑ i, w₁ i) = (Fintype.card G : ℚ)/2)
    (hv : (∑ i, v₀ i)+(∑ i, v₁ i) = (Fintype.card H : ℚ)/2) (d : ℕ) :
    (24:ℚ)^d / 16 ≤ digitWordSum
      (fun t => 4*((corr w₀ (f t)+corr w₁ (f t))*(corr v₀ (g t)+corr v₁ (g t))) /
        ((Fintype.card G : ℚ)*Fintype.card H)) d 0 := by
  apply le_trans (le_of_eq (by ring : (24:ℚ)^d/16 = 24^d*(1/16)))
  apply digit_word_lower
  intro α A u
  let n : ℚ := Fintype.card G
  let m : ℚ := Fintype.card H
  have hn : 0 < n := by dsimp [n]; positivity
  have hm : 0 < m := by dsimp [m]; positivity
  have gh := mul_pos hn hm
  have base := add_le_add (add_le_add (corr_lower f g w₀ v₀ A u) (corr_lower f g w₀ v₁ A u))
    (add_le_add (corr_lower f g w₁ v₀ A u) (corr_lower f g w₁ v₁ A u))
  let W : ℚ := (∑ i, w₀ i)^2+(∑ i, w₁ i)^2
  let V : ℚ := (∑ i, v₀ i)^2+(∑ i, v₁ i)^2
  have nn : n = 2*((∑ i, w₀ i)+(∑ i, w₁ i)) := by dsimp [n]; linarith only [hw]
  have mm : m = 2*((∑ i, v₀ i)+(∑ i, v₁ i)) := by dsimp [m]; linarith only [hv]
  have hw' : n^2/8 ≤ W := by rw [nn]; dsimp [W]; nlinarith [sq_nonneg ((∑ i, w₀ i)-(∑ i, w₁ i))]
  have hv' : m^2/8 ≤ V := by rw [mm]; dsimp [V]; nlinarith [sq_nonneg ((∑ i, v₀ i)-(∑ i, v₁ i))]
  have hprod := mul_le_mul hw' hv' (by positivity) ((by positivity : 0 ≤ n^2/8).trans hw')
  let F := fun t => (corr w₀ (f t)+corr w₁ (f t))*(corr v₀ (g t)+corr v₁ (g t))
  have strong : (W*V/(n*m))*(A.card : ℚ)^2 ≤ ∑ x ∈ A, ∑ y ∈ A, F (u y-u x) := by
    calc
      _ = _ := by dsimp only [W,V,n,m]; ring
      _ ≤ _ := base
      _ = _ := by simp only [F, add_mul, mul_add, sum_add_distrib]; ring
  have gain : (1:ℚ)/16 ≤ 4/(n*m)*(W*V/(n*m)) := by
    rw [div_mul_div_comm, le_div_iff₀ (mul_pos gh gh)]
    nlinarith only [hprod]
  calc
    1/16*(A.card : ℚ)^2 ≤ (4/(n*m)*(W*V/(n*m)))*(A.card : ℚ)^2 :=
      mul_le_mul_of_nonneg_right gain (sq_nonneg _)
    _ = 4/(n*m)*((W*V/(n*m))*(A.card : ℚ)^2) := by ring
    _ ≤ 4/(n*m)*(∑ x ∈ A, ∑ y ∈ A, F (u y-u x)) :=
      mul_le_mul_of_nonneg_left strong (by positivity)
    _ = ∑ x ∈ A, ∑ y ∈ A, 4*F (u y-u x)/(n*m) := by
      simp only [mul_sum]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      ring

end Erdos142Palette

namespace Erdos142Palette
open Finset
-- Alternating-block count from @pmcao, project notes #240057 and #240238.
def lowerBlock (L x : ℕ) : Prop := x % (2*L) < L
instance (L x : ℕ) : Decidable (lowerBlock L x) := inferInstanceAs (Decidable (_ < _))

theorem lowerBlock_flip {L : ℕ} (hL : 0 < L) (x : ℕ) :
    lowerBlock L (L+x) ↔ ¬lowerBlock L x := by
  let b := x % (2*L)
  have hb : b < 2*L := Nat.mod_lt _ (by omega)
  have hh : L % (2*L) = L := Nat.mod_eq_of_lt (by omega)
  change (L+x) % (2*L) < L ↔ ¬b < L
  rw [Nat.add_mod, hh]
  change (L+b) % (2*L) < L ↔ ¬b < L
  by_cases h : b < L
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem lowerBlock_mono_low {L r a : ℕ} (ha : a < L) (hr : r ≤ L) :
    ((lowerBlock L a ↔ lowerBlock L (a+r)) ∧
      (lowerBlock L (a+r) ↔ lowerBlock L (a+2*r))) ↔ a < L-2*r := by
  have h0 : lowerBlock L a := by
    unfold lowerBlock
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have h1 : lowerBlock L (a+r) ↔ a+r<L := by
    unfold lowerBlock
    rw [Nat.mod_eq_of_lt (by omega)]
  by_cases h : a+r<L
  · have h2 : lowerBlock L (a+2*r) ↔ a+2*r<L := by
      unfold lowerBlock
      rw [Nat.mod_eq_of_lt (by omega)]
    rw [h2,h1]
    simp [h0,h]
    omega
  · simp [h0,h1,h]
    omega

theorem count_block_mono {L r : ℕ} (hL : 0 < L) (hr : r ≤ L) :
    ((range (2*L)).filter (fun a =>
      (lowerBlock L a ↔ lowerBlock L (a+r)) ∧
      (lowerBlock L (a+r) ↔ lowerBlock L (a+2*r)))).card = 2*(L-2*r) := by
  classical
  let k := L-2*r
  have hk : k ≤ L := Nat.sub_le _ _
  have sets : (range (2*L)).filter (fun a =>
      (lowerBlock L a ↔ lowerBlock L (a+r)) ∧
      (lowerBlock L (a+r) ↔ lowerBlock L (a+2*r))) = range k ∪ Ico L (L+k) := by
    ext a
    simp only [mem_filter,mem_range,mem_union,mem_Ico]
    by_cases ha : a < L
    · rw [lowerBlock_mono_low ha hr]
      dsimp [k]
      omega
    · by_cases hb : a < 2*L
      · let b := a-L
        have hba : a = L+b := by dsimp [b]; omega
        have hbL : b < L := by dsimp [b]; omega
        rw [hba]
        simp only [Nat.add_assoc,lowerBlock_flip hL,not_iff_not]
        rw [lowerBlock_mono_low hbL hr]
        dsimp [k]
        omega
      · omega
  rw [sets,card_union_of_disjoint,card_range,Nat.card_Ico]
  · omega
  · apply disjoint_left.mpr
    intro a ha hb
    simp only [mem_range,mem_Ico] at ha hb
    omega
def blockStarts (L : ℕ) [NeZero (2*L)] (d : ZMod (2*L)) : Finset (ZMod (2*L)) :=
  univ.filter fun x => (x.val < L ↔ (x+d).val < L) ∧ ((x+d).val < L ↔ (x+(d+d)).val < L)

theorem blockStarts_neg (L : ℕ) [NeZero (2*L)] (d : ZMod (2*L)) :
    (blockStarts L d).card = (blockStarts L (-d)).card := by
  apply card_equiv (Equiv.addRight (d+d))
  intro x
  have h1 : x+(d+d)+ -d = x+d := by abel
  have h2 : x+(d+d)+(-d + -d) = x := by abel
  simp only [blockStarts,mem_filter,mem_univ,true_and,Equiv.coe_addRight,h1,h2]
  tauto

theorem blockStarts_nat (L : ℕ) [NeZero (2*L)] (hL : 0<L) {r : ℕ} (hr : r≤L) :
    (blockStarts L (r : ZMod (2*L))).card = 2*(L-2*r) := by
  rw [← count_block_mono hL hr]
  have hmem (a : ℕ) : (a : ZMod (2*L)) ∈ blockStarts L (r : ZMod (2*L)) ↔
      ((lowerBlock L a ↔ lowerBlock L (a+r)) ∧ (lowerBlock L (a+r) ↔ lowerBlock L (a+2*r))) := by
    simp only [blockStarts,mem_filter,mem_univ,true_and,lowerBlock,←Nat.cast_add,ZMod.val_natCast,two_mul]
  apply card_nbij' ZMod.val (fun a : ℕ => (a : ZMod (2*L)))
  · intro x hx
    exact mem_filter.mpr ⟨mem_range.mpr x.val_lt,(hmem x.val).mp (by simpa using hx)⟩
  · intro a ha
    exact (hmem a).mpr (mem_filter.mp ha).2
  · intro x hx
    exact ZMod.natCast_zmod_val x
  · intro a ha
    exact ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp ha).1)

theorem blockStarts_exact (L : ℕ) [NeZero (2*L)] (hL : 0<L) (d : ZMod (2*L)) :
    (blockStarts L d).card = 2*(L-2*min d.val (2*L-d.val)) := by
  have hd := d.val_lt
  by_cases h : d.val ≤ L
  · rw [min_eq_left (by omega)]
    simpa using blockStarts_nat L hL h
  · rw [min_eq_right (by omega),blockStarts_neg]
    have : NeZero d := ⟨by intro he; simp [he] at h⟩
    have hn : (-d).val = 2*L-d.val := ZMod.val_neg_of_ne_zero d
    have hs : (-d).val ≤ L := by omega
    have hcard := blockStarts_nat L hL hs
    rw [ZMod.natCast_zmod_val,hn] at hcard
    exact hcard
end Erdos142Palette

namespace Erdos142Palette
open Finset

private def intervalMask (M h : ℕ) (x : ZMod M) : ℚ := if x.val < h then 1 else 0

private theorem interval_mass {M : ℕ} [NeZero M] {h : ℕ} (hc : h ≤ M) :
    (∑ x, intervalMask M h x) = h := by
  have hx : ((univ : Finset (ZMod M)).filter (fun x => x.val < h)).card = (range h).card := by
    apply card_bij (fun x _ => x.val)
    · exact fun _ hx => mem_range.mpr (mem_filter.mp hx).2
    · exact fun _ _ _ _ he => ZMod.val_injective M he
    · intro y hy
      have hyh := mem_range.mp hy
      have hval := ZMod.val_natCast_of_lt (hyh.trans_le hc)
      exact ⟨(y : ZMod M), mem_filter.mpr ⟨mem_univ _,by rwa [hval]⟩, hval⟩
  have hh := hx.trans (card_range h)
  simp [intervalMask, hh]

private theorem interval_corr_nat {L h r : ℕ} [NeZero (2*L)] (hh : h ≤ L) (hr : r ≤ L) :
    corr (intervalMask (2*L) h) (r : ZMod (2*L)) = ((h-r : ℕ) : ℚ) := by
  have hL := NeZero.ne (2*L)
  have hr' : r < 2*L := by omega
  rw [← interval_mass (M:=2*L) (h:=h-r) (by omega)]
  apply sum_congr rfl
  intro x _
  by_cases hxh : x.val < h
  · have hp : x.val + (r : ZMod (2*L)).val < 2*L := by
      rw [ZMod.val_natCast_of_lt hr']; omega
    rw [intervalMask, if_pos hxh, one_mul]
    simp only [intervalMask, ZMod.val_add_of_lt hp, ZMod.val_natCast_of_lt hr']
    split_ifs <;> first | rfl | omega
  · have hxsub : ¬x.val < h-r := by omega
    simp [intervalMask, hxh, hxsub]

private theorem corr_neg {G : Type*} [Fintype G] [AddCommGroup G] (w : G → ℚ) (t : G) :
    corr w (-t) = corr w t := by
  unfold corr
  apply Fintype.sum_equiv (Equiv.addRight (-t))
  intro x
  simp [mul_comm]

private theorem interval_corr {L h : ℕ} [NeZero (2*L)] (hh : h ≤ L) (t : ZMod (2*L)) :
    corr (intervalMask (2*L) h) t = ((h-min t.val (2*L-t.val) : ℕ) : ℚ) := by
  have hlt := t.val_lt
  by_cases h : t.val ≤ L
  · rw [min_eq_left (by omega)]
    simpa using interval_corr_nat hh h
  · rw [min_eq_right (by omega), ← corr_neg _ t]
    have : NeZero t := ⟨by intro hz; simp [hz] at h⟩
    have neg := ZMod.val_neg_of_ne_zero t
    have hneg : (-t).val ≤ L := by omega
    have result := interval_corr_nat hh hneg
    rw [ZMod.natCast_zmod_val,neg] at result
    exact result

/-- The monochromatic-start function is the sum of two interval overlap
kernels, including the case of an odd block length. -/
theorem block_autocorrelation {L : ℕ} [NeZero (2*L)] (t : ZMod (2*L)) :
    ((blockStarts L t).card : ℚ) =
      2*(corr (intervalMask (2*L) (L/2)) t + corr (intervalMask (2*L) ((L+1)/2)) t) := by
  have hL := NeZero.ne (2*L)
  rw [blockStarts_exact L (by omega), interval_corr (by omega), interval_corr (by omega)]
  generalize min t.val (2*L-t.val) = r
  have hx : L-2*r = (L/2-r)+((L+1)/2-r) := by omega
  rw [hx]
  push_cast
  ring

theorem two_block_obstruction {L J : ℕ} [NeZero (2*L)] [NeZero (2*J)] (d : ℕ) :
    (24:ℚ)^d/16 ≤ digitWordSum (fun t =>
      ((blockStarts L (t : ZMod (2*L))).card : ℚ) *
       (blockStarts J (t : ZMod (2*J))).card / ((2*L : ℕ)*(2*J : ℕ) : ℚ)) d 0 := by
  have hm (N : ℕ) [NeZero (2*N)] :
      (∑ x, intervalMask (2*N) (N/2) x) + (∑ x, intervalMask (2*N) ((N+1)/2) x) =
        (Fintype.card (ZMod (2*N)) : ℚ)/2 := by
    rw [interval_mass (by omega), interval_mass (by omega), ZMod.card, ← Nat.cast_add]
    rw [show N/2+(N+1)/2=N by omega]
    push_cast
    ring
  have H := four_mask_obstruction (Int.castAddHom (ZMod (2*L))) (Int.castAddHom (ZMod (2*J)))
    _ _ _ _ (hm L) (hm J) d
  convert H using 1
  congr 2
  funext t
  simp only [Int.coe_castAddHom, block_autocorrelation, ZMod.card]
  push_cast
  ring

end Erdos142Palette

namespace Erdos142Palette
open Finset

private theorem digit_box_flip (l : ℤ) (D : Finset ℤ) (F : ℤ → ℚ) (t : ℤ) :
    digitBox l D F (-t) = digitBox l D (fun x => F (-x)) t := by
  unfold digitBox
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  congr 1
  ring

private theorem word_flip (d : ℕ) (F : ℤ → ℚ) (t : ℤ) :
    digitWordSum F d (-t) = digitWordSum (fun x => F (-x)) d t := by
  induction d generalizing t with
  | zero => rfl
  | succ d ih =>
    have hfun : (fun z => digitWordSum F d (-z)) = digitWordSum (fun x => F (-x)) d :=
      funext ih
    simp only [digitWordSum, digit_box_decomposition, digit_box_flip, hfun]

private theorem word_add (d : ℕ) (F H : ℤ → ℚ) (t : ℤ) :
    digitWordSum (fun x => F x+H x) d t = digitWordSum F d t+digitWordSum H d t := by
  induction d generalizing t with
  | zero => rfl
  | succ d ih =>
    have sel (P : Prop) [Decidable P] (a b : ℚ) :
        (if P then a+b else 0) = (if P then a else 0) + (if P then b else 0) := by
      by_cases h : P <;> simp [h]
    simp only [digitWordSum, digitStepSum, ih, sel, sum_add_distrib]

private theorem digit_range {a : ℤ} (ha : a ∈ alphabet) : 0 ≤ a ∧ a ≤ 9 := by
  simp only [alphabet, mem_insert, mem_singleton] at ha
  omega

/-- An integer linear combination of one signed step from each radix position
can vanish only if every step vanishes, since the signed digit sizes are at most nine. -/
private theorem word_diagonal (d : ℕ) (k : ℤ) :
    digitWordSum (fun x => if x=0 then 1 else 0) d (19^d*k) =
      if k=0 then (8:ℚ)^d else 0 := by
  induction d generalizing k with
  | zero => simp [digitWordSum]
  | succ d ih =>
    have step_arg (a b : ℤ) :
        19^(d+1)*k+19^d*(b-a) = 19^d*(19*k+(b-a)) := by rw [pow_succ]; ring
    simp only [digitWordSum, digitStepSum, step_arg, ih]
    by_cases hk : k=0
    · subst k
      simp only [mul_zero, zero_add, sub_eq_zero, if_true]
      have row (a : ℤ) (ha : a ∈ alphabet) :
          (∑ b ∈ alphabet, if 2*b-a ∈ alphabet then (if b=a then (8:ℚ)^d else 0) else 0) = 8^d := by
        apply (sum_eq_single_of_mem a ha ?_).trans
        · simp [show 2*a-a=a by ring, ha]
        · intro b _ hb
          simp [hb]
      rw [sum_congr rfl row, sum_const, nsmul_eq_mul, show alphabet.card=8 by decide]
      push_cast
      ring
    · rw [if_neg hk]
      apply sum_eq_zero
      intro a ha
      apply sum_eq_zero
      intro b hb
      obtain ⟨a0,a9⟩ := digit_range ha
      obtain ⟨b0,b9⟩ := digit_range hb
      have hne : 19*k+(b-a) ≠ 0 := by omega
      simp [hne]

def retention (L J : ℕ) [NeZero (2*L)] [NeZero (2*J)] (t : ℤ) : ℚ :=
  ((blockStarts L (t : ZMod (2*L))).card : ℚ) * (blockStarts J (t : ZMod (2*J))).card /
    ((2*L : ℕ)*(2*J : ℕ) : ℚ)

private theorem retention_zero (L J : ℕ) [NeZero (2*L)] [NeZero (2*J)] : retention L J 0 = 1 := by
  have hl := NeZero.ne (2*L)
  have hj := NeZero.ne (2*J)
  have hl' : L ≠ 0 := by omega
  have hj' : J ≠ 0 := by omega
  simp [retention, blockStarts, ZMod.card, hl', hj']

private theorem retention_neg (L J : ℕ) [NeZero (2*L)] [NeZero (2*J)] (t : ℤ) :
    retention L J (-t) = retention L J t := by
  simp only [retention, Int.cast_neg, ← blockStarts_neg]

/-- Even when L and J are chosen separately for every dimension, the left side
of the averaged two-palette chart grows at least as 24^d/2 + 8·8^d. -/
theorem positive_step_obstruction {L J : ℕ} [NeZero (2*L)] [NeZero (2*J)] (d : ℕ) :
    (24:ℚ)^d/2 + 8*8^d ≤ 16*(8^d +
      digitWordSum (fun t => if 0<t then retention L J t else 0) d 0) := by
  let F := fun t : ℤ => if 0<t then retention L J t else 0
  let D := fun t : ℤ => if t=0 then (1:ℚ) else 0
  have split : retention L J = fun t => D t + (F t + F (-t)) := by
    funext t
    rcases lt_trichotomy t 0 with ht | ht | ht
    · simp [D,F,ht.ne,ht.not_gt,ht,retention_neg]
    · subst t; simp [D,F,retention_zero]
    · simp [D,F,ht.ne',ht,not_lt_of_ge ht.le]
  have H := two_block_obstruction (L:=L) (J:=J) d
  change (24:ℚ)^d/16 ≤ digitWordSum (retention L J) d 0 at H
  have diag : digitWordSum D d 0 = (8:ℚ)^d := by simpa [D] using word_diagonal d 0
  have flip : digitWordSum (fun t => F (-t)) d 0 = digitWordSum F d 0 := by
    simpa only [neg_zero] using (word_flip d F 0).symm
  rw [split,word_add,word_add,diag,flip] at H
  change (24:ℚ)^d/2+8*8^d ≤ 16*(8^d+digitWordSum F d 0)
  linarith only [H]

end Erdos142Palette

namespace Erdos142Palette
open Finset

/-- The fraction of translations preserving a monochromatic 3-term progression
with fixed common difference, for any two-color palette on a finite group. -/
def binaryRetention {G : Type} [Fintype G] [AddCommGroup G] (χ : G → Bool) (t : G) : ℚ :=
  ((univ.filter (fun x => χ x = χ (x+t) ∧ χ (x+t) = χ (x+t+t))).card : ℚ) / Fintype.card G

private def sign (b : Bool) : ℚ := if b then 1 else -1

private theorem binary_expansion {G : Type} [Fintype G] [AddCommGroup G] (χ : G → Bool) (t : G) :
    4*binaryRetention χ t =
      1 + (2*corr (fun x => sign (χ x)) t + corr (fun x => sign (χ x)) (t+t)) / Fintype.card G := by
  have total (x : G) :
      4*(if χ x = χ (x+t) ∧ χ (x+t) = χ (x+t+t) then 1 else 0 : ℚ) =
        1 + (sign (χ x)*sign (χ (x+t)) + sign (χ (x+t))*sign (χ (x+t+t)) +
          sign (χ x)*sign (χ (x+t+t))) := by
    generalize χ x=a, χ (x+t)=b, χ (x+t+t)=c
    cases a <;> cases b <;> cases c <;> norm_num [sign]
  have shift : (∑ x, sign (χ (x+t))*sign (χ (x+t+t))) = corr (fun x => sign (χ x)) t :=
    Fintype.sum_equiv (Equiv.addRight t) _ _ (fun _ => rfl)
  have h := sum_congr (s₁:= (univ : Finset G)) rfl (fun x _ => total x)
  rw [← mul_sum] at h
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, shift] at h
  have hpos : (0 : ℚ) < Fintype.card G := by positivity
  have hcard :
      (∑ x : G, (if χ x = χ (x+t) ∧ χ (x+t) = χ (x+t+t) then 1 else 0 : ℚ)) =
        ((univ.filter (fun x => χ x = χ (x+t) ∧ χ (x+t) = χ (x+t+t))).card : ℚ) := by simp
  rw [hcard] at h
  unfold binaryRetention
  field_simp
  simp only [corr, ← add_assoc] at *
  linarith only [h]

private def Dominates (W : ℤ → ℚ) : Prop :=
  ∀ {G : Type} [Fintype G] [AddCommGroup G] (f : ℤ →+ G) (v : G → ℚ)
    {α : Type} (A : Finset α) (u : α → ℤ),
    (∑ x ∈ A, ∑ y ∈ A, corr v (f (u y-u x))) ≤
      ∑ x ∈ A, ∑ y ∈ A, W (u y-u x)*corr v (f (u y-u x))

private theorem factor_corr {G H : Type} [Fintype G] [AddCommGroup G]
    [Fintype H] [AddCommGroup H] (w : G → ℚ) (v : H → ℚ) (a : G) (b : H) :
    corr (fun z : G × H => w z.1*v z.2) (a,b) = corr w a*corr v b := by
  simp only [corr, Fintype.sum_prod_type, Prod.fst_add, Prod.snd_add, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro x _
  apply sum_congr rfl; intro y _
  ring

private theorem dominates_append {W : ℤ → ℚ} (hW : Dominates W) {H : Type}
    [Fintype H] [AddCommGroup H] (g : ℤ →+ H) (χ : H → Bool) :
    Dominates (fun t => W t*(4*binaryRetention χ (g t))) := by
  intro G _ _ f v α A u
  let s := fun x => sign (χ x)
  let T := fun F : ℤ → ℚ => ∑ x ∈ A, ∑ y ∈ A, F (u y-u x)
  let C := fun t => corr v (f t)
  have hmain := hW f v A u
  have nonneg (g' : ℤ →+ H) :
      0 ≤ T (fun t => W t*(C t*corr s (g' t))) := by
    have hpair := hW (f.prod g') (fun z : G × H => v z.1*s z.2) A u
    simp only [AddMonoidHom.prod_apply, factor_corr] at hpair
    have lower := corr_lower f g' v s A u
    apply le_trans _ hpair
    apply le_trans _ lower
    positivity
  have q := nonneg g
  have r := nonneg (g+g)
  have hcard : (0 : ℚ) < Fintype.card H := by positivity
  let p : ℚ := Fintype.card H
  have hp : 0<p := hcard
  have split (t : ℤ) :
      W t*(4*binaryRetention χ (g t))*C t =
        W t*C t + ((2/p)*(W t*(C t*corr s (g t))) +
                  (1/p)*(W t*(C t*corr s ((g+g) t)))) := by
    rw [binary_expansion]
    simp only [C,s,p,AddMonoidHom.add_apply]
    ring
  change _ ≤ T (fun t => W t*(4*binaryRetention χ (g t))*C t)
  simp only [T,split,sum_add_distrib,← mul_sum]
  exact le_add_of_le_of_nonneg hmain
    (add_nonneg (mul_nonneg (by positivity) q) (mul_nonneg (by positivity) r))

/-- An arbitrary list of independently translated binary palettes. The periods,
finite abelian groups, and choice of both color classes may vary at each bit. -/
inductive BinaryProduct : (ℤ → ℚ) → ℕ → Prop
  | empty : BinaryProduct (fun _ => 1) 0
  | append {W : ℤ → ℚ} {n : ℕ} {H : Type} [Fintype H] [AddCommGroup H]
      (hW : BinaryProduct W n) (g : ℤ →+ H) (χ : H → Bool) :
      BinaryProduct (fun t => W t*binaryRetention χ (g t)) (n+1)

private theorem bit_zero {G : Type} [Fintype G] [AddCommGroup G] (χ : G → Bool) :
    binaryRetention χ 0 = 1 := by simp [binaryRetention]

private theorem bit_even {G : Type} [Fintype G] [AddCommGroup G] (χ : G → Bool) (t : G) :
    binaryRetention χ (-t) = binaryRetention χ t := by
  have h := binary_expansion χ (-t)
  rw [← neg_add, corr_neg, corr_neg] at h
  linarith only [h,binary_expansion χ t]

private theorem product_signs {W : ℤ → ℚ} {s : ℕ} (h : BinaryProduct W s) :
    W 0=1 ∧ ∀ t, W (-t) = W t := by
  induction h with
  | empty => simp
  | append h g χ ih =>
    constructor
    · simp [ih.1,bit_zero]
    · intro t
      simp only [ih.2, map_neg, bit_even]

private theorem product_dominates {W : ℤ → ℚ} {s : ℕ} (h : BinaryProduct W s) :
    Dominates (fun t => (4:ℚ)^s*W t) := by
  induction h with
  | empty =>
    intro G _ _ f v α A u
    simp
  | @append W n H _ _ h g χ ih =>
    intro G _ _ f v α A u
    have hh := dominates_append (W:=fun t => (4:ℚ)^n*W t) ih g χ f v A u
    simpa only [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hh

private theorem product_lower {W : ℤ → ℚ} {s : ℕ} (h : BinaryProduct W s) :
    DifferenceLower W (1/(4:ℚ)^s) := by
  intro α A u
  let f : ℤ →+ ZMod 1 := 0
  have main := product_dominates h f (fun _ => 1) A u
  simp only [corr,sum_const,card_univ,ZMod.card,
    nsmul_eq_mul,Nat.cast_one,mul_one,← mul_sum] at main
  rw [one_div, ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
  simpa only [nsmul_eq_mul, sq, mul_comm] using main

/-- No independently translated collection of binary periodic palettes can
make the averaged full-set positive-triple chart work with a uniform constant.
The number of bits may depend on the dimension. -/
theorem arbitrary_binary_obstruction {W : ℤ → ℚ} {s : ℕ} (h : BinaryProduct W s) (d : ℕ) :
    (24:ℚ)^d/2 + (4:ℚ)^s*8^d/2 ≤ (4:ℚ)^s*(8^d +
      digitWordSum (fun t => if 0<t then W t else 0) d 0) := by
  let F := fun t : ℤ => if 0<t then W t else 0
  let D := fun t : ℤ => if t=0 then (1:ℚ) else 0
  obtain ⟨hzero,heven⟩ := product_signs h
  have hsplit : W = fun t => D t+(F t+F (-t)) := by
    funext t
    rcases lt_trichotomy t 0 with ht|ht|ht
    · simp [D,F,ht.ne,ht.not_gt,ht,heven]
    · subst t; simp [D,F,hzero]
    · simp [D,F,ht.ne',ht,not_lt_of_ge ht.le]
  have all := digit_word_lower (product_lower h) d
  have diag : digitWordSum D d 0 = (8:ℚ)^d := by simpa [D] using word_diagonal d 0
  have flip : digitWordSum (fun t => F (-t)) d 0 = digitWordSum F d 0 := by
    simpa only [neg_zero] using (word_flip d F 0).symm
  rw [hsplit,word_add,word_add,diag,flip] at all
  rw [mul_one_div,div_le_iff₀ (by positivity)] at all
  change _ ≤ (4:ℚ)^s*(8^d+digitWordSum F d 0)
  linarith only [all]

end Erdos142Palette
