import ShortShifts

/-! Refine the shift-pair count of PR #43300 by omitting all displacements
divisible by a chosen modulus. The short-pair identity counts both orders. -/

namespace Erdos142ResidueShifts
open Finset

def shifts (Q b : ℕ) := (Ioc 0 Q).filter fun d => ¬b ∣ d

def overlap (T : Finset ℕ) (d : ℕ) := T.filter fun x => x+d∈T

def across (T : Finset ℕ) (b : ℕ) := (T ×ˢ T).filter fun w => w.1%b≠w.2%b

def near (T : Finset ℕ) (Q b : ℕ) := (across T b).filter fun w => w.1≤w.2+Q ∧ w.2≤w.1+Q

private theorem mem_near {x y Q b : ℕ} {T : Finset ℕ} :
    (x,y) ∈ near T Q b ↔ x∈T ∧ y∈T ∧ x%b≠y%b ∧ x≤y+Q ∧ y≤x+Q := by
  simp only [near,across,mem_filter,mem_product]
  tauto

theorem short_pair_identity (T : Finset ℕ) (Q b : ℕ) :
    2*(∑ d ∈ shifts Q b, (overlap T d).card) = (near T Q b).card := by
  let P := near T Q b
  let inc (w : ℕ×ℕ) := w.1<w.2
  have forward : (∑ d ∈ shifts Q b, (overlap T d).card) = (P.filter inc).card := by
    rw [←card_sigma]
    apply card_bij' (fun (w : (d : ℕ) × ℕ) _ => (w.2,w.2+w.1))
      (fun (w : ℕ×ℕ) _ => ⟨w.2-w.1,w.1⟩)
    · rintro ⟨d,x⟩ h
      obtain ⟨hd,hx⟩ := mem_sigma.mp h
      obtain ⟨hr,hnd⟩ := mem_filter.mp hd
      obtain ⟨hd₀,hdQ⟩ := mem_Ioc.mp hr
      change 0<d at hd₀
      change d≤Q at hdQ
      obtain ⟨hx,hxd⟩ := mem_filter.mp hx
      have hmod : x%b ≠ (x+d)%b := by
        intro he
        exact hnd (by simpa using (Nat.modEq_iff_dvd' (Nat.le_add_right x d)).mp he)
      exact mem_filter.mpr ⟨mem_near.mpr ⟨hx,hxd,hmod,by change x≤x+d+Q; omega,
        by change x+d≤x+Q; omega⟩,by change x<x+d; omega⟩
    · rintro ⟨x,y⟩ h
      obtain ⟨hp,hxy⟩ := mem_filter.mp h
      obtain ⟨hx,hy,hmod,_,hQ⟩ := mem_near.mp hp
      change x<y at hxy
      apply mem_sigma.mpr
      refine ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨by change 0<y-x; omega,by change y-x≤Q; omega⟩,?_⟩,
        mem_filter.mpr ⟨hx,?_⟩⟩
      · exact fun hd => hmod ((Nat.modEq_iff_dvd' hxy.le).mpr hd)
      · simpa [show x+(y-x)=y by omega] using hy
    · rintro ⟨d,x⟩ _
      simp
    · rintro ⟨x,y⟩ h
      have hxy : x<y := (mem_filter.mp h).2
      simp [show x+(y-x)=y by omega]
  have swap {w : ℕ×ℕ} (hw : w∈P) : w.swap∈P := by
    obtain ⟨x,y⟩ := w
    obtain ⟨hx,hy,hmod,ha,hb⟩ := mem_near.mp hw
    exact mem_near.mpr ⟨hy,hx,Ne.symm hmod,hb,ha⟩
  have nne {w : ℕ×ℕ} (h : w∈P) : w.1 ≠ w.2 := by
    obtain ⟨x,y⟩ := w
    exact fun hxy => (mem_near.mp h).2.2.1 (congrArg (·%b) hxy)
  have rev : (P.filter inc).card = (P.filter fun w => ¬inc w).card := by
    refine card_bij' (fun w _ => w.swap) (fun w _ => w.swap) ?_ ?_ ?_ ?_
    · intro w h
      obtain ⟨hw,hi⟩ := mem_filter.mp h
      apply mem_filter.mpr
      refine ⟨swap hw,?_⟩
      change ¬w.2<w.1
      exact not_lt_of_ge (le_of_lt hi)
    · intro w h
      obtain ⟨hw,hi⟩ := mem_filter.mp h
      apply mem_filter.mpr
      refine ⟨swap hw,?_⟩
      change w.2<w.1
      exact lt_of_le_of_ne (le_of_not_gt hi) (Ne.symm (nne hw))
    · simp
    · simp
  have hh := card_filter_add_card_filter_not inc (s:=P)
  change 2*(∑ d ∈ shifts Q b, (overlap T d).card) = P.card
  omega

def block (T : Finset ℕ) (b r : ℕ) := T.filter fun x => x%b=r

theorem across_card (T : Finset ℕ) {b : ℕ} (hb : 0<b) :
    (across T b).card = T.card^2 - ∑ r ∈ range b, (block T b r).card^2 := by
  let P := (T ×ˢ T).filter fun w => w.1%b=w.2%b
  have hmap : ∀ w ∈ P, w.1%b∈range b := fun w _ => mem_range.mpr (Nat.mod_lt _ hb)
  have eq : P.card = ∑ r ∈ range b, (block T b r).card^2 := by
    rw [card_eq_sum_card_fiberwise hmap]
    apply sum_congr rfl
    intro r _
    rw [pow_two,←card_product]
    apply congrArg card
    ext ⟨x,y⟩
    simp only [P,block,mem_filter,mem_product]
    grind
  have hsum := card_filter_add_card_filter_not (fun w : ℕ×ℕ => w.1%b=w.2%b) (s:=T ×ˢ T)
  change P.card + (across T b).card = _ at hsum
  rw [eq,card_product,←pow_two] at hsum
  omega

theorem shifts_card (Q b : ℕ) : (shifts Q b).card = Q-Q/b := by
  have hh := card_filter_add_card_filter_not (fun d : ℕ => b ∣ d) (s:=Ioc 0 Q)
  rw [Nat.Ioc_filter_dvd_card_eq_div,Nat.card_Ioc,Nat.sub_zero] at hh
  change Q/b + (shifts Q b).card = Q at hh
  omega

def roots (A : Finset ℕ) (s : ℕ) := A.filter fun x => x+s∈A ∧ x+2*s∈A

/-- A common admissible displacement controls all four spacings by the number
of ordered cross-residue pairs of starts at distance at most Q. -/
theorem common_short_residue_shift (A : Finset ℕ) {Q b : ℕ} (hQ : 0<Q) (hb : 2≤b) :
    ∃ d : ℕ, 0<d ∧ d≤Q ∧ ¬b∣d ∧ ∀ s : ℕ, 0<s → s≤4 →
      2*(Q-Q/b)*(Erdos142ShortShifts.starts A d s).card ≤
        ∑ j ∈ Icc 1 4, (near (roots A j) Q b).card := by
  let I := shifts Q b
  let J := Icc 1 4
  let w (d j : ℕ) := (overlap (roots A j) d).card
  have hI : I.Nonempty := ⟨1,mem_filter.mpr ⟨mem_Ioc.mpr ⟨by decide,hQ⟩,
    fun hd => by have := Nat.le_of_dvd (by decide : 0<1) hd; omega⟩⟩
  have sumid : 2*(∑ d ∈ I, ∑ j ∈ J, w d j) = ∑ j ∈ J, (near (roots A j) Q b).card := by
    rw [sum_comm,mul_sum]
    exact sum_congr rfl (fun j _ => short_pair_identity (roots A j) Q b)
  obtain ⟨d,hd,hmin⟩ := exists_min_image I (fun d => ∑ j ∈ J,w d j) hI
  obtain ⟨hdi,hdb⟩ := mem_filter.mp hd
  obtain ⟨hd₀,hdQ⟩ := mem_Ioc.mp hdi
  refine ⟨d,hd₀,hdQ,hdb,?_⟩
  intro s hs₀ hs4
  have hsum := sum_le_sum (fun e he => hmin e he)
  rw [sum_const,Nat.nsmul_eq_mul] at hsum
  have hs : w d s ≤ ∑ j ∈ J,w d j :=
    single_le_sum (fun j _ => Nat.zero_le (w d j)) (mem_Icc.mpr ⟨hs₀,hs4⟩)
  have eq : Erdos142ShortShifts.starts A d s = overlap (roots A s) d := by
    ext x
    simp only [Erdos142ShortShifts.starts,overlap,roots,mem_filter]
    tauto
  rw [eq,←shifts_card,←sumid]
  simpa only [w,I,Nat.mul_assoc] using
    (Nat.mul_le_mul_left 2 ((Nat.mul_le_mul_left I.card hs).trans hsum))

/-- The residue histogram alone provides a bound after dropping the distance restriction. -/
theorem common_residue_shift (A : Finset ℕ) {Q b : ℕ} (hQ : 0<Q) (hb : 2≤b) :
    ∃ d : ℕ, 0<d ∧ d≤Q ∧ ¬b∣d ∧ ∀ s : ℕ, 0<s → s≤4 →
      2*(Q-Q/b)*(Erdos142ShortShifts.starts A d s).card ≤
        ∑ j ∈ Icc 1 4, ((roots A j).card^2 - ∑ r ∈ range b, (block (roots A j) b r).card^2) := by
  obtain ⟨d,h₀,h₁,h₂,hgood⟩ := common_short_residue_shift A hQ hb
  refine ⟨d,h₀,h₁,h₂,fun s hs hs' => (hgood s hs hs').trans (sum_le_sum ?_)⟩
  intro j _
  rw [←across_card _ (by omega : 0<b)]
  apply card_le_card
  exact filter_subset _ _

/-- The short-pair budget in the units of the triggered shift statement.
The threshold can be any real number, including the one from a first crossing. -/
theorem shift_of_short_pair_budget (A : Finset ℕ) {Q b : ℕ} {B : ℝ}
    (hQ : 0<Q) (hb : 2≤b)
    (budget : ((∑ j ∈ Icc 1 4, (near (roots A j) Q b).card : ℕ):ℝ) ≤
      ((2*(Q-Q/b):ℕ):ℝ)*(B-1)) :
    ∃ d : ℕ, 0<d ∧ d≤Q ∧ ¬b∣d ∧ ∀ s : ℕ, 0<s → s≤4 →
      1+((Erdos142ShortShifts.starts A d s).card:ℝ) ≤ B := by
  obtain ⟨d,h₀,h₁,h₂,hgood⟩ := common_short_residue_shift A hQ hb
  refine ⟨d,h₀,h₁,h₂,?_⟩
  intro s hs hs'
  have hcast : ((2*(Q-Q/b):ℕ):ℝ)*((Erdos142ShortShifts.starts A d s).card:ℝ) ≤
      ((∑ j ∈ Icc 1 4, (near (roots A j) Q b).card : ℕ):ℝ) := by exact_mod_cast hgood s hs hs'
  have hdpos : 0 < Q-Q/b := Nat.sub_pos_of_lt (Nat.div_lt_self hQ hb)
  have hpos : (0:ℝ) < ((2*(Q-Q/b):ℕ):ℝ) := by exact_mod_cast Nat.mul_pos (by decide : 0<2) hdpos
  have h := le_of_mul_le_mul_left (hcast.trans budget) hpos
  linarith

end Erdos142ResidueShifts
