import CofactorBands
import Mathlib.Data.Nat.Periodic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq

/-! Exact integer count for the two-factor digit test of Erdős #396. The
interval here includes every candidate for the second factor, including
composite integers. The count does not require information about primes in
short intervals. -/

namespace Erdos396Bands

open Finset
open scoped Classical

/-- On `[ap,2ap)`, the pair of digit tests reduces to one upper-half residue. -/
theorem candidate_iff {p q a i : ℕ} (ha : 0<a) (hp : 4*a^2<p) (hi : 2*i<p)
    (hq : q ∈ Ico (a*p) (2*(a*p))) :
    (Hit p (i+a*p*q) ∧ Hit q (i+a*p*q)) ↔ p ≤ 2*((a*q)%p) := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hq
  have hpa : p≤a*p := Nat.le_mul_of_pos_left p ha
  rw [two_factor_cofactor_iff ha hp (hpa.trans hl) hi, ← half_residue_iff (by omega)]
  refine ⟨And.left, fun h => ⟨h,?_⟩⟩
  have hstrict : a*p<q := by
    by_contra! h'
    have he : q=a*p := by omega
    rw [he, ← Nat.mul_assoc, Nat.mul_mod_left] at h
    omega
  rw [show 2*(a*p)/q=1 by apply Nat.div_eq_of_lt_le <;> omega]

/-- Multiplication by a unit permutes the residues, so an upper half occupies
exactly `p/2` places in a block of length `p`. -/
private theorem one_block {a p : ℕ} (hp : 0<p) (hc : p.Coprime a) :
    (p.count (fun x => p≤2*((a*x)%p)))=p/2 := by
  let f := fun x : ℕ => (a*x)%p
  have hinj : Set.InjOn f (range p : Set ℕ) := by
    intro x hx y hy e
    have hh : a*x ≡ a*y [MOD p] := e
    exact (hh.cancel_left_of_coprime hc).eq_of_lt_of_lt (mem_range.mp hx) (mem_range.mp hy)
  have himg : (range p).image f = range p := by
    apply eq_of_subset_of_card_le
    · intro u hu
      obtain ⟨x,_,rfl⟩ := mem_image.mp hu
      exact mem_range.mpr (Nat.mod_lt _ hp)
    · rw [card_image_of_injOn hinj]
  have hupper : (range p).filter (fun x => p≤2*x) = Ico ((p+1)/2) p := by
    ext x
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [Nat.count_eq_card_filter_range]
  calc
    _ = (((range p).filter (fun x => p≤2*(f x))).image f).card :=
      (card_image_of_injOn (hinj.mono (fun _ hx => (mem_filter.mp hx).1))).symm
    _ = ((range p).filter (fun x => p≤2*x)).card := by
      rw [← filter_image (s:=range p) (f:=f) (p:=fun x => p≤2*x), himg]
    _ = p/2 := by rw [hupper, Nat.card_Ico]; omega

/-- Any interval consisting of `b` complete periods has a fixed number of hits. -/
theorem residue_count {a p : ℕ} (hp : 0<p) (hc : p.Coprime a) (n b : ℕ) :
    ((Ico n (n+b*p)).filter (fun x => p≤2*((a*x)%p))).card = b*(p/2) := by
  let P := fun x : ℕ => p≤2*((a*x)%p)
  have hper : Function.Periodic P p := by
    intro x
    simp [P, Nat.mul_add]
  have hblock (u : ℕ) : ((Ico u (u+p)).filter P).card = p/2 :=
    (Nat.filter_Ico_card_eq_of_periodic u p P hper).trans (one_block hp hc)
  change ((Ico n (n+b*p)).filter P).card = _
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, ← Ico_union_Ico_eq_Ico (Nat.le_add_right n (b*p))
      (Nat.le_add_right (n+b*p) p), filter_union, card_union_of_disjoint, ih, hblock, Nat.succ_mul]
    exact (Ico_disjoint_Ico_consecutive _ _ _).mono (filter_subset _ _) (filter_subset _ _)

/-- Exact count for all integer candidates, with `p` prime. -/
theorem candidate_count {a p i : ℕ} (ha : 0<a) (hprime : p.Prime) (hp : 4*a^2<p)
    (hi : 2*i<p) : ((Ico (a*p) (2*(a*p))).filter
      (fun q => Hit p (i+a*p*q) ∧ Hit q (i+a*p*q))).card = a*((p-1)/2) := by
  have ha' : a<p := by nlinarith only [hp,Nat.le_mul_self a]
  have hcop := hprime.coprime_iff_not_dvd.mpr (fun hd => (Nat.le_of_dvd ha hd).not_gt ha')
  have heq := filter_congr (fun _ hq => candidate_iff ha hp hi hq)
  rw [heq, two_mul, residue_count hprime.pos hcop]
  have hmod := hprime.eq_two_or_odd.resolve_left (by nlinarith only [hp, Nat.one_le_pow 2 a ha])
  congr 1
  omega

end Erdos396Bands
