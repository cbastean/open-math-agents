import Mathlib

/-! A finite form of Albert (@archodev)'s ternary interval sampler from PR #51046.
The prime is chosen larger than the original interval when the sampler is applied.
The lower density and ordered-progression bounds are uniform in that prime. -/

namespace Erdos142DigitSampler
open Finset

/-- Integers with at most `k` ternary digits, all zero or one. -/
def digits : ℕ → Finset ℕ
  | 0 => {0}
  | k+1 => (digits k).image (fun a => 3*a) ∪ (digits k).image (fun a => 3*a+1)

private theorem split_digits {k x : ℕ} (hx : x ∈ digits (k+1)) :
    ∃ a ∈ digits k, x=3*a ∨ x=3*a+1 := by
  rcases mem_union.mp hx with hx | hx
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact ⟨a,ha,Or.inl rfl⟩
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact ⟨a,ha,Or.inr rfl⟩

theorem card_digits (k : ℕ) : (digits k).card = 2^k := by
  induction k with
  | zero => simp [digits]
  | succ k ih =>
    have h0 : Function.Injective (fun a : ℕ => 3*a) := by intro a b h; change 3*a=3*b at h; omega
    have h1 : Function.Injective (fun a : ℕ => 3*a+1) := by intro a b h; change 3*a+1=3*b+1 at h; omega
    have disj : Disjoint ((digits k).image (fun a => 3*a)) ((digits k).image (fun a => 3*a+1)) := by
      refine disjoint_left.mpr fun x hx hy => ?_
      obtain ⟨a,_,rfl⟩ := mem_image.mp hx
      obtain ⟨b,_,hb⟩ := mem_image.mp hy
      omega
    rw [digits,card_union_of_disjoint disj,card_image_of_injective _ h0,card_image_of_injective _ h1,ih,pow_succ]
    omega

theorem digits_bound {k x : ℕ} (hx : x ∈ digits k) : 2*x < 3^k := by
  induction k generalizing x with
  | zero => simp [digits] at hx; omega
  | succ k ih =>
    obtain ⟨a,ha,hh⟩ := split_digits hx
    have := ih ha
    rw [pow_succ]
    omega

theorem digits_free {k a b c : ℕ} (ha : a ∈ digits k) (hb : b ∈ digits k)
    (hc : c ∈ digits k) (h : a+c=2*b) : a=b := by
  induction k generalizing a b c with
  | zero => simp only [digits,mem_singleton] at ha hb; omega
  | succ k ih =>
    obtain ⟨a',ha',ea⟩ := split_digits ha
    obtain ⟨b',hb',eb⟩ := split_digits hb
    obtain ⟨c',hc',ec⟩ := split_digits hc
    have han : a'+c'=2*b' := by omega
    have := ih ha' hb' hc' han
    omega

/-- The radix-three set is progression-free even with residues interpreted cyclically. -/
theorem digits_cyclic {k a b c : ℕ} (ha : a ∈ digits k) (hb : b ∈ digits k)
    (hc : c ∈ digits k) (h : a+c ≡ 2*b [MOD 3^k]) : a=b := by
  have ba := digits_bound ha
  have bb := digits_bound hb
  have bc := digits_bound hc
  apply digits_free ha hb hc
  change (a+c) % (3^k) = (2*b) % (3^k) at h
  rwa [Nat.mod_eq_of_lt (by omega : a+c<3^k), Nat.mod_eq_of_lt bb] at h

private def block (L a i : ℕ) := (2*L)*a+i

private theorem block_bound {L a i : ℕ} (h : 2*a < 6561) (hi : i<L) :
    block L a i < 6561*L := by
  have mul := Nat.mul_le_mul_left L (show 2*a+1≤6561 from by omega)
  unfold block
  nlinarith

private theorem block_quot {L a i : ℕ} (hi : i<2*L) : block L a i / (2*L) = a := by
  simp [block, Nat.mul_add_div (by omega : 0<2*L), Nat.div_eq_of_lt hi]

private theorem tags_of_ap {L a b c i j k : ℕ} (hi : i<L) (hj : j<L) (hk : k<L)
    (h : block L a i + block L c k = 2 * block L b j) : a+c=2*b := by
  have h' : block L (a+c) (i+k) = block L (2*b) (2*j) := by
    unfold block at *
    nlinarith
  have hh := congrArg (fun x => x/(2*L)) h'
  simpa only [block_quot (by omega : i+k<2*L), block_quot (by omega : 2*j<2*L)] using hh

private def palette (D : Finset ℕ) (p L : ℕ) : Finset (ZMod p) :=
  (D ×ˢ range L).image (fun t => (block L t.1 t.2 : ZMod p))

private theorem member {D : Finset ℕ} {p L : ℕ} {u : ZMod p} (hu : u ∈ palette D p L) :
    ∃ a ∈ D, ∃ i < L, (block L a i : ZMod p) = u := by
  rw [palette,mem_image] at hu
  obtain ⟨⟨a,i⟩,hm,he⟩ := hu
  rw [mem_product,mem_range] at hm
  exact ⟨a,hm.1,i,hm.2,he⟩

private theorem cast_inj {p a b : ℕ} (ha : a<p) (hb : b<p) (h : (a : ZMod p)=b) : a=b := by
  have hc := (ZMod.natCast_eq_natCast_iff' a b p).mp h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hc

private theorem palette_card {D : Finset ℕ} {p L : ℕ} (bnd : ∀ a∈D, 2*a<6561) (hp : 2*(6561*L)≤p) :
    (palette D p L).card=D.card*L := by
  unfold palette
  rw [card_image_of_injOn,card_product,card_range]
  · rintro ⟨a,i⟩ ha ⟨b,j⟩ hb eq
    simp only [Finset.mem_coe,mem_product,mem_range] at ha hb
    obtain ⟨hDa,hi'⟩ := ha
    obtain ⟨hDb,hj'⟩ := hb
    have lh := block_bound (bnd _ hDa) hi'
    have rh := block_bound (bnd _ hDb) hj'
    have H := cast_inj (by omega : block L a i < p) (by omega : block L b j < p) eq
    have q := congrArg (fun x => x/(2*L)) H
    have ab : a=b := by simpa only [block_quot (by omega : i<2*L),block_quot (by omega : j<2*L)] using q
    subst b
    have ij : i=j := by simpa only [block,Nat.add_left_cancel_iff] using H
    simp [ij]

/-- Ordered starts and steps, including zero differences. -/
def good {p : ℕ} [NeZero p] (F : Finset (ZMod p)) : Finset (ZMod p × ZMod p) :=
  univ.filter (fun w => w.1∈F ∧ w.1+w.2∈F ∧ w.1+2*w.2∈F)

private theorem good_card {D : Finset ℕ} {p L : ℕ} [NeZero p] (bnd : ∀ a∈D, 2*a<6561)
    (free : ∀ a∈D, ∀ b∈D, ∀ c∈D, a+c=2*b → a=b) (hp : 2*(6561*L)≤p) :
    (good (palette D p L)).card≤D.card*L^2 := by
  let H := D ×ˢ (range L ×ˢ range L)
  let f (w : ℕ × ℕ × ℕ) : ZMod p × ZMod p :=
    (block L w.1 w.2.1, (block L w.1 w.2.2 : ZMod p) - block L w.1 w.2.1)
  have subset : good (palette D p L) ⊆ H.image f := by
    rintro ⟨u,h⟩ hw
    rw [good,mem_filter] at hw
    obtain ⟨_,h0,h1,h2⟩ := hw
    obtain ⟨a,ha,i,hi,hui⟩ := member (p:=p) (L:=L) h0
    obtain ⟨b,hb,j,hj,hu1⟩ := member (p:=p) (L:=L) h1
    obtain ⟨c,hc,k,hk,hu2⟩ := member (p:=p) (L:=L) h2
    have bu := block_bound (bnd _ ha) hi
    have bv := block_bound (bnd _ hb) hj
    have bw := block_bound (bnd _ hc) hk
    have Hcast : ((block L a i + block L c k : ℕ) : ZMod p)=((2*block L b j:ℕ):ZMod p) := by
      push_cast
      rw [hui,hu1,hu2]
      ring
    have eq := cast_inj (by omega : block L a i + block L c k < p)
      (by omega : 2*block L b j < p) Hcast
    have hab := free _ ha _ hb _ hc (tags_of_ap hi hj hk eq)
    subst b
    refine mem_image.mpr ⟨⟨a,i,j⟩, mem_product.mpr ⟨ha,mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr hj⟩⟩,?_⟩
    change ((block L a i : ZMod p), (block L a j : ZMod p)-block L a i)=(u,h)
    rw [hui,hu1]
    simp
  calc (good (palette D p L)).card ≤ (H.image f).card := card_le_card subset
    _ ≤ H.card := card_image_le
    _ = D.card*L^2 := by simp [H,pow_two]

/-- Finite sampler at every sufficiently large prime; its density is at least
`256/(4*3^8)` and its triple probability is at most half its cubed density. -/
theorem exists_sampler (p : ℕ) [Fact p.Prime] (hp : 4*3^8<p) :
    ∃ F : Finset (ZMod p), 256*p ≤ 4*3^8*F.card ∧
      2*(good F).card*p ≤ F.card^3 := by
  let L := p/13122
  have hm : 26244<p := hp
  have lower : 2*(6561*L)≤p := by dsimp [L]; omega
  have upper : p≤26244*L := by dsimp [L]; omega
  let D := digits 8
  have bnd : ∀ a∈D, 2*a<6561 := fun _ ha => digits_bound ha
  have free : ∀ a∈D, ∀ b∈D, ∀ c∈D, a+c=2*b → a=b := fun _ ha _ hb _ hc => digits_free ha hb hc
  have hD : D.card=256 := card_digits 8
  refine ⟨palette D p L,?_,?_⟩
  · rw [palette_card bnd lower,hD]
    change 256*p≤26244*(256*L)
    omega
  · rw [palette_card bnd lower,hD]
    have hcount := good_card bnd free lower
    rw [hD] at hcount
    calc 2*(good (palette D p L)).card*p ≤ 2*(256*L^2)*(26244*L) :=
           Nat.mul_le_mul (Nat.mul_le_mul_left _ hcount) upper
      _ ≤ (256*L)^3 := by ring_nf; omega

end Erdos142DigitSampler

namespace AlbertMask

theorem exists_mask {p : ℕ} [Fact p.Prime] (hp : 4*6561<p) :
    ∃ F : Finset (ZMod p), p ≤ 103*F.card ∧
      2*((Finset.univ.filter fun z : ZMod p × ZMod p =>
        z.1∈F ∧ z.1+z.2∈F ∧ z.1+2*z.2∈F).card)*p ≤ F.card^3 := by
  obtain ⟨F,hden,hrare⟩ := Erdos142DigitSampler.exists_sampler p hp
  change 256*p ≤ 26244*F.card at hden
  exact ⟨F,by omega,hrare⟩

end AlbertMask
