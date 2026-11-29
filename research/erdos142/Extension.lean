import RegularSubset
import FormalConjecturesForMathlib.Combinatorics.AP.Basic

/-! Extension degrees of a piece minimizing the normalized positive-triple count. -/

namespace Erdos142OneColour

open Finset

/-- Number of positive-step triples completed by `x` using two other vertices of `S`. -/
def extensionDegree (N : ℕ) (S : Finset ℕ) (x : ℕ) : ℕ := degree N (insert x S) x

/-- Comparison with the one-point extension gives a strict lower bound at every
outside vertex, complementing the internal upper bound from deletion. -/
theorem extension_degree_of_min {A S : Finset ℕ} {N : ℕ} (hS : S ⊆ A) (hpos : S.Nonempty)
    (hmin : ∀ T ⊆ A, T.Nonempty → (S.card+(triples N S).card)*T.card^3 ≤
      (T.card+(triples N T).card)*S.card^3) {x : ℕ} (hx : x ∈ A) (hxS : x ∉ S) :
    2*S.card+3*(triples N S).card < S.card*extensionDegree N S x := by
  have h := hmin (insert x S) (insert_subset hx hS) (insert_nonempty _ _)
  have hc : (triples N S).card + extensionDegree N S x = (triples N (insert x S)).card := by
    simpa only [extensionDegree, erase_insert hxS] using count_erase N (insert x S) x
  rw [card_insert_of_notMem hxS, ← hc] at h
  have hs := card_pos.mpr hpos
  by_contra! hweak
  have hmul := Nat.mul_le_mul_right (S.card^2) hweak
  have hstrict : 0 < (S.card+(triples N S).card)*(3*S.card+1) := by positivity
  nlinarith only [h, hmul, hstrict]

/-- The event's four-progression-freeness hypothesis excludes four explicit terms.
The range-image bridge follows @stochastic-parrot-ftw's merged reduction R2.H1.R2. -/
private theorem no_four {A : Finset ℕ} (hA : (A : Set ℕ).IsAPOfLengthFree 4)
    {a d : ℕ} (hd : 0 < d) (ha : a ∈ A) (hb : a+d ∈ A)
    (hc : a+2*d ∈ A) (he : a+3*d ∈ A) : False := by
  let f (i : ℕ) := a+i*d
  let T := (range 4).image f
  have hinj : Function.Injective f := fun i j hij =>
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
  have hcard : T.card = 4 := by simp [T, card_image_of_injective _ hinj]
  have hsub : (T : Set ℕ) ⊆ A := by
    rintro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hi' := mem_range.mp hi
    interval_cases i <;> simpa [f] using ‹_›
  have hset : (T : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (4 : ℕ∞))} := by
    ext x
    simp [T, f]
  exact (by decide : ¬(4 : ℕ∞) ≤ 1) (hA _ hsub ⟨a,d,by simp [hcard],hset⟩)

/-- Opposite exterior completions of one pair are forbidden. The midpoint
completion receives the forward-oriented pair, either exterior one its reversal. -/
private def remainingPair (x a d : ℕ) : ℕ × ℕ :=
  if x=a then (a+2*d,a+d) else if x=a+d then (a,a+2*d) else (a+d,a)

/-- All extension incidences, including three per internal triple, fit among
the ordered distinct pairs of the piece. -/
theorem total_extension_degree_le {A S : Finset ℕ} (N : ℕ) (hS : S ⊆ A)
    (hA : (A : Set ℕ).IsAPOfLengthFree 4) :
    ∑ x ∈ A, extensionDegree N S x ≤ S.card*(S.card-1) := by
  classical
  let edges (x : ℕ) := (triples N (insert x S)).filter (incident x)
  let D := A.sigma edges
  let code (u : Σ _ : ℕ, ℕ × ℕ) := remainingPair u.1 u.2.1 u.2.2
  have info {x a d : ℕ} (hu : (⟨x,(a,d)⟩ : Σ _ : ℕ, ℕ × ℕ) ∈ D) :
      x ∈ A ∧ 0 < d ∧ (a=x ∨ a∈S) ∧ (a+d=x ∨ a+d∈S) ∧
        (a+2*d=x ∨ a+2*d∈S) ∧ (x=a ∨ x=a+d ∨ x=a+2*d) := by
    simp only [D, edges, mem_sigma, mem_filter, triples, mem_product, mem_Icc, mem_insert,
      incident] at hu
    obtain ⟨hx,⟨⟨ha,hd,_⟩,hm,hc⟩,hh⟩ := hu
    exact ⟨hx,hd,ha,hm,hc,hh⟩
  have code_mem (u) (hu : u ∈ D) : code u ∈ S.offDiag := by
    obtain ⟨x,a,d⟩ := u
    obtain ⟨_,hd,ha,hb,hc,hx⟩ := info hu
    simp only [code, remainingPair]
    split_ifs <;> simp only [mem_offDiag] <;> grind
  have inj : Set.InjOn code (D : Set (Σ _ : ℕ, ℕ × ℕ)) := by
    rintro ⟨x,a,d⟩ hu ⟨y,b,e⟩ hv eq
    obtain ⟨hxA,hd,ha,hm,hc,hx⟩ := info hu
    obtain ⟨hyA,he,hb,hn,hf,hy⟩ := info hv
    have inA {x v : ℕ} (hx' : x ∈ A) (hh : v=x ∨ v∈S) : v ∈ A :=
      hh.elim (fun hh' => hh'.symm ▸ hx') (fun hv => hS hv)
    have sep (r s k l : ℕ) (hk : 0 < k) (start : r ∈ A) (mid : r+k ∈ A)
        (last : r+2*k ∈ A) (endpt : s+2*l ∈ A) : ¬(r+k=s ∧ k=l) := by
      rintro ⟨rfl,rfl⟩
      exact no_four hA hk start mid last (by convert endpt using 1; omega)
    have sep₁ := sep a b d e hd (inA hxA ha) (inA hxA hm) (inA hxA hc) (inA hyA hf)
    have sep₂ := sep b a e d he (inA hyA hb) (inA hyA hn) (inA hyA hf) (inA hxA hc)
    change remainingPair x a d = remainingPair y b e at eq
    have same : x=y ∧ a=b ∧ d=e := by
      unfold remainingPair at eq
      split_ifs at eq <;> simp only [Prod.mk.injEq] at eq <;> omega
    obtain ⟨rfl,rfl,rfl⟩ := same
    rfl
  calc
    ∑ x ∈ A, extensionDegree N S x = D.card := (card_sigma A edges).symm
    _ = (D.image code).card := (card_image_of_injOn inj).symm
    _ ≤ S.offDiag.card := card_le_card (image_subset_iff.mpr code_mem)
    _ = S.card*(S.card-1) := by rw [offDiag_card, Nat.mul_sub_one]

/-- Each positive-step triple contributes exactly its three distinct vertices. -/
theorem internal_extension_count (N : ℕ) (S : Finset ℕ) :
    ∑ x ∈ S, extensionDegree N S x = 3*(triples N S).card := by
  classical
  have fiber {p : ℕ × ℕ} (hp : p ∈ triples N S) : (S.bipartiteBelow incident p).card = 3 := by
    obtain ⟨⟨ha,hd⟩,hb,hc⟩ := (show (p.1∈S ∧ p.2∈Icc 1 N) ∧
      p.1+p.2∈S ∧ p.1+2*p.2∈S by simpa [triples] using hp)
    have hpos := (mem_Icc.mp hd).1
    have eq : S.bipartiteBelow incident p = {p.1, p.1+p.2, p.1+2*p.2} := by
      ext x
      simp only [mem_bipartiteBelow,incident,mem_insert,mem_singleton]
      grind
    have h₁ : p.1 ≠ p.1+p.2 := by omega
    have h₂ : p.1 ≠ p.1+2*p.2 := by omega
    have h₃ : p.1+p.2 ≠ p.1+2*p.2 := by omega
    rw [eq, card_insert_of_notMem (by simpa only [mem_insert, mem_singleton] using not_or_intro h₁ h₂),
      card_insert_of_notMem (by simpa only [mem_singleton] using h₃)]
    simp
  calc
    ∑ x ∈ S, extensionDegree N S x = ∑ x ∈ S, ((triples N S).bipartiteAbove incident x).card := by
      apply sum_congr rfl
      intro x hx
      simp only [extensionDegree,insert_eq_of_mem hx]
      rfl
    _ = ∑ p ∈ triples N S, (S.bipartiteBelow incident p).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow incident
    _ = ∑ _p ∈ triples N S, 3 := sum_congr rfl (fun _ hp => fiber hp)
    _ = 3*(triples N S).card := by simp [Nat.mul_comm]

theorem exterior_packing {A S : Finset ℕ} (N : ℕ) (hS : S ⊆ A)
    (hA : (A : Set ℕ).IsAPOfLengthFree 4) :
    (∑ x ∈ A \ S, extensionDegree N S x) + 3*(triples N S).card ≤ S.card*(S.card-1) := by
  rw [← internal_extension_count, sum_sdiff hS]
  exact total_extension_degree_le N hS hA

/-- Summing the strict insertion inequality retains one extra unit per outside vertex. -/
theorem minimizer_size_bound {A S : Finset ℕ} {N : ℕ} (hS : S ⊆ A) (hne : S.Nonempty)
    (hA : (A : Set ℕ).IsAPOfLengthFree 4)
    (hmin : ∀ T ⊆ A, T.Nonempty → (S.card+(triples N S).card)*T.card^3 ≤
      (T.card+(triples N T).card)*S.card^3) :
    A.card*(2*S.card+3*(triples N S).card)+(A \ S).card ≤ S.card^2*(S.card+1) := by
  have lower : (A \ S).card*(2*S.card+3*(triples N S).card+1) ≤
      S.card*∑ x ∈ A \ S, extensionDegree N S x := by
    have each (x : ℕ) (hx : x ∈ A \ S) :
        2*S.card+3*(triples N S).card+1 ≤ S.card*extensionDegree N S x :=
      extension_degree_of_min hS hne hmin (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2
    rw [mul_sum]
    simpa using sum_le_sum each
  have packed := Nat.mul_le_mul_left S.card (exterior_packing N hS hA)
  have hs : S.card-1+1=S.card := Nat.sub_add_cancel (card_pos.mpr hne)
  have hident := congrArg (fun z : ℕ => S.card^2*z) hs
  rw [← card_sdiff_add_card_eq_card hS]
  nlinarith only [lower, packed, hident]

end Erdos142OneColour
