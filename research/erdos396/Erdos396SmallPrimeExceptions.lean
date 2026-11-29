import Mathlib

/-! A Lean formalization of the small-prime digit estimate in @Pixelstorm44's
moving-cutoff reduction for Erdős 396, proposed in lefttosolve2/open-math-agents#76328.
The proof counts digit strings with integer weights and works with the explicit cutoff T ≥ 2.
The separate simultaneous lower bound for large primes remains open. -/
-- Formalization: @cbastean

/- An integer exponential-moment bound for base-p digit strings. -/
namespace DigitEstimate396
open Nat Finset

def high (p j n : ℕ) := ((range j).filter fun d => p ≤ 2*((n/p^d)%p)).card
def weight (p j n : ℕ) := 2^(j-high p j n)

theorem high_le (p j n : ℕ) : high p j n ≤ j := by
  simpa only [high,card_range] using (card_filter_le (s:=range j) (p:=fun d => p≤2*((n/p^d)%p)))

theorem high_next {p r : ℕ} (pr : 0 < p) (hr : r<p) (j q : ℕ) :
    high p (j+1) (q*p+r) = high p j q + (if p≤2*r then 1 else 0) := by
  have divq : (q*p+r)/p=q := by rw [Nat.mul_comm q p,Nat.mul_add_div pr,Nat.div_eq_of_lt hr,add_zero]
  have modr : (q*p+r)%p=r := by simp [Nat.mod_eq_of_lt hr]
  simp only [high,Finset.card_filter]
  rw [sum_range_succ']
  simp only [pow_zero,Nat.div_one,modr]
  congr 1
  apply sum_congr rfl
  intro d _
  rw [_root_.pow_succ',←Nat.div_div_eq_div_mul,divq]

theorem weight_next {p r : ℕ} (pr : 0 < p) (hr : r<p) (j q : ℕ) :
    weight p (j+1) (q*p+r) = weight p j q * (if p≤2*r then 1 else 2) := by
  rw [weight,high_next pr hr,weight]
  have h := high_le p j q
  by_cases c : p≤2*r
  · simp [c]
  · simp only [c,if_false,add_zero]
    rw [show j+1-high p j q=(j-high p j q)+1 by omega,pow_succ]

theorem range_blocks (b p : ℕ) (f : ℕ → ℕ) :
    ∑ n∈range (b*p), f n = ∑ q∈range b, ∑ r∈range p, f (q*p+r) := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

theorem digit_total (p : ℕ) (h : 2 ≤ p) :
    3 * (∑ r∈range p, (if p≤2*r then 1 else 2 : ℕ)) ≤ 5*p := by
  have digit (r : ℕ) : (if p≤2*r then 1 else 2 : ℕ) = 1 + (if 2*r<p then 1 else 0) := by split_ifs <;> omega
  have subset : (range p).filter (fun r => 2*r<p) ⊆ range ((p+1)/2) := by
    intro r hr
    exact mem_range.mpr (by have := (mem_filter.mp hr).2; omega)
  have bound := card_le_card subset
  rw [card_range] at bound
  simp only [digit,sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one,←Finset.card_filter]
  omega

theorem moment {p : ℕ} (hp : 2≤p) (j : ℕ) :
    3^j * (∑ n∈range (p^j), weight p j n) ≤ (5*p)^j := by
  induction j with
  | zero => simp [weight,high]
  | succ j ih =>
    rw [pow_succ p,range_blocks]
    have factor : (∑ q∈range (p^j), ∑ r∈range p, weight p (j+1) (q*p+r)) =
        (∑ q∈range (p^j), weight p j q) * (∑ r∈range p, (if p≤2*r then 1 else 2 : ℕ)) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro q _
      rw [mul_sum]
      exact sum_congr rfl (fun r rm => weight_next (by omega) (mem_range.mp rm) j q)
    rw [factor,pow_succ,pow_succ]
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul ih (digit_total p hp)

end DigitEstimate396

/- Count the integers with few large digits in a full period and in every initial interval. -/
namespace DigitEstimate396
open Nat Finset

theorem high_period (p j a r : ℕ) (hp : 0 < p) :
    high p j (a*p^j+r)=high p j r := by
  unfold high
  congr 1
  apply filter_congr
  intro d dm
  have dl := mem_range.mp dm
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show d+1≤j from dl)
  have prod : a*p^j=p^d*(p*(a*p^v)) := by rw [hv,pow_add,pow_succ]; ring
  rw [prod,Nat.mul_add_div (Nat.pow_pos hp),Nat.mul_add_mod_self_left]

theorem period_tail {p : ℕ} (hp : 2≤p) (t : ℕ) :
    2^(3*t) * ((range (p^(128*t))).filter fun r => high p (128*t) r < 3*t).card ≤ p^(128*t) := by
  let s := (range (p^(128*t))).filter fun r => high p (128*t) r < 3*t
  have cost : s.card * 2^(125*t) ≤ ∑ r∈range (p^(128*t)), weight p (128*t) r := by
    calc
      _ = ∑ _ ∈ s, 2^(125*t) := by simp
      _ ≤ ∑ r∈s, weight p (128*t) r := by
        apply sum_le_sum
        intro r hr
        exact Nat.pow_le_pow_right (by decide) (by have := (mem_filter.mp hr).2; omega)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  have m := (Nat.mul_le_mul_left (3^(128*t)) cost).trans (moment hp (128*t))
  have coef : 2^(3*t)*5^(128*t) ≤ 3^(128*t)*2^(125*t) := by
    simp only [pow_mul,←mul_pow]
    exact Nat.pow_le_pow_left (by decide +kernel) _
  change 2^(3*t)*s.card ≤ p^(128*t)
  refine Nat.le_of_mul_le_mul_right (c:=5^(128*t)) ?_ (by positivity)
  calc
    2^(3*t)*s.card*5^(128*t) = s.card*(2^(3*t)*5^(128*t)) := by ring
    _ ≤ s.card*(3^(128*t)*2^(125*t)) := Nat.mul_le_mul_left _ coef
    _ = 3^(128*t)*(s.card*2^(125*t)) := by ring
    _ ≤ _ := by simpa only [mul_pow,mul_comm] using m

theorem prefix_tail {p : ℕ} (hp : 2≤p) (t X : ℕ) (size : p^(128*t) ≤ X) :
    2^(3*t) * ((range (X+1)).filter fun r => high p (128*t) r < 3*t).card ≤ 2*X := by
  let z := p^(128*t)
  let b := X/z+1
  have pos : 0 < z := Nat.pow_pos (by omega)
  have hi : X < b*z := by
    have h := Nat.div_add_mod X z
    have hl := Nat.mod_lt X pos
    dsimp only [b]
    rw [Nat.add_mul,one_mul,Nat.mul_comm (X/z) z]
    omega
  have blocks : ((range (b*z)).filter fun r => high p (128*t) r<3*t).card =
      b*((range z).filter fun r => high p (128*t) r<3*t).card := by
    rw [card_filter,range_blocks,card_filter]
    calc
      _ = ∑ _q∈range b, ∑ r∈range z, (if high p (128*t) r<3*t then 1 else 0) := by
        apply sum_congr rfl
        intro q _
        apply sum_congr rfl
        intro r _
        rw [show high p (128*t) (q*z+r)=high p (128*t) r from high_period _ _ q r (by omega)]
      _ = _ := by simp
  have sub := card_le_card (filter_subset_filter (p:=fun r => high p (128*t) r < 3*t)
    (range_mono (show X+1≤b*z from hi)))
  rw [blocks] at sub
  have per := period_tail hp t
  have upto : b*z ≤ 2*X := by
    have l := Nat.div_mul_le_self X z
    change z≤X at size
    dsimp only [b]
    rw [Nat.add_mul,one_mul]
    omega
  calc
    _ ≤ 2^(3*t)*(b*((range z).filter fun r => high p (128*t) r<3*t).card) := Nat.mul_le_mul_left _ sub
    _ = b*(2^(3*t)*((range z).filter fun r => high p (128*t) r<3*t).card) := by ring
    _ ≤ b*z := Nat.mul_le_mul_left b per
    _ ≤ _ := upto

end DigitEstimate396

/- A single exceptional set for high prime powers and strings with few large digits. -/
namespace DigitEstimate396
open Finset Nat

def multiples (X z : ℕ) : Finset ℕ :=
  (Icc 1 (X/z)).image (fun r => r*z)

theorem multiples_bound {X z : ℕ} : z*(multiples X z).card ≤ X := by
  have h : (multiples X z).card ≤ X/z := by
    simpa [multiples,Nat.card_Icc] using
      (Finset.card_image_le (s:=Icc 1 (X/z)) (f:=fun r => r*z))
  simpa only [mul_comm z] using
    (Nat.mul_le_mul_left z h).trans (show z*(X/z) ≤ X by simpa [mul_comm] using Nat.div_mul_le_self X z)

theorem mem_multiples {m X z : ℕ} (hm : 0 < m) (mx : m ≤ X) (hz : 0 < z) (h : z ∣ m) :
    m ∈ multiples X z := by
  obtain ⟨r,hr⟩ := h
  apply mem_image.mpr
  refine ⟨r,mem_Icc.mpr ⟨?_,(Nat.le_div_iff_mul_le hz).mpr (by simpa [hr,mul_comm] using mx)⟩,?_⟩
  · by_contra! hzero
    have : r=0 := by omega
    simp [hr,this] at hm
  · simpa [mul_comm] using hr.symm

theorem small_prime_exceptions :
    ∀ w : ℕ, 0 < w → ∃ B : ℕ, ∀ T ≥ B,
      let X := 2 ^ (128 * w * T^2)
      let P := 2 ^ T
      ∃ b : Finset ℕ, P*b.card ≤ X ∧ ∀ m : ℕ, 0 < m → m ≤ X →
        ∀ p : ℕ, p.Prime → p ≤ P →
          (p^(3*T) ∣ m ∨ ((range (128*w*T)).filter
            fun d => p ≤ 2*((m / p^d) % p)).card < (3*T)*w) → m ∈ b := by
  intro w hw
  refine ⟨2,?_⟩
  intro T hT
  let t := w*T
  let P := 2^T
  let X := 2^(128*w*T^2)
  let D := 2^(3*T)
  let digits := fun p => (range (X+1)).filter (fun r => high p (128*t) r < 3*t)
  let C := fun p => digits p ∪ multiples X (p^(3*T))
  let S := Icc 2 P
  let b := S.biUnion C
  have p4 : 4≤P := Nat.pow_le_pow_right (n:=2) (by decide) hT
  have scale : D=P*P*P := by dsimp [D,P]; rw [mul_comm 3,pow_mul]; ring
  have cutoff : P^(128*t)=X := by dsimp [X,P,t]; rw [←pow_mul]; congr 1; ring
  have per (p : ℕ) (hm : p ∈ S) : D*(C p).card ≤ 3*X := by
    obtain ⟨hp,hP⟩ := mem_Icc.mp hm
    have size : p^(128*t)≤X := cutoff ▸ Nat.pow_le_pow_left hP _
    have Tt : T ≤ t := by simpa only [one_mul] using Nat.mul_le_mul_right T (show 1≤w from hw)
    have d1 : D*(digits p).card ≤ 2*X :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (n:=2) (by decide) (Nat.mul_le_mul_left 3 Tt))).trans
        (prefix_tail hp t X size)
    have d2 : D*(multiples X (p^(3*T))).card ≤ X :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp (3*T))).trans multiples_bound
    have h := Nat.mul_le_mul_left D (card_union_le (digits p) (multiples X (p^(3*T))))
    rw [Nat.mul_add] at h
    exact h.trans (by omega)
  refine ⟨b,?_,?_⟩
  · have bound : D*b.card ≤ P*(3*X) := calc
        _ ≤ D*(∑ p ∈ S, (C p).card) := Nat.mul_le_mul_left D card_biUnion_le
        _ = ∑ p ∈ S, D*(C p).card := mul_sum ..
        _ ≤ ∑ _p ∈ S, 3*X := sum_le_sum per
        _ = S.card*(3*X) := by simp
        _ ≤ P*(3*X) := Nat.mul_le_mul_right _ (by dsimp [S]; rw [Nat.card_Icc]; omega)
    refine Nat.le_of_mul_le_mul_right (c:=P*P) ?_ (by positivity)
    calc
      _ = D*b.card := by rw [scale]; ring
      _ ≤ P*(3*X) := bound
      _ ≤ X*(P*P) := by nlinarith [Nat.mul_le_mul_right (P*X) (show 3≤P by omega)]
  · intro m hm mx p prime hP hf
    apply mem_biUnion.mpr
    refine ⟨p,mem_Icc.mpr ⟨prime.two_le,hP⟩,?_⟩
    rcases hf with he | hd
    · exact mem_union_right _ (mem_multiples hm mx (Nat.pow_pos prime.pos) he)
    · apply mem_union_left
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (by omega),?_⟩
      simpa only [high,t,mul_assoc,mul_comm T w] using hd

end DigitEstimate396

#print axioms DigitEstimate396.small_prime_exceptions
