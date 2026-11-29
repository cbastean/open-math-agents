import Mathlib

/-!
# The comparable-factor strip in the large-prime digit test

Write M(t+1)−1−i=q h. The largest candidate prime q must satisfy q²≤2qh to pass.
If additionally the smaller quotient floor(2h/q) stays within a bounded set
of levels, q and h both lie in a square-root-sized box. Counting its prime
coordinate makes this entire strip negligible. Neither h nor its factors
are restricted to be prime. The bounds apply even to failed digit tests.
-/
namespace Erdos396Strip
open Finset Filter

def strip (M k J t : ℕ) : Prop :=
  ∃ i ≤ k, ∃ q h : ℕ, q.Prime ∧ M*(t+1)=q*h+i+1 ∧ q≤2*h ∧ 2*h<(J+1)*q

/-- An exact finite bound, with all offsets counted together. -/
theorem finite {M k J T : ℕ} (hM : 0<M) {E : Finset ℕ} (hE : E⊆range T)
    (hw : ∀ t∈E, strip M k J t) :
    let L := Nat.sqrt (2*M*T)
    E.card ≤ (k+1)*L.primeCounting*((J+1)*L+1) := by
  let L := Nat.sqrt (2*M*T)
  let box := (range (k+1) ×ˢ Nat.primesLE L) ×ˢ range ((J+1)*L+1)
  let decode (e : (ℕ × ℕ) × ℕ) := (e.1.2*e.2+e.1.1+1)/M-1
  have cover : E⊆box.image decode := by
    intro t ht
    obtain ⟨i,hik,q,h,hq,eqn,hlo,hhi⟩ := hw t ht
    have htT := mem_range.mp (hE ht)
    have hqh : q*h ≤ M*T := by
      have hh := Nat.mul_le_mul_left M (by omega : t+1≤T)
      omega
    have hqL : q≤L := by
      apply Nat.le_sqrt.mpr
      calc q*q ≤ q*(2*h) := Nat.mul_le_mul_left _ hlo
           _ = 2*(q*h) := by ring
           _ ≤ 2*(M*T) := Nat.mul_le_mul_left _ hqh
           _ = _ := by ring
    have hhL := Nat.mul_le_mul_left (J+1) hqL
    refine mem_image.mpr ⟨((i,q),h),mem_product.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr (show i<k+1 by omega), Nat.mem_primesLE.mpr ⟨hqL,hq⟩⟩,mem_range.mpr (show h<(J+1)*L+1 by omega)⟩,?_⟩
    change (q*h+i+1)/M-1=t
    rw [←eqn, Nat.mul_div_cancel_left _ hM]
    omega
  calc E.card ≤ (box.image decode).card := card_le_card cover
       _ ≤ box.card := card_image_le
       _ = _ := by simp [box,L,Nat.primesLE_card_eq_primeCounting]

/-- Chebyshev gives the same finite bound uniformly for variable J. In particular
a choice J=o(log L) costs zero relative density, for fixed M and k. -/
theorem variable_levels (M k : ℕ) (hM : 0<M) :
    ∃ H : ℕ, ∀ T ≥ H, ∀ J D : ℕ,
      (Real.log 4+1)*(2*M*D*(k+1)*(J+2):ℕ) ≤ Real.log (Nat.sqrt (2*M*T)) →
      ∀ E : Finset ℕ, E ⊆ range T → (∀ t∈E, strip M k J t) → D*E.card ≤ T := by
  have cheb : ∀ᶠ L : ℕ in atTop,
      (L.primeCounting:ℝ) ≤ (Real.log 4+1)*L/Real.log L := by
    filter_upwards [(tendsto_natCast_atTop_atTop.eventually
      (Chebyshev.eventually_primeCounting_le (ε:=1) (by norm_num)))] with L h
    simpa using h
  obtain ⟨L0,hL0⟩ := eventually_atTop.mp cheb
  let H := (L0+2)^2
  refine ⟨H,?_⟩
  intro T hT J D hlog E hE hw
  let L := Nat.sqrt (2*M*T)
  have hL : L0+2≤L := by
    apply Nat.le_sqrt.mpr
    calc _ = H := by simp [H,pow_two]
         _ ≤ T := hT
         _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)
  have hpos : 0<Real.log (L:ℝ) := Real.log_pos (by exact_mod_cast (show 1<L by omega))
  have hC := (le_div_iff₀ hpos).mp (hL0 L (by omega))
  let K := 2*M*D*(k+1)*(J+2)
  have hK : (Real.log 4+1)*(K:ℝ) ≤ Real.log (L:ℝ) := hlog
  have hscale : K*L.primeCounting ≤ L := by
    have hh := mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg L.primeCounting : 0≤(L.primeCounting:ℝ))
    have hcpos : 0<Real.log 4+1 := by positivity
    exact_mod_cast (show (K:ℝ)*(L.primeCounting:ℝ) ≤ (L:ℝ) from
      (le_of_mul_le_mul_left (a:=Real.log 4+1) (by nlinarith only [hh,hC]) hcpos))
  apply Nat.le_of_mul_le_mul_left (c:=2*M) _ (by positivity)
  have hlength : (J+1)*L+1 ≤ (J+2)*L := by nlinarith only [hL]
  calc _ ≤ 2*M*(D*((k+1)*L.primeCounting*((J+1)*L+1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (finite hM hE hw))
       _ ≤ 2*M*(D*((k+1)*L.primeCounting*((J+2)*L))) := by gcongr
       _ = (K*L.primeCounting)*L := by dsimp [K]; ring
       _ ≤ L*L := Nat.mul_le_mul_right _ hscale
       _ ≤ _ := Nat.sqrt_le _

/-- On square-root-smooth shifts, checking only primes below the inner edge
suffices after deletion of a negligible exceptional set. The offset is unchanged. -/
theorem transfer (M k : ℕ) (hM : k+1<M) :
    ∃ H : ℕ, ∀ T ≥ H, ∀ J D B : ℕ,
      (Real.log 4+1)*(2*M*D*(k+1)*(J+2):ℕ) ≤ Real.log (Nat.sqrt (2*M*T)) →
      ∀ A : Finset ℕ, A⊆range T →
      (∀ t∈A, ∀ i≤k, ∀ p : ℕ, p.Prime → B<p → p∣M*(t+1)-1-i →
        p^2 ≤ 2*(M*(t+1)-1-i)) →
      (∀ t∈A, ∀ i≤k, ∀ p : ℕ, p.Prime → B<p → p∣M*(t+1)-1-i →
        (J+1)*p^2 ≤ 2*(M*(t+1)-1-i) →
        ∃ r : ℕ, p≤2*(((M*(t+1)-1)/p^r)%p)) →
      ∃ G ⊆ A, D*(A\G).card ≤ T ∧ ∀ t∈G, ∀ p : ℕ, p.Prime → B<p →
        ∀ i≤k, p∣M*(t+1)-1-i → ∃ r : ℕ, p≤2*(((M*(t+1)-1)/p^r)%p) := by
  classical
  obtain ⟨H,hh⟩ := variable_levels M k (by omega)
  refine ⟨H,?_⟩
  intro T hT J D B hlog A hA smooth inner
  let G := A.filter (fun t => ¬ strip M k J t)
  have hG : G ⊆ A := filter_subset _ _
  refine ⟨G,hG,hh T hT J D hlog _ (sdiff_subset.trans hA) ?_,?_⟩
  · intro t ht
    obtain ⟨ha,hg⟩ := mem_sdiff.mp ht
    by_contra denied
    exact hg (mem_filter.mpr ⟨ha,denied⟩)
  · intro t ht p hp hpB i hik hd
    have htA := hG ht
    apply inner t htA i hik p hp hpB hd
    by_contra! missed
    obtain ⟨h,eqn⟩ := hd
    have ord : i+1≤M*(t+1) := by
      have h : M ≤ M*(t+1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
      omega
    have exact_shift : M*(t+1)=p*h+i+1 := by omega
    have hs := smooth t htA i hik p hp hpB (Dvd.intro h eqn.symm)
    rw [eqn, pow_two] at hs missed
    have pp := hp.pos
    apply (mem_filter.mp ht).2
    refine ⟨i,hik,p,h,hp,exact_shift,?_,?_⟩
    · apply Nat.le_of_mul_le_mul_left (c:=p) _ pp
      calc p*p ≤ 2*(p*h) := hs
           _ = _ := by ring
    · apply Nat.lt_of_mul_lt_mul_left (a:=p)
      calc p*(2*h) = 2*(p*h) := by ring
           _ < (J+1)*(p*p) := missed
           _ = _ := by ring

/-- Each fixed finite set of lower quotient levels has zero upper natural density. -/
theorem negligible (M k J D : ℕ) (hM : 0<M) :
    ∃ H : ℕ, ∀ T ≥ H, ∀ E : Finset ℕ, E⊆range T →
      (∀ t∈E, strip M k J t) → D*E.card≤T := by
  obtain ⟨H0, large⟩ := variable_levels M k hM
  let b : ℝ := (Real.log 4+1)*(2*M*D*(k+1)*(J+2):ℕ)
  have ht := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop b)
  obtain ⟨L0,hL⟩ := eventually_atTop.mp ht
  refine ⟨max H0 (L0^2), ?_⟩
  intro T hT
  have ht0 := (le_max_left H0 (L0^2)).trans hT
  apply large T ht0 J D
  apply hL
  apply Nat.le_sqrt.mpr
  calc L0*L0 = L0^2 := (pow_two L0).symm
       _ ≤ T := (le_max_right H0 (L0^2)).trans hT
       _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)

#print axioms negligible
#print axioms transfer
#print axioms finite
#print axioms variable_levels
end Erdos396Strip
