import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import Mathlib
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3
import OMAReductions.R_Erdos1052_erdos_1052_R2

/-! A geometric estimate for terminal primes outside a finite box of exponents. -/

namespace SevenForest

private theorem grid_sum (T : Finset (ℕ × ℕ)) :
    (∑ x ∈ T, (1/2 : ℝ)^x.1 * (1/3 : ℝ)^x.2) ≤ 3 := by
  classical
  let I := T.image Prod.fst
  let J := T.image Prod.snd
  have hin : T ⊆ I ×ˢ J := fun x hx => Finset.mem_product.mpr
    ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hx⟩
  have geom (s : Finset ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
      (∑ k ∈ s, t^k) ≤ (1-t)⁻¹ := by
    have h := (summable_geometric_of_lt_one ht0 ht1).sum_le_tsum s (fun _ _ => by positivity)
    rwa [tsum_geometric_of_lt_one ht0 ht1] at h
  calc
    _ ≤ ∑ x ∈ I ×ˢ J, (1/2 : ℝ)^x.1 * (1/3 : ℝ)^x.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hin (fun _ _ _ => by positivity)
    _ = (∑ i ∈ I, (1/2 : ℝ)^i) * (∑ j ∈ J, (1/3 : ℝ)^j) := by
      rw [Finset.sum_product]
      simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_comm
    _ ≤ (1-(1/2 : ℝ))⁻¹ * (1-(1/3 : ℝ))⁻¹ :=
      mul_le_mul (geom I (by norm_num) (by norm_num)) (geom J (by norm_num) (by norm_num))
        (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
    _ = 3 := by norm_num

private theorem rect_sum (F : Finset ℕ) (a b : ℕ) (i j : ℕ → ℕ)
    (h : ∀ p ∈ F, p+1=2^(i p+a)*3^(j p+b)) :
    (∑ p ∈ F, ((p:ℝ)+1)⁻¹) ≤ (1/2 : ℝ)^a * (1/3 : ℝ)^b * 3 := by
  classical
  let code (p : ℕ) := (i p, j p)
  have hinj : Set.InjOn code (F : Set ℕ) := by
    intro p hp q hq hpq
    have hi : i p = i q := congrArg Prod.fst hpq
    have hj : j p = j q := congrArg Prod.snd hpq
    exact Nat.succ.inj (show p + 1 = q + 1 by rw [h p hp, h q hq, hi, hj])
  let w (x : ℕ × ℕ) := (1/2 : ℝ)^x.1 * (1/3 : ℝ)^x.2
  have hw (p : ℕ) (hp : p ∈ F) :
      ((p:ℝ)+1)⁻¹ = ((1/2 : ℝ)^a * (1/3 : ℝ)^b) * w (code p) := by
    have hr : (p:ℝ)+1 = 2^(i p+a)*3^(j p+b) := by exact_mod_cast h p hp
    rw [hr, pow_add, pow_add]
    dsimp [w, code]
    simp only [one_div, mul_inv_rev, inv_pow]
    ring
  rw [Finset.sum_congr rfl hw, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Finset.sum_image hinj]
  exact grid_sum _

theorem outside_box (F : Finset ℕ)
    (hF : ∀ p ∈ F, 5 ≤ p ∧ ∃ i j : ℕ, 1 ≤ i ∧ p + 1 = 2^i * 3^j ∧ (14 < i ∨ 9 < j)) :
    (∏ p ∈ F, (((p:ℝ)+1)/((p:ℝ)-1))) ≤ (1001:ℝ)/1000 := by
  classical
  have ex : ∀ p : ℕ, ∃ i j : ℕ, p ∈ F → p + 1 = 2^i * 3^j ∧ (14 < i ∨ 9 < j) := by
    intro p
    by_cases hp : p ∈ F
    · obtain ⟨i,j,_,hf⟩ := (hF p hp).2
      exact ⟨i,j, fun _ => hf⟩
    · exact ⟨0,0,fun h => (hp h).elim⟩
  choose i j hx using ex
  let A := F.filter (fun p => 15 ≤ i p)
  let B := F \ A
  have hA := rect_sum A 15 0 (fun p => i p - 15) j (by
    intro p hp
    obtain ⟨hp,hpi⟩ := Finset.mem_filter.mp hp
    simpa [Nat.sub_add_cancel hpi] using (hx p hp).1)
  have hB := rect_sum B 0 10 i (fun p => j p - 10) (by
    intro p hp
    obtain ⟨hp,hnA⟩ := Finset.mem_sdiff.mp hp
    have hi : ¬15 ≤ i p := fun h => hnA (Finset.mem_filter.mpr ⟨hp,h⟩)
    have hj : 10 ≤ j p := ((hx p hp).2).resolve_left hi
    simpa [Nat.sub_add_cancel hj] using (hx p hp).1)
  have hs := Finset.sum_sdiff (s₁ := A) (s₂ := F) (Finset.filter_subset _ _)
    (f := fun p : ℕ => ((p:ℝ)+1)⁻¹)
  change (∑ p ∈ B, _) + (∑ p ∈ A, _) = _ at hs
  have hsum : (∑ p ∈ F, 3 * ((p:ℝ)+1)⁻¹) ≤ (1/2000:ℝ) := by
    rw [← Finset.mul_sum]
    norm_num at hA hB
    linarith
  have hfactor (p : ℕ) (hp : p ∈ F) :
      ((p:ℝ)+1)/((p:ℝ)-1) ≤ Real.exp (3*((p:ℝ)+1)⁻¹) := by
    have h5 : (5:ℝ) ≤ p := by exact_mod_cast (hF p hp).1
    apply le_trans _ (Real.add_one_le_exp _)
    rw [div_le_iff₀ (by linarith : (0:ℝ) < p-1)]
    field_simp
    nlinarith
  calc
    _ ≤ ∏ p ∈ F, Real.exp (3*((p:ℝ)+1)⁻¹) :=
      Finset.prod_le_prod (fun p hp => div_nonneg (by positivity) (by
        have : (5:ℝ) ≤ p := by exact_mod_cast (hF p hp).1
        linarith)) hfactor
    _ = Real.exp (∑ p ∈ F, 3*((p:ℝ)+1)⁻¹) := (Real.exp_sum ..).symm
    _ ≤ Real.exp (1/2000) := Real.exp_le_exp.mpr hsum
    _ ≤ (1001:ℝ)/1000 := by
      have h := Real.add_one_le_exp (-(1/2000:ℝ))
      rw [Real.exp_neg] at h
      have hm := mul_le_mul_of_nonneg_right h (Real.exp_pos (1/2000:ℝ)).le
      rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at hm
      linarith

end SevenForest

/- Rational potentials for simple prime chains when five already divides a seed. -/

namespace SeedSlots

def missing : Finset ℕ := {11,17,23,31,47,53}

def selected : Finset ℕ := {7, 11, 13, 17, 23, 31, 43, 47, 53, 61, 67, 71, 101, 103, 107, 127, 137, 191, 211, 257, 281, 283, 383, 401, 421, 431, 487, 547, 641, 647, 761, 853, 863, 971, 1093, 1123, 1151, 1531, 1697, 1723, 2591, 3061, 3083, 3881, 4111, 4201, 4373, 4583, 4603, 5051, 5347, 5843, 6121, 6143, 6911, 7577, 7691, 8191, 8221, 8747, 8821, 9623, 10181, 10337, 12241, 13121, 13633, 13697, 13807, 15551, 16381, 17477, 23371, 24481}

def den (c : ℕ) : ℕ :=
  if c ∈ selected then
    ([(7, 109998), (11, 361975), (13, 769998), (17, 568266), (23, 989505), (31, 534596), (43, 2341391), (47, 2104998), (53, 1358967), (61, 4395767), (67, 3798420), (71, 2365371), (101, 11099999), (103, 3079999), (107, 5696665), (127, 6974998), (137, 3588804), (191, 36007141), (211, 3836074), (257, 26424284), (281, 8419998), (283, 14458164), (383, 7860824), (401, 72169998), (421, 43292856), (431, 14507893), (487, 45233869), (547, 10454346), (641, 51269998), (647, 34927998), (761, 83699999), (853, 34109999), (863, 127448460), (971, 165059999), (1093, 240449998), (1123, 33679999), (1151, 34519998), (1531, 16166602), (1697, 97737198), (1723, 91883332), (2591, 155449999), (3061, 34273198), (3083, 431609999), (3881, 349279999), (4111, 73987998), (4201, 252049999), (4373, 87449999), (4583, 366629999), (4603, 138079999), (5051, 303049999), (5347, 374279999), (5843, 200321427), (6121, 77893635), (6143, 122849999), (6911, 760199999), (7577, 151529998), (7691, 153809999), (8191, 151208460), (8221, 739879999), (8747, 1049629999), (8821, 617459999), (9623, 288679999), (10181, 2443429999), (10337, 826949999), (12241, 214207498), (13121, 1443299999), (13633, 545309999), (13697, 273929999), (13807, 1656829999), (15551, 2177129999), (16381, 1965709999), (17477, 3145849998), (23371, 1402249999), (24481, 1713659999)] : List (ℕ × ℕ)).lookup c |>.getD (10000*(c-1))
  else 10000*(c-1)

def potential (c : ℕ) : ℚ := 1 + 10000 / (den c : ℚ)
def abund (c : ℕ) : ℚ := 1 + (c : ℚ)⁻¹

def capped (t c : ℕ) : ℚ :=
  if c=5 ∨ (t≠11 ∧ c=7) then 1 else potential c

def box : Finset ℕ := {5, 7, 11, 17, 23, 31, 47, 53, 71, 107, 127, 191, 383, 431, 647, 863, 971, 1151, 2591, 4373, 6143, 6911, 8191, 8747, 13121, 15551, 23327, 27647, 62207, 73727, 139967, 165887, 314927, 442367, 497663, 995327, 1119743, 1259711, 1327103, 1492991, 1679615, 1990655, 2239487, 2519423, 2985983, 3359231, 3981311, 4478975, 5038847, 5971967, 6718463, 8957951, 10077695, 11943935, 13436927, 17915903, 20155391, 26873855, 35831807, 40310783, 53747711, 80621567, 107495423, 161243135, 322486271}

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem small_lower : ∀ c ∈ selected, 10000*(c-1) ≤ den c := by decide +kernel

end SeedSlots

/- A verified potential bounds weights along all admissible prime-successor edges. -/

namespace SeedSlots

theorem lower {c : ℕ} : 10000*(c-1) ≤ den c := by
  by_cases hc : c ∈ selected
  · exact small_lower c hc
  · simp [den,hc]

theorem positive {c : ℕ} (hc : 5 ≤ c) : 0 < den c := by have := lower (c := c); omega

theorem potential_one (c : ℕ) : 1 ≤ potential c := by unfold potential; exact le_add_of_nonneg_right (by positivity)

theorem upper {p : ℕ} (hp : 5 ≤ p) : potential p ≤ (p : ℚ)/((p : ℚ)-1) := by
  have hd : (0 : ℚ) < den p := by exact_mod_cast positive hp
  have hp' : (5 : ℚ) ≤ p := by exact_mod_cast hp
  have hsub := (show ((10000*(p-1):ℕ):ℚ) ≤ den p by exact_mod_cast lower (c := p))
  rw [Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ p)] at hsub
  change (10000 : ℚ)*((p:ℚ)-1) ≤ den p at hsub
  unfold potential
  rw [le_div_iff₀ (by linarith)]
  field_simp
  nlinarith


theorem cap_one (t p : ℕ) : 1 ≤ capped t p := by
  unfold capped
  split
  · rfl
  · exact potential_one p

theorem cap_le (t p : ℕ) : capped t p ≤ potential p := by
  unfold capped
  split
  · exact potential_one p
  · rfl

end SeedSlots

/- Verify each exceptional chain edge against its local arithmetic certificate. -/

namespace SeedSlots

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem checked : ∀ c ∈ selected, ∀ k ∈ Finset.range (den c / (10000*c)+2),
    let p := 2*k*c-1
    k = 0 ∨ 5 ∣ p+1 ∨ den c * (den p + 10000*(p+1)) ≤ 10000*p*den p ∨
      ∃ d ∈ ({3,5,7,11,13,17,19,23,29,31,41,43,53,59,61,67,71,73,79,89,103,107,109,127,139,151,157,163,173,181,193,199,211,263,401}:Finset ℕ), 1<d ∧ d<p ∧ d ∣ p := by decide +kernel

private theorem small_check : ∀ c ∈ selected, ∀ k ∈ Finset.range (den c / (10000*c)+2),
    let p := 2*k*c-1
    5 ≤ c → p.Prime → ¬5 ∣ p+1 →
      den c * (den p + 10000*(p+1)) ≤ 10000*p*den p := by
  intro c hc k hk
  let p := 2*k*c-1
  change 5 ≤ c → p.Prime → ¬5 ∣ p+1 → _
  intro _ hpr h7
  rcases checked c hc k hk with h0 | hs | h | ⟨d,_,hd1,hdp,hdiv⟩
  · subst k
    exact (Nat.not_prime_zero (by
      simpa only [p, Nat.mul_zero, Nat.zero_mul, Nat.zero_sub] using hpr)).elim
  · exact (h7 hs).elim
  · exact h
  · rcases hpr.eq_one_or_self_of_dvd d hdiv with hd | hd <;> omega

attribute [local irreducible] den

set_option maxRecDepth 4096 in
theorem step {c p : ℕ} (hc : 5 ≤ c) (hp : p.Prime) (hp5 : 5 ≤ p) (hp7 : ¬5 ∣ p+1)
    (hd : 2*c ∣ p+1) : abund p * potential p ≤ potential c := by
  have hdC : (0 : ℚ) < den c := by exact_mod_cast positive hc
  have hdP : (0 : ℚ) < den p := by exact_mod_cast positive hp5
  have hP : (5 : ℚ) ≤ p := by exact_mod_cast hp5
  have hC : (5 : ℚ) ≤ c := by exact_mod_cast hc
  obtain ⟨k,hk⟩ := hd
  have hk0 : 0 < k := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hk
  have hpc : 2*c ≤ p+1 := by nlinarith only [hk,Nat.mul_le_mul_left (2*c) hk0]
  by_cases hfar : 2*den c ≤ 10000*(p-1)
  · have hfar' : (2*(den c : ℕ):ℕ) ≤ 10000*(p-1) := hfar
    have hfr : (((2*den c:ℕ):ℚ)) ≤ ((10000*(p-1):ℕ):ℚ) := by exact_mod_cast hfar'
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ p)] at hfr
    change 2*(den c : ℚ) ≤ 10000*((p:ℚ)-1) at hfr
    calc
      _ ≤ abund p * ((p : ℚ)/((p : ℚ)-1)) :=
        mul_le_mul_of_nonneg_left (upper hp5) (by unfold abund; positivity)
      _ = ((p:ℚ)+1)/((p:ℚ)-1) := by
        unfold abund
        field_simp [show (p:ℚ) ≠ 0 by linarith,show (p:ℚ)-1 ≠ 0 by linarith]
      _ ≤ _ := by
        rw [div_le_iff₀ (by linarith : (0:ℚ)<(p:ℚ)-1)]
        unfold potential
        field_simp
        nlinarith
  have hcut : c ∈ selected := by
    by_contra h
    simp only [den, if_neg h] at hfar
    omega
  have hless : k < den c / (10000*c)+2 := by
    have hlt : 10000*(p-1) < 2*den c := by omega
    have hmul : (k-1)*(10000*c) ≤ den c := by
      have hz := Nat.sub_add_cancel (by omega : 1 ≤ k)
      have hpz := Nat.sub_add_cancel (by omega : 1 ≤ p)
      nlinarith only [hlt,hk,hz,hpz,hc]
    have := (Nat.le_div_iff_mul_le (by positivity : 0<10000*c)).mpr hmul
    omega
  have he : 2*k*c-1 = p := by rw [show 2*k*c=2*c*k by ring, ← hk]; omega
  have hi := small_check c hcut k (Finset.mem_range.mpr hless)
  change 5 ≤ c → (2*k*c-1).Prime → ¬5 ∣ (2*k*c-1)+1 → _ at hi
  rw [he] at hi
  have hi' : (den c : ℚ)*((den p : ℚ)+10000*((p:ℚ)+1)) ≤ 10000*(p:ℚ)*(den p : ℚ) := by
    exact_mod_cast hi hc hp hp7
  unfold abund potential
  field_simp
  nlinarith

end SeedSlots

/- Collapse the simple-prime forest to its two-three-smooth terminal successors. -/

namespace SeedSlots

open OMA.R_Erdos1052_erdos_1052_R2
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3

def clear (n c : ℕ) : Prop := ∀ p∈n.primeFactors, 5≤p → n.factorization p=1 → ¬c∣p+1

def seed_source (n c : ℕ) : Prop :=
  c∣1+2^n.factorization 2 ∨ c∣1+3^n.factorization 3

theorem clear_of_seed {n c : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (h2 : 2∈n.primeFactors) (h3 : 3∈n.primeFactors)
    (hc : c.Prime) (hc5 : 5≤c) (hs : seed_source n c) : clear n c := by
  intro p hp hp5 he hdiv
  obtain ⟨b,hb,hsmall,hbdiv⟩ : ∃ b∈n.primeFactors, b≤3 ∧ c∣1+b^n.factorization b := by
    rcases hs with h|h
    · exact ⟨2,h2,by decide,h⟩
    · exact ⟨3,h3,by decide,h⟩
  have hpn : p∉({b}:Finset ℕ) := by simp only [Finset.mem_singleton]; omega
  have hsub : ({p,b}:Finset ℕ) ⊆ n.primeFactors := by
    intro q hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl <;> assumption
  have hprod := (sum_udiv_of_isUnitaryPerfect hn).2
  rw [sum_udiv_eq_prod hn.2.ne'] at hprod
  have H := Finset.prod_dvd_prod_of_subset _ _ (fun q : ℕ => 1+q^n.factorization q) hsub
  rw [Finset.prod_insert hpn,Finset.prod_singleton,hprod,he,pow_one,Nat.add_comm 1 p] at H
  have hfull : c*c∣2*n := (Nat.mul_dvd_mul hdiv hbdiv).trans H
  have hcop : (c*c).Coprime 2 := (Nat.coprime_two_right.mpr ((hc.odd_of_ne_two (by omega)).mul
    (hc.odd_of_ne_two (by omega))))
  have hsquare : c^2∣n := by simpa [pow_two] using hcop.dvd_of_dvd_mul_left hfull
  have hbad := (hu c).mp ⟨hc,by omega,hsquare⟩
  omega

private theorem charge (t : ℕ) (P F : Finset ℕ) (hF : F ⊆ P) (child : ℕ → ℕ)
    (hinj : Set.InjOn child (↑(P \ F) : Set ℕ))
    (hchild : ∀ p ∈ P \ F, child p ∈ P ∧ abund p * capped t p ≤ capped t (child p)) :
    (∏ p ∈ P, abund p) ≤ ∏ p ∈ F, abund p * capped t p := by
  classical
  let N := P \ F
  have hsub : N.image child ⊆ P := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    exact (hchild p hp).1
  have hpot (p : ℕ) : 0 ≤ capped t p := le_trans zero_le_one (cap_one t p)
  have hb (p : ℕ) : 0 ≤ abund p * capped t p :=
    mul_nonneg (by unfold abund; positivity) (hpot p)
  have hcap : (∏ p ∈ N, abund p*capped t p) ≤ ∏ p ∈ P, capped t p := calc
    _ ≤ ∏ p ∈ N, capped t (child p) := Finset.prod_le_prod (fun p _ => hb p) (fun p hp => (hchild p hp).2)
    _ = ∏ c ∈ N.image child, capped t c := (Finset.prod_image hinj).symm
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le hsub (fun p _ => hpot p) (fun p _ _ => cap_one t p)
  have H := mul_le_mul_of_nonneg_right hcap (Finset.prod_nonneg (s := F) (fun p _ => hb p))
  have he : (∏ p ∈ N, abund p*capped t p)*(∏ p ∈ F, abund p*capped t p) =
      (∏ p ∈ P, abund p)*(∏ p ∈ P, capped t p) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_sdiff hF
  rw [he, mul_comm (∏ p ∈ P, capped t p)] at H
  exact (le_of_mul_le_mul_right H (Finset.prod_pos (fun p _ => lt_of_lt_of_le zero_lt_one (cap_one t p))))

theorem reduce {n t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) (hmiss : ¬ t ∣ n) (h5 : clear n 5) (h7 : t≠11 → clear n 7) :
    let P := (n.primeFactors.erase 2).erase 3
    ∃ F ⊆ P, (∀ p ∈ F, p.Prime ∧ 5 ≤ p ∧ p ≠ t ∧
      ∃ i j : ℕ, 1 ≤ i ∧ p+1 = 2^i*3^j) ∧
      (∏ p ∈ P, abund p) ≤ ∏ p ∈ F, abund p * capped t p := by
  classical
  let S : Finset ℕ := {3}
  have hS (p : ℕ) : p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n := by
    simpa [S] using (hu p).symm
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
  have hPeq : P = (n.primeFactors.erase 2).erase 3 := by ext p; simp [P,S, and_comm]
  let F := P.filter (fun p => ∀ c ∈ P, ¬ c ∣ p+1)
  have hF : F ⊆ P := Finset.filter_subset _ _
  have hpdata {p : ℕ} (hp : p ∈ P) :
      p ∈ n.primeFactors ∧ p.Prime ∧ 5 ≤ p ∧ p ≠ t ∧ n.factorization p = 1 := by
    obtain ⟨he,hns⟩ := Finset.mem_filter.mp hp
    obtain ⟨h2,hm⟩ := Finset.mem_erase.mp he
    have hpr := Nat.prime_of_mem_primeFactors hm
    have hpos := hpr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hm)
    have h3 : p ≠ 3 := by simpa [S] using hns
    have hf : 5 ≤ p := by
      by_contra! h
      interval_cases p <;> contradiction
    refine ⟨hm,hpr,hf,fun h => hmiss (h ▸ Nat.dvd_of_mem_primeFactors hm),?_⟩
    by_contra h
    exact hns ((hS p).mpr ⟨hpr,h2,(hpr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  have smooth (p : ℕ) (hp : p ∈ F) : ∃ i j : ℕ, 1 ≤ i ∧ p+1 = 2^i*3^j := by
    obtain ⟨hpP,hterm⟩ := Finset.mem_filter.mp hp
    obtain ⟨hm,hpr,hp5,_,he⟩ := hpdata hpP
    have hd : p+1 ∣ 2*n := by
      have h := (sum_udiv_of_isUnitaryPerfect hn).2
      rw [sum_udiv_eq_prod hn.2.ne'] at h
      have hh := Finset.dvd_prod_of_mem (fun q : ℕ => 1 + q^n.factorization q) hm
      simpa [h,he,Nat.add_comm] using hh
    have hs : (p+1).primeFactors ⊆ ({2,3}:Finset ℕ) := by
      intro q hq
      by_contra h
      have h2 : q ≠ 2 := by intro hh; simp [hh] at h
      have h3 : q ≠ 3 := by intro hh; simp [hh] at h
      have hqpr := Nat.prime_of_mem_primeFactors hq
      have hdq := Nat.dvd_of_mem_primeFactors hq
      have hnq : q ∣ n := (hqpr.dvd_mul.mp (hdq.trans hd)).resolve_left
        (fun hq2d => h2 ((Nat.prime_dvd_prime_iff_eq hqpr Nat.prime_two).mp hq2d))
      exact hterm q (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
        ⟨h2,Nat.mem_primeFactors.mpr ⟨hqpr,hnq,hn.2.ne'⟩⟩,by simpa [S] using h3⟩) hdq
    have hprod := Finset.prod_subset (f := fun q => q ^ (p+1).factorization q) hs
      (fun q _ hq => by have hz : (p+1).factorization q = 0 := Finsupp.notMem_support_iff.mp hq; simp [hz])
    have heven := ((hpr.odd_of_ne_two (by omega)).add_odd odd_one).two_dvd
    refine ⟨(p+1).factorization 2,(p+1).factorization 3,
      Nat.prime_two.factorization_pos_of_dvd (by omega) heven,?_⟩
    simpa using (Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero p)).trans hprod
  let child (p : ℕ) := if h : ∃ c ∈ P, c ∣ p+1 then h.choose else 0
  have hcdata {p : ℕ} (hp : p ∈ P \ F) : child p ∈ P ∧ child p ∣ p+1 := by
    obtain ⟨hm,hnf⟩ := Finset.mem_sdiff.mp hp
    have he : ∃ c ∈ P, c ∣ p+1 := by
      by_contra! h
      exact hnf (Finset.mem_filter.mpr ⟨hm,h⟩)
    simpa [child,he] using he.choose_spec
  have hinj : Set.InjOn child (↑(P \ F) : Set ℕ) := by
    intro p hp q hq he
    obtain ⟨hc,hd⟩ := hcdata hp
    have hq' := (hcdata hq).2
    rw [← he] at hq'
    exact simple_unique hn hS _ hc p (Finset.mem_sdiff.mp hp).1 q (Finset.mem_sdiff.mp hq).1 hd hq'
  dsimp only
  rw [← hPeq]
  refine ⟨F,hF,fun p hp => ⟨(hpdata (hF hp)).2.1,(hpdata (hF hp)).2.2.1,
    (hpdata (hF hp)).2.2.2.1,smooth p hp⟩,charge t P F hF child hinj ?_⟩
  intro p hp
  obtain ⟨hc,hd⟩ := hcdata hp
  obtain ⟨_,hcp,hc5,_,_⟩ := hpdata hc
  obtain ⟨hpm,hpp,hp5,_,hpe⟩ := hpdata (Finset.mem_sdiff.mp hp).1
  have hcop : (2 : ℕ).Coprime (child p) := (Nat.coprime_two_right.mpr (hcp.odd_of_ne_two (by omega))).symm
  have heven := ((hpp.odd_of_ne_two (by omega)).add_odd odd_one).two_dvd
  have hpd := h5 p hpm hp5 hpe
  have hnot : ¬ (child p=5 ∨ (t≠11 ∧ child p=7)) := by
    rintro (h|⟨hh,h⟩)
    · exact hpd (h ▸ hd)
    · exact h7 hh p hpm hp5 hpe (h ▸ hd)
  refine ⟨hc,?_⟩
  change abund p*capped t p ≤ (if child p=5 ∨ (t≠11 ∧ child p=7) then 1 else potential (child p))
  rw [if_neg hnot]
  exact (mul_le_mul_of_nonneg_left (cap_le t p) (by unfold abund; positivity)).trans
    (step hc5 hpp hp5 hpd (hcop.mul_dvd_of_dvd_of_dvd heven hd))

end SeedSlots

/- Certify the finite smooth-successor rectangle with rounded integer partial products. -/

namespace SeedSlots

attribute [local irreducible] den
set_option maxRecDepth 4096

private def rows : List (ℕ × ℕ) := [
  (5, 1500000000), (7, 1870132704), (11, 2096506251), (17, 2258893372),
  (23, 2380927191), (31, 2503704914), (47, 2569122394), (53, 2636858065),
  (71, 2685301679), (107, 2715155825), (127, 2740458354), (191, 2755571376),
  (383, 2766280681), (431, 2774610132), (647, 2779694164), (863, 2783133487),
  (971, 2786168529), (1151, 2789396998), (2591, 2790653079), (4373, 2791610422),
  (6143, 2792292134), (6911, 2792732907), (8191, 2793258576), (8747, 2793604530),
  (13121, 2793836799), (15551, 2794029289), (23327, 2794268853), (27647, 2794471000),
  (62207, 2794560846), (73727, 2794636656), (139967, 2794676590), (165887, 2794710284),
  (314927, 2794728033), (442367, 2794740669), (497663, 2794751901), (995327, 2794757517),
  (1119743, 2794762509), (1259711, 2794766947), (1327103, 2794771159), (1492991, 2794774903),
  (1679615, 2794778231), (1990655, 2794781039), (2239487, 2794783535), (2519423, 2794785754),
  (2985983, 2794787626), (3359231, 2794789290), (3981311, 2794790694), (4478975, 2794791942),
  (5038847, 2794793052), (5971967, 2794793988), (6718463, 2794794820), (8957951, 2794795444),
  (10077695, 2794795999), (11943935, 2794796467), (13436927, 2794796883), (17915903, 2794797195),
  (20155391, 2794797473), (26873855, 2794797681), (35831807, 2794797837), (40310783, 2794797976),
  (53747711, 2794798080), (80621567, 2794798150), (107495423, 2794798202), (161243135, 2794798237),
  (322486271, 2794798255)]

private def valid : ℕ → List (ℕ × ℕ) → Bool
  | s, [] => decide (s ≤ 2794798260)
  | s, (p,b)::t =>
    decide (5 ≤ p ∧ s*(p+1)*(den p+10000) ≤ b*p*den p) && valid b t

private theorem valid_le {s : ℕ} {t : List (ℕ × ℕ)} (hv : valid s t = true) :
    (s : ℚ) * (t.map (fun z => abund z.1 * potential z.1)).prod ≤ 2794798260 := by
  induction t generalizing s with
  | nil =>
    have hs : s ≤ 2794798260 := of_decide_eq_true hv
    simpa using (show (s:ℚ) ≤ 2794798260 by exact_mod_cast hs)
  | cons x xs ih =>
    obtain ⟨p,b⟩ := x
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
    obtain ⟨⟨hp,h⟩,hr⟩ := hv
    have hd : (0:ℚ)<den p := by exact_mod_cast positive hp
    have hP : (0:ℚ)<p := by exact_mod_cast (show 0<p by omega)
    have h' : (s:ℚ)*((p:ℚ)+1)*((den p : ℚ)+10000) ≤ (b:ℚ)*p*den p := by exact_mod_cast h
    have hh : (s:ℚ)*(abund p * potential p) ≤ b := by
      unfold abund potential
      field_simp
      nlinarith
    have hnn : 0 ≤ (xs.map (fun z => abund z.1 * potential z.1)).prod := by
      apply List.prod_nonneg
      intro v hv
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hv
      unfold abund potential
      positivity
    simp only [List.map_cons,List.prod_cons]
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hh hnn).trans (ih hr)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem numeric : valid 1000000000 rows = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rectangular : ∀ i ∈ Finset.Icc 1 14, ∀ j ∈ Finset.Icc 0 9,
    let p : ℕ := 2^i*3^j-1
    p < 5 ∨ p ∈ box ∨ ∃ d ∈ ({3,5,7,11,13,17,19,23,29,31,37,47,53,71,73,107,113,131,191,431,439}:Finset ℕ), 1 < d ∧ d < p ∧ d ∣ p := by decide +kernel

theorem box_mem {p i j : ℕ} (hp : p.Prime) (h5 : 5≤p)
    (hi : 1 ≤ i) (hi' : i ≤ 14) (hj : j ≤ 9) (he : p + 1 = 2^i * 3^j) : p ∈ box := by
  have H := rectangular i (Finset.mem_Icc.mpr ⟨hi,hi'⟩) j (Finset.mem_Icc.mpr ⟨Nat.zero_le _,hj⟩)
  change 2^i*3^j-1 < 5 ∨ _ at H
  rw [show 2^i*3^j-1=p by omega] at H
  rcases H with h|h|⟨d,_,hd,hlt,hdiv⟩
  · omega
  · exact h
  · rcases hp.eq_one_or_self_of_dvd d hdiv with hd'|hd' <;> omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover : box ⊆ (rows.map Prod.fst).toFinset := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem distinct : (rows.map Prod.fst).Nodup := by decide +kernel

private theorem full_bound : (∏ p ∈ box, abund p * potential p) ≤ (2794798260:ℚ)/1000000000 := by
  have hA (p : ℕ) : 1 ≤ abund p * potential p := by
    apply one_le_mul_of_one_le_of_one_le _ (potential_one p)
    unfold abund
    exact le_add_of_nonneg_right (by positivity)
  have hs := Finset.prod_le_prod_of_subset_of_one_le cover (fun p _ => zero_le_one.trans (hA p))
    (fun p _ _ => hA p)
  rw [List.prod_toFinset _ distinct,List.map_map] at hs
  change (∏ p ∈ box, abund p * potential p) ≤ (rows.map (fun z => abund z.1*potential z.1)).prod at hs
  have hv := valid_le numeric
  change (1000000000:ℚ) * (rows.map (fun z => abund z.1*potential z.1)).prod ≤ 2794798260 at hv
  exact hs.trans (by linarith)

private theorem known : insert 5 (insert 7 missing) ⊆ box := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ratio_test : ∀ t∈missing,
    (2794798260:ℚ)/1000000000 ≤ (199734/100000)*
      ((abund t*capped t t)*potential 5*(if t=11 then 1 else potential 7)) := by decide +kernel

theorem box_bound {t : ℕ} (ht : t∈missing) :
    (∏ p ∈ box.erase t, abund p*capped t p) ≤ (199734:ℚ)/100000 := by
  classical
  have h5 : 5∈box := known (Finset.mem_insert_self ..)
  have h7 : 7∈box := known (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
  have htb : t∈box := known (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht))
  let f := fun p : ℕ => abund p*capped t p
  let g := fun p : ℕ => if p=5 then potential 5 else 1
  let h := fun p : ℕ => if p=7 then (if t=11 then 1 else potential 7) else 1
  have hw (p : ℕ) : abund p*potential p = f p*g p*h p := by
    by_cases hc5 : p=5
    · subst p
      simp [f,g,h,capped]
    by_cases hc7 : p=7
    · subst p
      by_cases he : t=11 <;> simp [f,g,h,capped,he]
    · simp [f,g,h,capped,hc5,hc7]
  have hprod := Finset.prod_congr (s₁:=box) rfl (fun p _ => hw p)
  conv_rhs at hprod => rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib]
  have hpg : (∏p∈box,g p) = potential 5 := by simp [g,Finset.prod_ite_eq',h5]
  have hph : (∏p∈box,h p) = (if t=11 then 1 else potential 7) := by simp [h,Finset.prod_ite_eq',h7]
  rw [hpg,hph,←Finset.mul_prod_erase box f htb] at hprod
  have H := full_bound.trans (ratio_test t ht)
  rw [hprod] at H
  let K := f t*potential 5*(if t=11 then 1 else potential 7)
  have hk : 0<K := by
    have hc : 0<capped t t := zero_lt_one.trans_le (cap_one ..)
    have hp : 0<potential 5 := zero_lt_one.trans_le (potential_one 5)
    have hr : 0<potential 7 := zero_lt_one.trans_le (potential_one 7)
    dsimp [K,f]
    split <;> unfold abund <;> positivity
  apply le_of_mul_le_mul_right (a:=K) _ hk
  change (∏p∈box.erase t,f p)*K ≤ (199734/100000)*K
  dsimp only [K]
  calc
    _ = (f t*(∏p∈box.erase t,f p))*potential 5*(if t=11 then 1 else potential 7) := by ring
    _ ≤ _ := H

end SeedSlots

/- Occupied seed divisors force simple prime factors by a uniform abundancy bound. -/

namespace SeedSlots

open OMA.R_Erdos1052_erdos_1052_R2

private theorem terminal_bound {t : ℕ} (ht : t∈missing) (F : Finset ℕ)
    (hF : ∀ p ∈ F, p.Prime ∧ 5 ≤ p ∧ p ≠ t ∧
        ∃ i j : ℕ, 1 ≤ i ∧ p+1 = 2^i*3^j) :
    (∏ p ∈ F, abund p * capped t p) ≤ (199734:ℚ)/100000 * (1001/1000) := by
  classical
  let T := F.filter (fun p => p ∈ box.erase t)
  have hT : T ⊆ F := Finset.filter_subset _ _
  have hsub : T ⊆ box.erase t := fun p hp => (Finset.mem_filter.mp hp).2
  have hA (p : ℕ) : 1 ≤ abund p * capped t p := by
    apply one_le_mul_of_one_le_of_one_le _ (cap_one t p)
    unfold abund
    exact le_add_of_nonneg_right (by positivity)
  have hsmall := (Finset.prod_le_prod_of_subset_of_one_le hsub (fun p _ => zero_le_one.trans (hA p))
    (fun p _ _ => hA p)).trans (box_bound ht)
  have hlarge := SevenForest.outside_box (F \ T) (by
    intro p hp
    obtain ⟨hf,ht⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpr,h5,h7,i,j,hi,he⟩ := hF p hf
    refine ⟨h5,i,j,hi,he,?_⟩
    by_contra! h
    apply ht
    exact Finset.mem_filter.mpr ⟨hf,Finset.mem_erase.mpr ⟨h7,box_mem hpr h5 hi h.1 h.2 he⟩⟩)
  have hlargeQ : (∏ p ∈ F \ T, (((p:ℚ)+1)/((p:ℚ)-1))) ≤ (1001:ℚ)/1000 := by
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact hlarge
  have hup (p : ℕ) (hp : p ∈ F \ T) : abund p * capped t p ≤ ((p:ℚ)+1)/((p:ℚ)-1) := by
    have h5 := (hF p (Finset.mem_sdiff.mp hp).1).2.1
    have h5' : (5 : ℚ) ≤ p := by exact_mod_cast h5
    calc
      _ ≤ abund p * ((p:ℚ)/((p:ℚ)-1)) := mul_le_mul_of_nonneg_left ((cap_le t p).trans (upper h5)) (by unfold abund; positivity)
      _ = _ := by unfold abund; field_simp
  rw [← Finset.prod_sdiff hT]
  apply (mul_le_mul_of_nonneg_right ((Finset.prod_le_prod (fun p _ => zero_le_one.trans (hA p)) hup).trans hlargeQ)
      (Finset.prod_nonneg (fun p _ => zero_le_one.trans (hA p)))).trans
  rw [mul_comm (1001/1000 : ℚ)]
  exact mul_le_mul_of_nonneg_right hsmall (by norm_num)

theorem forced {n t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (ha : 12 ≤ n.factorization 2) (he : 10 ≤ n.factorization 3)
    (ht : t∈missing) (hs5 : seed_source n 5) (hs7 : t≠11 → seed_source n 7) : t ∣ n := by
  classical
  by_contra h7
  let O := n.primeFactors.erase 2
  let P := O.erase 3
  let term := fun p : ℕ => 1 + ((p : ℚ)^n.factorization p)⁻¹
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have h3 : 3 ∈ O := by
    refine Finset.mem_erase.mpr ⟨by decide,?_⟩
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have h3N : 3 ∈ n.primeFactors := (Finset.mem_erase.mp h3).2
  have hc5 := clear_of_seed hn hu h2 h3N (by decide : (5:ℕ).Prime) (by decide : 5≤5) hs5
  have hc7 : t≠11 → clear n 7 := fun h =>
    clear_of_seed hn hu h2 h3N (by decide : (7:ℕ).Prime) (by decide : 5≤7) (hs7 h)
  obtain ⟨F,_,hF,hcharge⟩ := reduce hn hu h7 hc5 hc7
  have hP : (∏ p ∈ P, abund p) ≤ (199734:ℚ)/100000*(1001/1000) := hcharge.trans (terminal_bound ht F hF)
  have hsimple (p : ℕ) (hp : p ∈ P) : term p = abund p := by
    obtain ⟨hn3,hO⟩ := Finset.mem_erase.mp hp
    obtain ⟨hn2,hm⟩ := Finset.mem_erase.mp hO
    have hpr := Nat.prime_of_mem_primeFactors hm
    have hpos := hpr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hm)
    have h1 : n.factorization p = 1 := by
      by_contra h
      exact hn3 ((hu p).mp ⟨hpr,hn2,(hpr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
    simp [abund,term,h1]
  have hsum := (sum_udiv_of_isUnitaryPerfect hn).2
  rw [sum_udiv_eq_prod hn.2.ne'] at hsum
  have hnum : (∏ q ∈ n.primeFactors, (1 + (q : ℚ) ^ n.factorization q)) = 2*n := by exact_mod_cast hsum
  have hden : (∏ q ∈ n.primeFactors, (q : ℚ) ^ n.factorization q) = n := by
    exact_mod_cast prod_primeFactors_pow_self hn.2.ne'
  have hquot : ∀ q ∈ n.primeFactors, term q = (1 + (q : ℚ)^n.factorization q) / ((q : ℚ)^n.factorization q) := by
    intro q hq
    have hq0 : 0 < (q : ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).pos
    dsimp [term]
    field_simp
    ring
  have hratio : (∏ q ∈ n.primeFactors, term q) = 2 := by
    rw [Finset.prod_congr rfl hquot, Finset.prod_div_distrib, hnum, hden]
    have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.2.ne'
    field_simp
  rw [← Finset.mul_prod_erase n.primeFactors term h2] at hratio
  change term 2 * (∏ q ∈ O, term q) = 2 at hratio
  rw [← Finset.mul_prod_erase O term h3] at hratio
  change term 2 * (term 3 * (∏ q ∈ P, term q)) = 2 at hratio
  rw [Finset.prod_congr rfl hsimple] at hratio
  have hb2 : term 2 ≤ 4097/4096 := by
    have hi := inv_anti₀ (by norm_num : (0 : ℚ) < 2^12)
      (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) ha)
    norm_num at hi
    dsimp [term]
    norm_num
    linarith
  have hb3 : term 3 ≤ 59050/59049 := by
    have hi := inv_anti₀ (by norm_num : (0 : ℚ) < 3^10)
      (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 3) he)
    norm_num at hi
    dsimp [term]
    norm_num
    linarith
  have h := mul_le_mul hb2 (mul_le_mul hb3 hP (Finset.prod_nonneg (fun p _ => by unfold abund; positivity))
    (by norm_num)) (by unfold term abund; positivity) (by norm_num)
  rw [hratio] at h
  norm_num at h

theorem five_seed_forces_eleven {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (ha : 12 ≤ n.factorization 2) (he : 10 ≤ n.factorization 3)
    (hs5 : seed_source n 5) : 11 ∣ n :=
  forced hn hu ha he (by decide) hs5 (by simp)

private theorem seed_lift {b d e q : ℕ} (h : e % (2*d)=d) (hd : q∣b^d+1) : q∣1+b^e := by
  have he : e=d*(2*(e/(2*d))+1) := by
    have hh:=Nat.div_add_mod e (2*d)
    rw [h] at hh
    nlinarith only [hh]
  have ho : Odd (2*(e/(2*d))+1) := ⟨_,rfl⟩
  have ht := ho.nat_add_dvd_pow_add_pow (b^d) 1
  rw [one_pow,←pow_mul,←he] at ht
  simpa [Nat.add_comm] using hd.trans ht

theorem dual_six {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (ha : 12 ≤ n.factorization 2) (he : 10 ≤ n.factorization 3)
    (ha4 : padicValNat 2 n % 4 = 2) (he6 : n.factorization 3 % 6 = 3) :
    ∀ p ∈ ({11,17,23,31,47,53}:Finset ℕ), p ∣ n := by
  have h4 : n.factorization 2 % 4 = 2 := by
    simpa only [Nat.factorization_def n Nat.prime_two] using ha4
  have hs5 : seed_source n 5 := Or.inl (seed_lift (b:=2) (d:=2) h4 (by decide))
  have hs7 : seed_source n 7 := Or.inr (seed_lift (b:=3) (d:=3) he6 (by decide))
  intro p hp
  exact forced hn hu ha he hp hs5 (fun _ => hs7)

end SeedSlots

/- The simple-prime source identity comes from @adammcarter's parent reduction. -/
namespace DualSlotSuppliers

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

private lemma avoid {p b d a : ℕ} (hd : 0 < d) (hperiod : (b : ZMod p)^d = 1)
    (A : ℕ → Prop) (ha : A (a % d))
    (hgood : ∀ r : Fin d, A r.val → (b : ZMod p)^r.val + 1 ≠ 0) :
    ¬ p ∣ b^a+1 := by
  intro h
  have hz := (ZMod.natCast_eq_zero_iff _ p).mpr h
  push_cast at hz
  have hpow : (b : ZMod p)^a = b^(a%d) := calc
    _ = (b : ZMod p)^(d*(a/d) + a%d) := by rw [Nat.div_add_mod]
    _ = _ := by rw [pow_add, pow_mul, hperiod, one_pow, one_mul]
  rw [hpow] at hz
  exact hgood ⟨a % d, Nat.mod_lt _ hd⟩ ha hz

theorem no_seed {a e p : ℕ} (ha : a % 4 = 2) (he : e % 6 = 3) (he30 : e % 30 ≠ 15) (ha52 : a % 52 ≠ 26)
    (hp : p ∈ ({11,17,23,31,47,53} : Finset ℕ)) :
    (¬ p ∣ 2^a+1) ∧ (¬ p ∣ 1+3^e) := by
  rw [Nat.add_comm 1 (3^e)]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨avoid (d:=20) (by decide) (by decide) (fun r => r % 4 = 2) (by omega) (by decide),
      avoid (d:=5) (by decide) (by decide) (fun _ => True) trivial (by decide)⟩
  · exact ⟨avoid (d:=8) (by decide) (by decide) (fun r => r % 4 = 2) (by omega) (by decide),
      avoid (d:=16) (by decide) (by decide) (fun r => r % 2 = 1) (by omega) (by decide)⟩
  · exact ⟨avoid (d:=11) (by decide) (by decide) (fun _ => True) trivial (by decide),
      avoid (d:=11) (by decide) (by decide) (fun _ => True) trivial (by decide)⟩
  · exact ⟨avoid (d:=5) (by decide) (by decide) (fun _ => True) trivial (by decide),
      avoid (d:=30) (by decide) (by decide) (fun r => r ≠ 15) he30 (by decide)⟩
  · exact ⟨avoid (d:=23) (by decide) (by decide) (fun _ => True) trivial (by decide),
      avoid (d:=23) (by decide) (by decide) (fun _ => True) trivial (by decide)⟩
  · exact ⟨avoid (d:=52) (by decide) (by decide) (fun r => r ≠ 26) ha52 (by decide),
      avoid (d:=52) (by decide) (by decide) (fun r => r % 2 = 1) (by omega) (by decide)⟩

theorem six_suppliers {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % 4 = 2) (he : n.factorization 3 % 6 = 3)
    (he30 : n.factorization 3 % 30 ≠ 15) (ha52 : padicValNat 2 n % 52 ≠ 26)
    (hsix : ∀ p ∈ ({11,17,23,31,47,53} : Finset ℕ), p ∣ n) :
    ∀ p ∈ ({11,17,23,31,47,53} : Finset ℕ),
      ∃! q : ℕ, q.Prime ∧ q ∣ n ∧ q ∉ ({2,3,5,7,11,17,23,31,47,53} : Finset ℕ) ∧
        p ∣ q+1 ∧ ¬ p*p ∣ q+1 := by
  have h3 := (dvd_pow_self 3 two_ne_zero).trans ((rep 3).mpr rfl).2.2
  have simple (r) (hr : r ∈ n.primeFactors) (h2 : r ≠ 2) (h3 : r ≠ 3) :
      n.factorization r = 1 := by
    have hp := Nat.prime_of_mem_primeFactors hr
    have hpos := hp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra hne
    exact h3 ((rep r).mp ⟨hp,h2,(hp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  obtain ⟨hP,E⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3,hn.2.ne'⟩)
    (by decide) simple
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  have mem {r : ℕ} (hp : r.Prime) (hrn : r ∣ n) (hr2 : r ≠ 2) (hr3 : r ≠ 3) : r ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hr2,Nat.mem_primeFactors.mpr ⟨hp,hrn,hn.2.ne'⟩⟩,
      by simpa using hr3⟩
  obtain ⟨_,_,uniq,_,_,sq,_,_⟩ := facts hP (prime_dvd_three_pow) E
  intro p hp
  have hpr : p.Prime ∧ 3 < p := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ∉ ({3} : Finset ℕ) := by simp; omega
  have hseed := no_seed (a:=n.factorization 2) (by rwa [Nat.factorization_def _ Nat.prime_two]) he he30
    (by rwa [Nat.factorization_def _ Nat.prime_two]) hp
  have hprod := Finset.dvd_prod_of_mem (fun r : ℕ => r) (mem hpr.1 (hsix p hp) hp2 (by omega))
  have hd := dvd_mul_of_dvd_right hprod (2^(n.factorization 2+1)*3^n.factorization 3)
  rw [← E] at hd
  have hlast := (hpr.1.dvd_mul.mp hd).resolve_left (fun h => (hpr.1.dvd_mul.mp h).elim hseed.1 hseed.2)
  obtain ⟨q,hq,hdq⟩ := (hpr.1.prime.dvd_finsetProd_iff (fun r : ℕ => r+1)).mp hlast
  have hqprime := (hP q hq).1
  have hqn := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1)
  have hout : q ∉ ({2,3,5,7,11,17,23,31,47,53} : Finset ℕ) := by
    intro hqsmall
    have htest : ∀ x ∈ ({11,17,23,31,47,53} : Finset ℕ), ∀ y ∈ ({2,3,5,7,11,17,23,31,47,53} : Finset ℕ),
        ¬x ∣ y+1 := by decide
    exact htest p hp q hqsmall hdq
  refine ⟨q, ⟨hqprime,hqn,hout,hdq,sq p hpr.1 hp2 hp3 q hq⟩, ?_⟩
  intro r hr
  have hr2 : r ≠ 2 := by rintro rfl; exact hr.2.2.1 (by decide)
  have hr3 : r ≠ 3 := by rintro rfl; exact hr.2.2.1 (by decide)
  exact uniq p hpr.1 hp2 hp3 r (mem hr.1 hr.2.1 hr2 hr3) q hq hr.2.2.2.1 hdq

/-- A supplier shared by two of the six forced primes is at least 373. -/
theorem shared_supplier_large {p r q : ℕ}
    (hp : p ∈ ({11,17,23,31,47,53} : Finset ℕ))
    (hr : r ∈ ({11,17,23,31,47,53} : Finset ℕ)) (hne : p ≠ r)
    (hq : q.Prime) (hq2 : q ≠ 2) (hpd : p ∣ q+1) (hrd : r ∣ q+1) :
    373 ≤ q := by
  have hprime : ∀ t ∈ ({11,17,23,31,47,53} : Finset ℕ), t.Prime ∧ t ≠ 2 := by decide
  have hleast : ∀ x ∈ ({11,17,23,31,47,53} : Finset ℕ),
      ∀ y ∈ ({11,17,23,31,47,53} : Finset ℕ), x ≠ y → 187 ≤ x*y := by decide
  obtain ⟨hpp,hp2⟩ := hprime p hp
  obtain ⟨hrp,hr2⟩ := hprime r hr
  have hpr := ((Nat.coprime_primes hpp hrp).mpr hne).mul_dvd_of_dvd_of_dvd hpd hrd
  have hcop := ((Nat.coprime_primes hpp Nat.prime_two).mpr hp2).mul_left
    ((Nat.coprime_primes hrp Nat.prime_two).mpr hr2)
  have even : 2 ∣ q+1 := even_iff_two_dvd.mp ((hq.odd_of_ne_two hq2).add_odd odd_one)
  have h := Nat.le_of_dvd (Nat.succ_pos _) (hcop.mul_dvd_of_dvd_of_dvd hpr even)
  have hlow := hleast p hp r hr hne
  omega

/-- The actual suppliers are pairwise distinct or at least one is a prime at least 373. -/
theorem injective_or_large {n : ℕ}
    (sources : ∀ p ∈ ({11,17,23,31,47,53} : Finset ℕ),
      ∃! q : ℕ, q.Prime ∧ q ∣ n ∧ q ∉ ({2,3,5,7,11,17,23,31,47,53} : Finset ℕ) ∧
        p ∣ q+1 ∧ ¬ p*p ∣ q+1) :
    ∃ f : {p // p ∈ ({11,17,23,31,47,53} : Finset ℕ)} → ℕ,
      (∀ p, (f p).Prime ∧ f p ∣ n ∧
        f p ∉ ({2,3,5,7,11,17,23,31,47,53} : Finset ℕ) ∧
        p.val ∣ f p+1 ∧ ¬ p.val*p.val ∣ f p+1) ∧
      (Function.Injective f ∨ ∃ p, 373 ≤ f p) := by
  classical
  let T := {p // p ∈ ({11,17,23,31,47,53} : Finset ℕ)}
  let f (p : T) := (sources p.val p.property).exists.choose
  have hf (p : T) := (sources p.val p.property).exists.choose_spec
  refine ⟨f,hf,?_⟩
  by_cases big : ∃ p : T, 373 ≤ f p
  · exact Or.inr big
  left
  intro p r heq
  apply Subtype.ext
  by_contra hne
  have hp := hf p
  have hr := hf r
  have hp2 : f p ≠ 2 := by
    intro h
    exact hp.2.2.1 (show f p ∈ ({2,3,5,7,11,17,23,31,47,53} : Finset ℕ) by rw [h]; decide)
  apply big
  refine ⟨p, shared_supplier_large p.property r.property hne hp.1 hp2 hp.2.2.2.1 ?_⟩
  rw [heq]
  exact hr.2.2.2.1

end DualSlotSuppliers

namespace SeedSlots

/-- Occupied 5 and 7 force six prime divisors, each with a unique ordinary supplier. -/
theorem six_suppliers {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (ha : 12 ≤ n.factorization 2) (he : 10 ≤ n.factorization 3)
    (ha4 : padicValNat 2 n % 4 = 2) (he6 : n.factorization 3 % 6 = 3)
    (he30 : n.factorization 3 % 30 ≠ 15) (ha52 : padicValNat 2 n % 52 ≠ 26) :
    ∀ p ∈ ({11,17,23,31,47,53} : Finset ℕ),
      ∃! q : ℕ, q.Prime ∧ q ∣ n ∧ q ∉ ({2,3,5,7,11,17,23,31,47,53} : Finset ℕ) ∧
        p ∣ q+1 ∧ ¬ p*p ∣ q+1 :=
  DualSlotSuppliers.six_suppliers hn hu ha4 he6 he30 ha52 (dual_six hn hu ha he ha4 he6)

/-- These six external suppliers are distinct or one is at least 373. -/
theorem six_injective_or_large {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (ha : 12 ≤ n.factorization 2) (he : 10 ≤ n.factorization 3)
    (ha4 : padicValNat 2 n % 4 = 2) (he6 : n.factorization 3 % 6 = 3)
    (he30 : n.factorization 3 % 30 ≠ 15) (ha52 : padicValNat 2 n % 52 ≠ 26) :
    ∃ f : {p // p ∈ ({11,17,23,31,47,53} : Finset ℕ)} → ℕ,
      (∀ p, (f p).Prime ∧ f p ∣ n ∧
        f p ∉ ({2,3,5,7,11,17,23,31,47,53} : Finset ℕ) ∧
        p.val ∣ f p+1 ∧ ¬ p.val*p.val ∣ f p+1) ∧
      (Function.Injective f ∨ ∃ p, 373 ≤ f p) :=
  DualSlotSuppliers.injective_or_large (six_suppliers hn hu ha he ha4 he6 he30 ha52)

end SeedSlots

#print axioms SeedSlots.forced
#print axioms SeedSlots.five_seed_forces_eleven
#print axioms SeedSlots.dual_six
#print axioms SeedSlots.six_suppliers
#print axioms SeedSlots.six_injective_or_large
