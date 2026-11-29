import Mathlib
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3
import OMAReductions.R_Erdos1052_erdos_1052_R2

/-!
# Small prime divisors of unitary perfect numbers

Suppose three is the only repeated odd prime and its exponent is at
least ten. Then eleven divides the number, or at least two of seventeen,
twenty-three, and thirty-one divide it.

This strengthens @Masselorc's four-prime disjunction in desk note #214387.
The arithmetic tables and dyadic lower bound are from @cbastean's earlier
Erdos1052Seven certificate, commit 67be9679230ef174f48c8ae5932340bb1d779afb.
We refine the chain estimate at 7, 13 and 103 and bound three missing
terminal weights using the exact unitary balance.
-/

namespace SmallBinary

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

private def small : Finset ℕ := {5, 7, 11, 13, 17, 19}
private def weight (p : ℕ) := (p+1).factorization 2
private def ratio (p : ℕ) : ℚ := ((p:ℚ)+1)/p

private theorem budget_certificate : ∀ a : Fin 12, 0 < a.val →
    ∀ T ∈ small.powerset,
    (∑ p ∈ T, weight p) ≤ a.val →
    (((2:ℚ)^a.val+1)/2^a.val) * (244/243) *
      ((∏ p ∈ T, ratio p)*(24/23)^(a.val - ∑ p ∈ T, weight p)) < 2 := by
  decide +kernel

theorem twelve_le_binary {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (u : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : 5 ≤ n.factorization 3) : 12 ≤ n.factorization 2 := by
  classical
  let a := n.factorization 2
  let e := n.factorization 3
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({3} : Finset ℕ))
  let T := P ∩ small
  let U := P \ T
  have ha : 1 ≤ a := Nat.prime_two.factorization_pos_of_dvd hn.2.ne' (two_dvd_of_isUnitaryPerfect hn)
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by omega), hn.2.ne'⟩
  have hs (p : ℕ) (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
      n.factorization p = 1 := by
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpos := hpr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    by_contra h
    exact hp3 ((u p).mp ⟨hpr,hp2,(hpr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  obtain ⟨hPr,E⟩ := kernel_balance_one hn h3 (by decide) hs
  change (2^a+1)*(1+3^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^e*(∏ p ∈ P, p) at E
  have hT : T ⊆ P := Finset.inter_subset_left
  have hU : U ⊆ P := Finset.sdiff_subset
  have oddP {p : ℕ} (hp : p ∈ P) : Odd p := (hPr p hp).1.odd_of_ne_two (hPr p hp).2
  have hsmall : T ⊆ small := Finset.inter_subset_right
  have large (p : ℕ) (hp : p ∈ U) : 23 ≤ p := by
    have hprime := (hPr p (hU hp)).1
    have hn2 := (hPr p (hU hp)).2
    have hn3 := (Finset.mem_filter.mp (hU hp)).2
    have hnot : p ∉ small := fun h => (Finset.mem_sdiff.mp hp).2 (Finset.mem_inter.mpr ⟨hU hp,h⟩)
    by_contra! hc
    interval_cases p <;> norm_num [small] at *
  have hcost : (∑ p ∈ T, weight p) + U.card ≤ a := by
    have hleft : 2^(∑ p ∈ T, weight p) ∣ ∏ p ∈ T, (p+1) := by
      rw [← Finset.prod_pow_eq_pow_sum T weight 2]
      exact Finset.prod_dvd_prod_of_dvd _ _ (fun p _ =>
        (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr le_rfl)
    have hright : 2^U.card ∣ ∏ p ∈ U, (p+1) := by
      simpa using Finset.prod_dvd_prod_of_dvd (s := U) (fun _ : ℕ => 2) (fun p => p+1)
        (fun p hp => ((oddP (hU hp)).add_odd odd_one).two_dvd)
    have hpart : 2^((∑ p ∈ T, weight p)+U.card) ∣ ∏ p ∈ P, (p+1) := by
      rw [pow_add, ← Finset.prod_sdiff hT]
      rw [Nat.mul_comm]
      exact Nat.mul_dvd_mul hright hleft
    have hd2 : 2 ∣ 1+3^e := (odd_one.add_odd ((by decide : Odd (3:ℕ)).pow)).two_dvd
    have hall : 2^((∑ p ∈ T, weight p)+U.card+1) ∣ 2^(a+1)*(3^e*∏ p ∈ P, p) := by
      rw [← Nat.mul_assoc, ← E, Nat.mul_assoc, pow_succ]
      exact dvd_mul_of_dvd_right (by rw [Nat.mul_comm]; exact Nat.mul_dvd_mul hd2 hpart) _
    have hc : Nat.Coprime 2 (3^e*∏ p ∈ P, p) := Nat.Coprime.mul_right
      ((by decide : Nat.Coprime 2 3).pow_right _) (Nat.Coprime.prod_right
      (fun p hp => Nat.coprime_two_left.mpr (oddP hp)))
    have hpow := (hc.pow_left _).dvd_of_dvd_mul_right hall
    have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hpow
    omega
  by_contra! hlt
  let af : Fin 12 := ⟨a,by omega⟩
  have hc := budget_certificate af ha T (Finset.mem_powerset.mpr hsmall) (by dsimp [af]; omega)
  change ((2:ℚ)^a+1)/2^a * (244/243) * _ < 2 at hc
  have hUp : (∏ p ∈ U, ratio p) ≤ (24/23:ℚ)^(a-∑ p ∈ T, weight p) := by
    apply prod_le_pow_of_card (by norm_num) _ (by omega)
    intro p hp
    have hge : (23:ℚ) ≤ p := by exact_mod_cast large p hp
    have hpos : (0:ℚ) < p := by linarith
    exact ⟨by unfold ratio; positivity, (div_le_iff₀ hpos).mpr (by linarith)⟩
  have hparts : (∏ p ∈ P, ratio p) ≤ (∏ p ∈ T, ratio p)*(24/23:ℚ)^(a-∑ p ∈ T, weight p) := by
    rw [← Finset.prod_sdiff hT, mul_comm]
    exact mul_le_mul_of_nonneg_left hUp (Finset.prod_nonneg fun _ _ => by unfold ratio; positivity)
  have h3big : (243:ℚ) ≤ 3^e := by
    calc (243:ℚ) = 3^5 := by norm_num
         _ ≤ 3^e := pow_le_pow_right₀ (by norm_num) he
  have hefac : (1+(3:ℚ)^e)/3^e ≤ 244/243 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hpProd : 0 < ∏ p ∈ P, (p:ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast (hPr p hp).1.pos
  have hE : ((2:ℚ)^a+1)*(1+3^e)*(∏ p ∈ P, ((p:ℚ)+1)) =
      2^(a+1)*3^e*(∏ p ∈ P, (p:ℚ)) := by
    have heq := congrArg (fun k : ℕ => (k : ℚ)) E
    push_cast at heq
    exact heq
  have hratio : ((2:ℚ)^a+1)/2^a * ((1+3^e)/3^e)*(∏ p ∈ P, ratio p) = 2 := by
    simp only [ratio, Finset.prod_div_distrib]
    field_simp
    rw [pow_succ] at hE
    linarith only [hE]
  have hh := mul_le_mul (mul_le_mul_of_nonneg_left hefac (by positivity : 0 ≤ ((2:ℚ)^a+1)/2^a))
    hparts (Finset.prod_nonneg fun _ _ => by unfold ratio; positivity) (by positivity)
  linarith only [hc, hratio, hh]

end SmallBinary

namespace SevenForest

def selected : Finset ℕ := {5, 11, 17, 19, 23, 31, 37, 43, 47, 53, 61, 67, 71, 73, 101, 107, 127, 137, 191, 211, 257, 281, 283, 383, 401, 421, 431, 487, 641, 647, 761, 863, 971}

def den (c : ℕ) : ℕ :=
  if c ∈ selected then
    ([(5, 101998), (11, 358371), (17, 565383), (19, 231816), (23, 909998), (31, 531089), (37, 637498), (43, 2201427), (47, 1869998), (53, 1328946), (61, 4172856), (67, 3674998), (71, 2119998), (73, 5099999), (101, 5039999), (107, 5339999), (127, 6847998), (137, 2729999), (191, 20999999), (211, 3607141), (257, 15409999), (281, 5609999), (283, 8479999), (383, 7649999), (401, 44099999), (421, 25249999), (431, 8609999), (487, 29209999), (641, 38449999), (647, 19399999), (761, 68479998), (863, 43139999), (971, 87379999)] : List (ℕ × ℕ)).lookup c |>.getD (10000*(c-1))
  else 10000*(c-1)

def potential (c : ℕ) : ℚ := 1 + 10000 / (den c : ℚ)

def abund (c : ℕ) : ℚ := 1 + (c : ℚ)⁻¹

def box : Finset ℕ :=
  (((Finset.Icc 1 14).product (Finset.Icc 0 9)).image
      (fun ij : ℕ × ℕ => 2^ij.1 * 3^ij.2 - 1)).filter
    (fun p => 5 ≤ p ∧ p ≠ 7 ∧ (30000 < p ∨ p.Prime))

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem small_lower : ∀ c ∈ selected, 10000*(c-1) ≤ den c := by decide +kernel


end SevenForest

namespace SevenForest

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
  norm_num at hsub
  unfold potential
  rw [le_div_iff₀ (by linarith)]
  field_simp
  nlinarith


end SevenForest

namespace SevenForest

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem checked : ∀ c ∈ selected, ∀ k ∈ Finset.range (den c / (10000*c)+2),
    let p := 2*k*c-1
    k = 0 ∨ p = 7 ∨ den c * (den p + 10000*(p+1)) ≤ 10000*p*den p ∨
      ∃ d ∈ ({3,5,7,11,13,17,19,23,29,31,61}:Finset ℕ), 1<d ∧ d<p ∧ d ∣ p := by decide +kernel

private theorem small_check : ∀ c ∈ selected, ∀ k ∈ Finset.range (den c / (10000*c)+2),
    let p := 2*k*c-1
    5 ≤ c → p.Prime → p ≠ 7 →
      den c * (den p + 10000*(p+1)) ≤ 10000*p*den p := by
  intro c hc k hk
  let p := 2*k*c-1
  change 5 ≤ c → p.Prime → p ≠ 7 → _
  intro _ hpr h7
  rcases checked c hc k hk with h0 | hs | h | ⟨d,_,hd1,hdp,hdiv⟩
  · subst k
    exact (Nat.not_prime_zero (by
      simpa only [p, Nat.mul_zero, Nat.zero_mul, Nat.zero_sub] using hpr)).elim
  · exact (h7 hs).elim
  · exact h
  · rcases hpr.eq_one_or_self_of_dvd d hdiv with hd | hd <;> omega

theorem step {c p : ℕ} (hc : 5 ≤ c) (hp : p.Prime) (hp5 : 5 ≤ p) (hp7 : p ≠ 7)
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
    norm_num at hfr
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
  change 5 ≤ c → (2*k*c-1).Prime → 2*k*c-1 ≠ 7 → _ at hi
  rw [he] at hi
  have hi' : (den c : ℚ)*((den p : ℚ)+10000*((p:ℚ)+1)) ≤ 10000*(p:ℚ)*(den p : ℚ) := by
    exact_mod_cast hi hc hp hp7
  unfold abund potential
  field_simp
  nlinarith

end SevenForest

namespace SevenForest

private def rows : List (ℕ × ℕ) := [
  (5, 1317649366), (11, 1477545940), (17, 1592131215), (23, 1679610993),
  (31, 1766437971), (47, 1813668944), (53, 1861794036), (71, 1896922234),
  (107, 1918235968), (127, 1936163408), (191, 1947227199), (383, 1954863385),
  (431, 1961674756), (647, 1965719447), (863, 1968453411), (971, 1970706162),
  (1151, 1974133478), (2591, 1975657906), (4373, 1976561684), (6143, 1977205306),
  (6911, 1977777580), (8191, 1978260554), (8747, 1978712935), (13121, 1979014569),
  (15551, 1979269105), (23327, 1979438810), (27647, 1979582009), (31103, 1979709306),
  (34991, 1979822465), (36863, 1979929884), (39365, 1980030480), (41471, 1980125973),
  (46655, 1980210859), (49151, 1980291438), (52487, 1980366898), (55295, 1980438529),
  (62207, 1980502203), (69983, 1980558804), (73727, 1980612532), (78731, 1980662847),
  (82943, 1980710608), (93311, 1980753063), (104975, 1980790801), (110591, 1980826624),
  (124415, 1980858467), (139967, 1980886772), (147455, 1980913640), (157463, 1980938801),
  (165887, 1980962685), (186623, 1980983915), (209951, 1981002787), (221183, 1981020700),
  (248831, 1981036623), (279935, 1981050777), (314927, 1981063359), (331775, 1981075302),
  (373247, 1981085918), (419903, 1981095354), (442367, 1981104311), (497663, 1981112273),
  (559871, 1981119351), (629855, 1981125642), (663551, 1981131614), (746495, 1981136922),
  (839807, 1981141641), (995327, 1981145622), (1119743, 1981149161), (1259711, 1981152307),
  (1327103, 1981155293), (1492991, 1981157947), (1679615, 1981160307), (1990655, 1981162298),
  (2239487, 1981164068), (2519423, 1981165641), (2985983, 1981166968), (3359231, 1981168148),
  (3981311, 1981169144), (4478975, 1981170029), (5038847, 1981170816), (5971967, 1981171480),
  (6718463, 1981172070), (8957951, 1981172513), (10077695, 1981172907), (11943935, 1981173239),
  (13436927, 1981173534), (17915903, 1981173756), (20155391, 1981173953), (26873855, 1981174101),
  (35831807, 1981174212), (40310783, 1981174311), (53747711, 1981174385), (80621567, 1981174435),
  (107495423, 1981174472), (161243135, 1981174497), (322486271, 1981174510)]

private def valid : ℕ → List (ℕ × ℕ) → Bool
  | s, [] => decide (s ≤ 1981200000)
  | s, (p,b)::t =>
    decide (5 ≤ p ∧ s*(p+1)*(den p+10000) ≤ b*p*den p) && valid b t

private theorem valid_le {s : ℕ} {t : List (ℕ × ℕ)} (hv : valid s t = true) :
    (s : ℚ) * (t.map (fun z => abund z.1 * potential z.1)).prod ≤ 1981200000 := by
  induction t generalizing s with
  | nil =>
    have hs : s ≤ 1981200000 := of_decide_eq_true hv
    simpa using (show (s:ℚ) ≤ 1981200000 by exact_mod_cast hs)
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
private theorem cover_numeric : ∀ i ∈ Finset.Icc 1 14, ∀ j ∈ Finset.Icc 0 9,
    let p : ℕ := 2^i*3^j-1
    p < 5 ∨ p = 7 ∨ p ∈ rows.map Prod.fst ∨
      (p ≤ 30000 ∧ ∃ d ∈ ({3,5,7,11,13,17,23,29,31,37,71,107}:Finset ℕ),
        1 < d ∧ d < p ∧ d ∣ p) := by decide +kernel

private theorem cover : box ⊆ (rows.map Prod.fst).toFinset := by
  intro p hp
  obtain ⟨hh,h5,h7,hsmall⟩ := Finset.mem_filter.mp hp
  obtain ⟨⟨i,j⟩,hij,hp⟩ := Finset.mem_image.mp hh
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
  change 2^i*3^j-1=p at hp
  have hn := cover_numeric i hi j hj
  change 2^i*3^j-1 < 5 ∨ _ at hn
  rw [hp] at hn
  rcases hn with h | h | h | ⟨h, d,_,hd,hlt,hdiv⟩
  · omega
  · exact (h7 h).elim
  · exact List.mem_toFinset.mpr h
  · rcases hsmall with hl | hpr
    · omega
    · rcases hpr.eq_one_or_self_of_dvd d hdiv with he | he <;> omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem distinct : (rows.map Prod.fst).Nodup := by decide +kernel

theorem box_bound : (∏ p ∈ box, abund p * potential p) ≤ (19812:ℚ)/10000 := by
  have hA (p : ℕ) : 1 ≤ abund p * potential p := by
    apply one_le_mul_of_one_le_of_one_le _ (potential_one p)
    unfold abund
    exact le_add_of_nonneg_right (by positivity)
  have hs := Finset.prod_le_prod_of_subset_of_one_le cover (fun p _ => zero_le_one.trans (hA p))
    (fun p _ _ => hA p)
  rw [List.prod_toFinset _ distinct,List.map_map] at hs
  change (∏ p ∈ box, abund p * potential p) ≤ (rows.map (fun z => abund z.1*potential z.1)).prod at hs
  have hv := valid_le numeric
  change (1000000000:ℚ) * (rows.map (fun z => abund z.1*potential z.1)).prod ≤ 1981200000 at hv
  exact hs.trans (by linarith)

end SevenForest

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

namespace SmallPrime

open SevenForest (abund)

private def pot (p : ℕ) : ℚ :=
  if p=7 then 219/200 else if p=13 then 127/125 else if p=103 then 201/200
  else SevenForest.potential p

private theorem pot_le (p : ℕ) : pot p ≤ SevenForest.potential p := by
  by_cases h7 : p=7
  · subst p; decide +kernel
  by_cases h13 : p=13
  · subst p; decide +kernel
  by_cases h103 : p=103
  · subst p; decide +kernel
  simp [pot,h7,h13,h103]

private theorem pot_one (p : ℕ) : 1 ≤ pot p := by
  unfold pot
  split_ifs <;> first | exact SevenForest.potential_one _ | norm_num

private theorem edge_bound {p : ℕ} (h5 : 5 ≤ p) :
    abund p * pot p ≤ ((p:ℚ)+1)/((p:ℚ)-1) := by
  have hp : (5:ℚ) ≤ p := by exact_mod_cast h5
  calc
    _ ≤ abund p * ((p:ℚ)/((p:ℚ)-1)) :=
      mul_le_mul_of_nonneg_left ((pot_le p).trans (SevenForest.upper h5))
        (by unfold abund; positivity)
    _ = _ := by unfold abund; field_simp

private theorem step {c p : ℕ} (hc : 5 ≤ c) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hd : 2*c ∣ p+1) : abund p * pot p ≤ pot c := by
  have hpc := Nat.le_of_dvd (by omega : 0<p+1) hd
  have h7p : p ≠ 7 := by omega
  have raw := edge_bound hp5
  have hpQ : (5:ℚ) ≤ p := by exact_mod_cast hp5
  by_cases h7 : c=7
  · subst c
    by_cases he : p=13
    · subst p; decide +kernel
    have h14 : 14 ∣ p+1 := hd
    have hbig : 27 ≤ p := by omega
    have hQ : (27:ℚ) ≤ p := by exact_mod_cast hbig
    apply raw.trans
    change ((p:ℚ)+1)/((p:ℚ)-1) ≤ 219/200
    rw [div_le_iff₀ (by linarith)]
    linarith
  by_cases h13 : c=13
  · subst c
    by_cases he : p=103
    · subst p; decide +kernel
    have h26 : 26 ∣ p+1 := hd
    have h25 : p≠25 := fun h => (by decide : ¬ Nat.Prime 25) (h ▸ hp)
    have h51 : p≠51 := fun h => (by decide : ¬ Nat.Prime 51) (h ▸ hp)
    have h77 : p≠77 := fun h => (by decide : ¬ Nat.Prime 77) (h ▸ hp)
    have hbig : 129 ≤ p := by omega
    have hQ : (129:ℚ) ≤ p := by exact_mod_cast hbig
    apply raw.trans
    change ((p:ℚ)+1)/((p:ℚ)-1) ≤ 127/125
    rw [div_le_iff₀ (by linarith)]
    linarith
  by_cases h103 : c=103
  · subst c
    have h206 : 206 ∣ p+1 := hd
    have h205 : p≠205 := fun h => (by norm_num : ¬ Nat.Prime 205) (h ▸ hp)
    have hbig : 411 ≤ p := by omega
    have hQ : (411:ℚ) ≤ p := by exact_mod_cast hbig
    apply raw.trans
    change ((p:ℚ)+1)/((p:ℚ)-1) ≤ 201/200
    rw [div_le_iff₀ (by linarith)]
    linarith
  rw [show pot c = SevenForest.potential c by simp [pot,h7,h13,h103]]
  exact (mul_le_mul_of_nonneg_left (pot_le p) (by unfold abund; positivity)).trans
    (SevenForest.step hc hp hp5 h7p hd)

open OMA.R_Erdos1052_erdos_1052_R2
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3

private theorem charge (P F : Finset ℕ) (hF : F ⊆ P) (child : ℕ → ℕ)
    (hinj : Set.InjOn child (↑(P \ F) : Set ℕ))
    (hchild : ∀ p ∈ P \ F, child p ∈ P ∧ abund p * pot p ≤ pot (child p)) :
    (∏ p ∈ P, abund p) ≤ ∏ p ∈ F, abund p * pot p := by
  classical
  let N := P \ F
  have hsub : N.image child ⊆ P := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    exact (hchild p hp).1
  have hpot (p : ℕ) : 0 ≤ pot p := le_trans zero_le_one (pot_one p)
  have hb (p : ℕ) : 0 ≤ abund p * pot p :=
    mul_nonneg (by unfold abund; positivity) (hpot p)
  have hcap : (∏ p ∈ N, abund p*pot p) ≤ ∏ p ∈ P, pot p := calc
    _ ≤ ∏ p ∈ N, pot (child p) := Finset.prod_le_prod (fun p _ => hb p) (fun p hp => (hchild p hp).2)
    _ = ∏ c ∈ N.image child, pot c := (Finset.prod_image hinj).symm
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le hsub (fun p _ => hpot p) (fun p _ _ => pot_one p)
  have H := mul_le_mul_of_nonneg_right hcap (Finset.prod_nonneg (s := F) (fun p _ => hb p))
  have he : (∏ p ∈ N, abund p*pot p)*(∏ p ∈ F, abund p*pot p) =
      (∏ p ∈ P, abund p)*(∏ p ∈ P, pot p) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_sdiff hF
  rw [he, mul_comm (∏ p ∈ P, pot p)] at H
  exact (le_of_mul_le_mul_right H (Finset.prod_pos (fun p _ => lt_of_lt_of_le zero_lt_one (pot_one p))))

private theorem reduce {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) :
    let P := (n.primeFactors.erase 2).erase 3
    ∃ F ⊆ P, (∀ p ∈ F, p.Prime ∧ 5 ≤ p ∧ 
      ∃ i j : ℕ, 1 ≤ i ∧ p+1 = 2^i*3^j) ∧
      (∏ p ∈ P, abund p) ≤ ∏ p ∈ F, abund p * pot p := by
  classical
  let S : Finset ℕ := {3}
  have hS (p : ℕ) : p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n := by
    simpa [S] using (hu p).symm
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
  have hPeq : P = (n.primeFactors.erase 2).erase 3 := by ext p; simp [P,S, and_comm]
  let F := P.filter (fun p => ∀ c ∈ P, ¬ c ∣ p+1)
  have hF : F ⊆ P := Finset.filter_subset _ _
  have hpdata {p : ℕ} (hp : p ∈ P) :
      p ∈ n.primeFactors ∧ p.Prime ∧ 5 ≤ p ∧ n.factorization p = 1 := by
    obtain ⟨he,hns⟩ := Finset.mem_filter.mp hp
    obtain ⟨h2,hm⟩ := Finset.mem_erase.mp he
    have hpr := Nat.prime_of_mem_primeFactors hm
    have hpos := hpr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hm)
    have h3 : p ≠ 3 := by simpa [S] using hns
    have hf : 5 ≤ p := by
      by_contra! h
      interval_cases p <;> contradiction
    refine ⟨hm,hpr,hf,?_⟩
    by_contra h
    exact hns ((hS p).mpr ⟨hpr,h2,(hpr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  have smooth (p : ℕ) (hp : p ∈ F) : ∃ i j : ℕ, 1 ≤ i ∧ p+1 = 2^i*3^j := by
    obtain ⟨hpP,hterm⟩ := Finset.mem_filter.mp hp
    obtain ⟨hm,hpr,hp5,he⟩ := hpdata hpP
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
    smooth p hp⟩,charge P F hF child hinj ?_⟩
  intro p hp
  obtain ⟨hc,hd⟩ := hcdata hp
  obtain ⟨_,hcp,hc5,_⟩ := hpdata hc
  obtain ⟨_,hpp,hp5,_⟩ := hpdata (Finset.mem_sdiff.mp hp).1
  have hcop : (2 : ℕ).Coprime (child p) := (Nat.coprime_two_right.mpr (hcp.odd_of_ne_two (by omega))).symm
  have heven := ((hpp.odd_of_ne_two (by omega)).add_odd odd_one).two_dvd
  exact ⟨hc,step hc5 hpp hp5 (hcop.mul_dvd_of_dvd_of_dvd heven hd)⟩


open SevenForest in
private theorem terminal_bound (F : Finset ℕ)
    (hF : ∀ p ∈ F, p.Prime ∧ 5 ≤ p ∧ p ≠ 7 ∧
        ∃ i j : ℕ, 1 ≤ i ∧ p+1 = 2^i*3^j) :
    (∏ p ∈ F, abund p * potential p) ≤ (19812:ℚ)/10000 * (1001/1000) := by
  classical
  let T := F.filter (fun p => p ∈ box)
  have hT : T ⊆ F := Finset.filter_subset _ _
  have hsub : T ⊆ box := fun p hp => (Finset.mem_filter.mp hp).2
  have hA (p : ℕ) : 1 ≤ abund p * potential p := by
    apply one_le_mul_of_one_le_of_one_le _ (potential_one p)
    unfold abund
    exact le_add_of_nonneg_right (by positivity)
  have hsmall := (Finset.prod_le_prod_of_subset_of_one_le hsub (fun p _ => zero_le_one.trans (hA p))
    (fun p _ _ => hA p)).trans box_bound
  have hlarge := outside_box (F \ T) (by
    intro p hp
    obtain ⟨hf,ht⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpr,h5,h7,i,j,hi,he⟩ := hF p hf
    refine ⟨h5,i,j,hi,he,?_⟩
    by_contra! h
    apply ht
    refine Finset.mem_filter.mpr ⟨hf,Finset.mem_filter.mpr ⟨?_,h5,h7,Or.inr hpr⟩⟩
    refine Finset.mem_image.mpr ⟨(i,j),Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hi,h.1⟩,
      Finset.mem_Icc.mpr ⟨Nat.zero_le _,h.2⟩⟩,?_⟩
    dsimp
    omega)
  have hlargeQ : (∏ p ∈ F \ T, (((p:ℚ)+1)/((p:ℚ)-1))) ≤ (1001:ℚ)/1000 := by
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact hlarge
  have hup (p : ℕ) (hp : p ∈ F \ T) : abund p * potential p ≤ ((p:ℚ)+1)/((p:ℚ)-1) := by
    have h5 := (hF p (Finset.mem_sdiff.mp hp).1).2.1
    have h5' : (5 : ℚ) ≤ p := by exact_mod_cast h5
    calc
      _ ≤ abund p * ((p:ℚ)/((p:ℚ)-1)) := mul_le_mul_of_nonneg_left (upper h5) (by unfold abund; positivity)
      _ = _ := by unfold abund; field_simp
  rw [← Finset.prod_sdiff hT]
  apply (mul_le_mul_of_nonneg_right ((Finset.prod_le_prod (fun p _ => zero_le_one.trans (hA p)) hup).trans hlargeQ)
      (Finset.prod_nonneg (fun p _ => zero_le_one.trans (hA p)))).trans
  rw [mul_comm (1001/1000 : ℚ)]
  exact mul_le_mul_of_nonneg_right hsmall (by norm_num)

private def triples : Finset (Finset ℕ) :=
  {{11,17,23},{11,17,31},{11,23,31}}

private theorem padding_weight : ∀ X ∈ triples, (1243/1000:ℚ) ≤
    ∏ p ∈ X, abund p * SevenForest.potential p := by decide +kernel

private theorem padding_smooth : ∀ X ∈ triples, ∀ p ∈ X,
    p.Prime ∧ 5 ≤ p ∧ p ≠ 7 ∧
    ∃ i ∈ Finset.range 6, ∃ j ∈ Finset.range 3, 1 ≤ i ∧ p+1=2^i*3^j := by decide +kernel

private theorem missing_bound {F X : Finset ℕ} (ht : X ∈ triples) (hd : Disjoint X F)
    (hf : ∀ p ∈ F, p.Prime ∧ 5 ≤ p ∧ ∃ i j : ℕ, 1 ≤ i ∧ p+1=2^i*3^j) :
    (∏ p ∈ F, abund p * pot p) ≤ (1997:ℚ)/1000 := by
  classical
  let G := F.erase 7
  let w := fun p => abund p * SevenForest.potential p
  let v := fun p => abund p * pot p
  have hv (p : ℕ) : 1 ≤ v p := one_le_mul_of_one_le_of_one_le
    (by unfold abund; exact le_add_of_nonneg_right (by positivity)) (pot_one p)
  have hw (p : ℕ) : v p ≤ w p :=
    mul_le_mul_of_nonneg_left (pot_le p) (by unfold abund; positivity)
  have hdis : Disjoint X G := hd.mono_right (Finset.erase_subset _ _)
  have hall := terminal_bound (X ∪ G) (by
    intro p hp
    rcases Finset.mem_union.mp hp with hx | hg
    · obtain ⟨hpr,h5,h7,i,_,j,_,hi,he⟩ := padding_smooth X ht p hx
      exact ⟨hpr,h5,h7,i,j,hi,he⟩
    · obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hg
      obtain ⟨hpr,h5,hform⟩ := hf p hm
      exact ⟨hpr,h5,hne,hform⟩)
  change (∏ p ∈ X ∪ G, w p) ≤ _ at hall
  rw [Finset.prod_union hdis] at hall
  have hG : (0:ℚ) ≤ ∏ p ∈ G, w p := Finset.prod_nonneg
    (fun p _ => zero_le_one.trans ((hv p).trans (hw p)))
  have cap := (mul_le_mul_of_nonneg_right (padding_weight X ht) hG).trans hall
  have hcomp : (∏ p ∈ F, v p) ≤ v 7 * ∏ p ∈ G, w p := by
    calc
      _ ≤ ∏ p ∈ insert 7 G, v p := Finset.prod_le_prod_of_subset_of_one_le (by
        intro q hq
        by_cases he : q=7
        · simp [he]
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he,hq⟩))
        (fun p _ => zero_le_one.trans (hv p)) (fun p _ _ => hv p)
      _ = v 7 * ∏ p ∈ G, v p := Finset.prod_insert (Finset.notMem_erase _ _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.prod_le_prod
        (fun p _ => zero_le_one.trans (hv p)) (fun p _ => hw p)) (zero_le_one.trans (hv 7))
  have hseven : v 7 = (8/7:ℚ)*(219/200) := by decide +kernel
  rw [hseven] at hcomp
  change (∏ p ∈ F, v p) ≤ _
  linarith only [hcomp,cap]


private theorem hits {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (ha : 10 ≤ n.factorization 2) (he : 10 ≤ n.factorization 3)
    {X : Finset ℕ} (ht : X ∈ triples) : ∃ p ∈ X, p ∣ n := by
  classical
  by_contra! hx
  let O := n.primeFactors.erase 2
  let P := O.erase 3
  let term := fun p : ℕ => 1 + ((p : ℚ)^n.factorization p)⁻¹
  obtain ⟨F,hsub,hF,hcharge⟩ := reduce hn hu
  have hd : Disjoint X F := Finset.disjoint_left.mpr (fun {p} hp hf =>
    hx p hp (Nat.dvd_of_mem_primeFactors <| Finset.mem_of_mem_erase <| Finset.mem_of_mem_erase (hsub hf)))
  have hP : (∏ p ∈ P, abund p) ≤ (1997:ℚ)/1000 := hcharge.trans (missing_bound ht hd hF)
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have h3 : 3 ∈ O := by
    refine Finset.mem_erase.mpr ⟨by decide,?_⟩
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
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
  have hb2 : term 2 ≤ 1025/1024 := by
    have hi := inv_anti₀ (by norm_num : (0 : ℚ) < 2^10)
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

/-- If eleven is absent, at least two of seventeen, twenty-three and
thirty-one divide the unitary perfect number. -/
theorem small_prime_alternatives {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (he : 10 ≤ n.factorization 3) :
    11 ∣ n ∨ (17 ∣ n ∧ 23 ∣ n) ∨ (17 ∣ n ∧ 31 ∣ n) ∨ (23 ∣ n ∧ 31 ∣ n) := by
  have ha : 10 ≤ n.factorization 2 := by
    have := SmallBinary.twelve_le_binary hn hu (by omega)
    omega
  have h1 := hits hn hu ha he (X := {11,17,23}) (by decide)
  have h2 := hits hn hu ha he (X := {11,17,31}) (by decide)
  have h3 := hits hn hu ha he (X := {11,23,31}) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton, or_and_right,
    exists_or, exists_eq_left] at h1 h2 h3
  tauto

end SmallPrime
