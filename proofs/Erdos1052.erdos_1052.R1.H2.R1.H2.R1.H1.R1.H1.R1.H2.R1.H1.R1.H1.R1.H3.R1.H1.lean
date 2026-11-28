import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1

/-! # The singleton repeated odd prime 65537 is impossible in this branch -/

namespace SingletonGaps

def configuration : Fin 8 → ℕ × ℕ × ℕ := ![
  (223, 3000000, 1769281), (607, 16000000, 0), (3967, 3300000, 2031103),
  (16381, 33000000, 0), (1769281, 14154247, 0), (2031103, 16248823, 0),
  (524287, 16777183, 1048573), (1048573, 2147477503, 0)]

def cofactor : Fin 5 → ℕ := ![1, 223, 607, 3967, 16381]

def divisors : ℕ := 3 * 5 * 7 * 11 * 13 * 19 * 29 * 233

theorem limits : ∀ i : Fin 8, let (c, B, _) := configuration i
    B < 2 * c * 32768 ∧ B < 2 * c * 49729 ∧ Nat.Coprime 2 c ∧ 0 < c := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem table : ∀ (i : Fin 8) (j : Fin 5) (e : Fin 15), let (c, B, x) := configuration i
    let u := cofactor j
    let p := 2 * c * (2 ^ e.val * u) - 1
    (u ≠ 1 ∧ u ≤ c) ∨ p < 68378 ∨ B ≤ p ∨ p = x ∨ p = 126943 ∨ p = 131071 ∨ ¬ p.Coprime divisors := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

theorem parent_gap (i : Fin 8) {c B x p : ℕ} (hc : configuration i = (c, B, x))
    (hp : p.Prime) (hP : 68378 ≤ p) (hd : c ∣ p + 1) (hsq : ¬ c * c ∣ p + 1)
    (he126 : p ≠ 126943) (he131 : p ≠ 131071)
    (hclass : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      r = 223 ∨ r = 607 ∨ r = 3967 ∨ r = 16381 ∨ 65537 ≤ r)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r < 65537 → r ∣ p + 1 → c ≤ r) :
    p = x ∨ B ≤ p := by
  by_contra! hcon
  have hlim := limits i
  rw [hc] at hlim
  obtain ⟨hB1, hB2, hcop, hcpos⟩ := hlim
  have h2 : 2 ∣ p + 1 := by rcases hp.eq_two_or_odd with h | h <;> omega
  obtain ⟨j, hj⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd
  have hj0 : j ≠ 0 := by rintro rfl; omega
  obtain ⟨e, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hj0
  have h1e := Nat.one_le_two_pow (n := e)
  have hu1 := hu.pos
  have hleu : u ≤ 2 ^ e * u := Nat.le_mul_of_pos_left _ (by omega)
  have hlee : 2 ^ e ≤ 2 ^ e * u := Nat.le_mul_of_pos_right _ hu1
  have huh : u < 49729 := by
    by_contra! he
    have := Nat.mul_le_mul_left (2*c) (he.trans hleu)
    omega
  have heh : e < 15 := by
    by_contra! he
    have he' : 32768 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide : 0 < 2) he
    have := Nat.mul_le_mul_left (2*c) (he'.trans hlee)
    omega
  have hud : u ∣ p + 1 := ⟨2 * c * 2 ^ e, by rw [hj]; ring⟩
  have hex : ∃ v : Fin 5, u = cofactor v ∧ (u = 1 ∨ c < u) := by
    by_cases h1 : u = 1
    · exact ⟨0, h1, Or.inl h1⟩
    have hodd : ¬ 2 ∣ u := hu.not_two_dvd_nat
    have hmf := Nat.minFac_prime h1
    have hmf2 : u.minFac ≠ 2 := fun h => hodd (h ▸ Nat.minFac_dvd u)
    have hr := hclass _ hmf hmf2 ((Nat.minFac_dvd u).trans hud)
    have hmfl : 223 ≤ u.minFac := by omega
    have hup : u.Prime := by
      by_contra h
      have hh := Nat.minFac_sq_le_self hu1 h
      have hsq' := Nat.pow_le_pow_left hmfl 2
      norm_num at hsq'
      omega
    have hne : u ≠ c := by
      rintro rfl
      exact hsq ⟨2 * 2 ^ e, by rw [hj]; ring⟩
    have hu2 : u ≠ 2 := by rintro rfl; exact hodd (dvd_refl 2)
    have hu_gt : c < u := lt_of_le_of_ne (hmin u hup hu2 (by omega) hud) hne.symm
    rcases hclass _ hup hu2 hud with h | h | h | h | h
    · exact ⟨1, h, Or.inr hu_gt⟩
    · exact ⟨2, h, Or.inr hu_gt⟩
    · exact ⟨3, h, Or.inr hu_gt⟩
    · exact ⟨4, h, Or.inr hu_gt⟩
    · omega
  obtain ⟨v, hv, hvc⟩ := hex
  have htab := table i v ⟨e, heh⟩
  rw [hc] at htab
  change (cofactor v ≠ 1 ∧ cofactor v ≤ c) ∨ _ at htab
  rw [← hv] at htab
  have heq : 2 * c * (2 ^ e * u) - 1 = p := by omega
  simp only at htab
  rw [heq] at htab
  rcases htab with h | h | h | h | h | h | h
  · omega
  · omega
  · omega
  · omega
  · exact he126 h
  · exact he131 h
  · apply h
    have hsmall (r : ℕ) (hr : 0 < r) (hrp : r < p) : p.Coprime r :=
      hp.coprime_iff_not_dvd.mpr fun hd' => hrp.not_ge (Nat.le_of_dvd hr hd')
    unfold divisors
    repeat' apply Nat.Coprime.mul_right
    all_goals exact hsmall _ (by omega) (by omega)

end SingletonGaps

namespace SingletonWeights

def lower (q : ℕ) : ℚ := 1 + 1 / (q : ℚ)

def upper (q : ℕ) : ℚ := ((q : ℚ) + 1) / ((q : ℚ) - 1)

def weight (c : ℕ) : ℚ :=
  if c = 3 then 16384001024 / 9711999393 else
  if c = 5 then 4096000256 / 3237333131 else
  if c = 7 then 8124416 / 7077123 else
  if c = 19 then 10240000640 / 9711999393 else
  if c = 31 then 8388608 / 8124411 else
  if c = 127 then 1 / 1 else
  if c = 223 then 7108864 / 7077123 else
  if c = 607 then 9728000608 / 9711999393 else
  if c = 3967 then 8126464 / 8124411 else
  if c = 8191 then 540672016384 / 540572983619 else
  if c = 16381 then 540606016382 / 540572983619 else
  if c = 131071 then 1 / 1 else
  if c = 524287 then 1073741824 / 1073738751 else
  if c = 1048573 then 1073739776 / 1073738751 else
  if c = 1769281 then 7077128 / 7077123 else
  if c = 2031103 then 8124416 / 8124411 else
  upper c

theorem upper_antitone {B p : ℕ} (hB : 2 ≤ B) (hp : B ≤ p) : upper p ≤ upper B := by
  have hq : (2 : ℚ) ≤ B := by exact_mod_cast hB
  have hpq : (B : ℚ) ≤ p := by exact_mod_cast hp
  unfold upper
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem bounds {p : ℕ} (hp : 2 ≤ p) (h127 : p ≠ 127) (h131 : p ≠ 131071) :
    lower p ≤ weight p ∧ weight p ≤ upper p := by
  by_cases e3 : p = 3
  · subst p; norm_num [lower, upper, weight]
  by_cases e5 : p = 5
  · subst p; norm_num [lower, upper, weight]
  by_cases e7 : p = 7
  · subst p; norm_num [lower, upper, weight]
  by_cases e19 : p = 19
  · subst p; norm_num [lower, upper, weight]
  by_cases e31 : p = 31
  · subst p; norm_num [lower, upper, weight]
  by_cases e223 : p = 223
  · subst p; norm_num [lower, upper, weight]
  by_cases e607 : p = 607
  · subst p; norm_num [lower, upper, weight]
  by_cases e3967 : p = 3967
  · subst p; norm_num [lower, upper, weight]
  by_cases e8191 : p = 8191
  · subst p; norm_num [lower, upper, weight]
  by_cases e16381 : p = 16381
  · subst p; norm_num [lower, upper, weight]
  by_cases e524287 : p = 524287
  · subst p; norm_num [lower, upper, weight]
  by_cases e1048573 : p = 1048573
  · subst p; norm_num [lower, upper, weight]
  by_cases e1769281 : p = 1769281
  · subst p; norm_num [lower, upper, weight]
  by_cases e2031103 : p = 2031103
  · subst p; norm_num [lower, upper, weight]
  rw [show weight p = upper p by simp [weight, e3, e5, e7, e19, e31, h127, e223, e607, e3967, e8191, e16381, h131, e524287, e1048573, e1769281, e2031103]]
  refine ⟨?_, le_rfl⟩
  have hpq : (2 : ℚ) ≤ p := by exact_mod_cast hp
  unfold lower upper
  rw [le_div_iff₀ (by linarith)]
  have hpos : 0 < (p : ℚ) := by linarith
  field_simp
  nlinarith

theorem edge {p c : ℕ} (hp : 2 ≤ p) (h127 : c ≠ 127) (h131 : c ≠ 131071)
    (hbound : weight p ≤ upper p) (hneq : weight c ≠ upper c)
    (f3 : c = 3 → p = 5)
    (f5 : c = 5 → p = 19)
    (f7 : c = 7 → p = 223)
    (f19 : c = 19 → p = 607)
    (f31 : c = 31 → p = 3967)
    (f8191 : c = 8191 → p = 16381)
    (g223 : c = 223 → p = 1769281 ∨ 3000000 ≤ p)
    (g607 : c = 607 → p = 0 ∨ 16000000 ≤ p)
    (g3967 : c = 3967 → p = 2031103 ∨ 3300000 ≤ p)
    (g16381 : c = 16381 → p = 0 ∨ 33000000 ≤ p)
    (g1769281 : c = 1769281 → p = 0 ∨ 14154247 ≤ p)
    (g2031103 : c = 2031103 → p = 0 ∨ 16248823 ≤ p)
    (g524287 : c = 524287 → p = 1048573 ∨ 16777183 ≤ p)
    (g1048573 : c = 1048573 → p = 0 ∨ 2147477503 ≤ p)
    : lower c * weight p ≤ weight c := by
  by_cases e3 : c = 3
  · rw [f3 e3, e3]; norm_num [lower, upper, weight]
  by_cases e5 : c = 5
  · rw [f5 e5, e5]; norm_num [lower, upper, weight]
  by_cases e7 : c = 7
  · rw [f7 e7, e7]; norm_num [lower, upper, weight]
  by_cases e19 : c = 19
  · rw [f19 e19, e19]; norm_num [lower, upper, weight]
  by_cases e31 : c = 31
  · rw [f31 e31, e31]; norm_num [lower, upper, weight]
  by_cases e8191 : c = 8191
  · rw [f8191 e8191, e8191]; norm_num [lower, upper, weight]
  by_cases e223 : c = 223
  · rcases g223 e223 with h | h
    · rw [e223, h]; norm_num [lower, upper, weight]
    · have hv := hbound.trans (upper_antitone (by decide : 2 ≤ 3000000) h)
      rw [e223]
      exact (mul_le_mul_of_nonneg_left hv (by norm_num [lower])).trans (by norm_num [lower, upper, weight])
  by_cases e607 : c = 607
  · rcases g607 e607 with h | h
    · omega
    · have hv := hbound.trans (upper_antitone (by decide : 2 ≤ 16000000) h)
      rw [e607]
      exact (mul_le_mul_of_nonneg_left hv (by norm_num [lower])).trans (by norm_num [lower, upper, weight])
  by_cases e3967 : c = 3967
  · rcases g3967 e3967 with h | h
    · rw [e3967, h]; norm_num [lower, upper, weight]
    · have hv := hbound.trans (upper_antitone (by decide : 2 ≤ 3300000) h)
      rw [e3967]
      exact (mul_le_mul_of_nonneg_left hv (by norm_num [lower])).trans (by norm_num [lower, upper, weight])
  by_cases e16381 : c = 16381
  · rcases g16381 e16381 with h | h
    · omega
    · have hv := hbound.trans (upper_antitone (by decide : 2 ≤ 33000000) h)
      rw [e16381]
      exact (mul_le_mul_of_nonneg_left hv (by norm_num [lower])).trans (by norm_num [lower, upper, weight])
  by_cases e1769281 : c = 1769281
  · rcases g1769281 e1769281 with h | h
    · omega
    · have hv := hbound.trans (upper_antitone (by decide : 2 ≤ 14154247) h)
      rw [e1769281]
      exact (mul_le_mul_of_nonneg_left hv (by norm_num [lower])).trans (by norm_num [lower, upper, weight])
  by_cases e2031103 : c = 2031103
  · rcases g2031103 e2031103 with h | h
    · omega
    · have hv := hbound.trans (upper_antitone (by decide : 2 ≤ 16248823) h)
      rw [e2031103]
      exact (mul_le_mul_of_nonneg_left hv (by norm_num [lower])).trans (by norm_num [lower, upper, weight])
  by_cases e524287 : c = 524287
  · rcases g524287 e524287 with h | h
    · rw [e524287, h]; norm_num [lower, upper, weight]
    · have hv := hbound.trans (upper_antitone (by decide : 2 ≤ 16777183) h)
      rw [e524287]
      exact (mul_le_mul_of_nonneg_left hv (by norm_num [lower])).trans (by norm_num [lower, upper, weight])
  by_cases e1048573 : c = 1048573
  · rcases g1048573 e1048573 with h | h
    · omega
    · have hv := hbound.trans (upper_antitone (by decide : 2 ≤ 2147477503) h)
      rw [e1048573]
      exact (mul_le_mul_of_nonneg_left hv (by norm_num [lower])).trans (by norm_num [lower, upper, weight])
  exact False.elim (hneq (by simp [weight, e3, e5, e7, e19, e31, h127, e223, e607, e3967, e8191, e16381, h131, e524287, e1048573, e1769281, e2031103]))

theorem final_bound :
    281474976710657 / 281474976710656 * (weight 3 * weight 7 * weight 31 * weight 127) *
      (weight 8191 * weight 131071 * weight 524287 * (536870912 / 536870911)) *
      ((1 + 1 / (125000 * 5000)) *
      (1 / (1 - (2 / (3 * 65537 - 2) + 2 / (65537 * 65536))))) < 2 := by
  norm_num [weight, lower, upper]

end SingletonWeights

namespace SingletonPath

def small : Fin 10 → ℕ := ![3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381]

theorem not_small_parent : ∀ (i : Fin 8) (j : Fin 10),
    ¬ (SingletonGaps.configuration i).1 ∣ small j + 1 := by decide

set_option maxHeartbeats 1000000 in
theorem edges {m K K' : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ ({65537} : Finset ℕ))
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hPN : ∀ q ∈ P, q ≠ 65537)
    (m5 : 5 ∈ P) (m19 : 19 ∈ P) (m223 : 223 ∈ P) (m607 : 607 ∈ P)
    (m3967 : 3967 ∈ P) (m16381 : 16381 ∈ P) (h126 : 126943 ∉ P) (h131 : 131071 ∉ P)
    (hsmall : ∀ q ∈ P, q < 68378 → q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨
      q=223 ∨ q=607 ∨ q=3967 ∨ q=8191 ∨ q=16381) :
    ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({65537} : Finset ℕ) → r ∣ p + 1 → c ≤ r) →
      SingletonWeights.weight c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * SingletonWeights.weight p ≤ SingletonWeights.weight c := by
  obtain ⟨S1, _, S2, _, _, S4b, _, _⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.facts hP hK E
  have h127 : 127 ∉ P := fun h => by have := hsmall 127 h (by decide); omega
  have exc {p : ℕ} (hp : p ∈ P) {r : ℕ} (h : r ∉ P) : p ≠ r := by
    rintro rfl; exact h hp
  have sat {r q : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hr65 : r ≠ 65537)
      (hq : q ∈ P) (hd : r ∣ q + 1) (p : ℕ) (hp : p ∈ P) (hpd : r ∣ p + 1) : p = q :=
    S2 r hr hr2 (by simpa using hr65) p hp q hq hpd hd
  have f3 := sat (by decide : Nat.Prime 3) (by decide) (by decide) m5 (by decide)
  have f5 := sat (by decide : Nat.Prime 5) (by decide) (by decide) m19 (by decide)
  have f7 := sat (by decide : Nat.Prime 7) (by decide) (by decide) m223 (by decide)
  have f19 := sat (by decide : Nat.Prime 19) (by decide) (by decide) m607 (by decide)
  have f31 := sat (by decide : Nat.Prime 31) (by decide) (by decide) m3967 (by decide)
  have f8191 := sat (by norm_num : Nat.Prime 8191) (by decide) (by decide) m16381 (by decide)
  intro p hp c hc hd hm hne
  have gp (i : Fin 8) {B x : ℕ} (hi : SingletonGaps.configuration i = (c, B, x)) :
      p = x ∨ B ≤ p := by
    have hpge : 68378 ≤ p := by
      by_contra! hlt
      have hindex : ∃ j : Fin 10, p = small j := by
        rcases hsmall p hp hlt with h | h | h | h | h | h | h | h | h | h
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
        · exact ⟨2, h⟩
        · exact ⟨3, h⟩
        · exact ⟨4, h⟩
        · exact ⟨5, h⟩
        · exact ⟨6, h⟩
        · exact ⟨7, h⟩
        · exact ⟨8, h⟩
        · exact ⟨9, h⟩
      obtain ⟨j, hj⟩ := hindex
      have hh := not_small_parent i j
      rw [hi, ← hj] at hh
      exact hh hd
    refine SingletonGaps.parent_gap i hi (hP p hp).1 hpge hd
      (S4b c (hP c hc).1 (hP c hc).2 (by simpa using hPN c hc) p hp)
      (exc hp h126) (exc hp h131) ?_ ?_
    · intro r hr hr2 hrd
      by_cases hge : 65537 ≤ r
      · exact Or.inr (Or.inr (Or.inr (Or.inr hge)))
      have hrP := S1 r hr hr2 (by simp; omega) p hp hrd
      rcases hsmall r hrP (by omega) with h | h | h | h | h | h | h | h | h | h
      · have := f3 p hp (h ▸ hrd); omega
      · have := f5 p hp (h ▸ hrd); omega
      · have := f7 p hp (h ▸ hrd); omega
      · have := f19 p hp (h ▸ hrd); omega
      · have := f31 p hp (h ▸ hrd); omega
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · have := f8191 p hp (h ▸ hrd); omega
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · intro r hr hr2 hlt hrd
      exact hm r hr hr2 (by simp; omega) hrd
  have hbp := (SingletonWeights.bounds (hP p hp).1.two_le (exc hp h127) (exc hp h131)).2
  apply SingletonWeights.edge (hP p hp).1.two_le (exc hc h127) (exc hc h131) hbp hne
  · rintro rfl; exact f3 p hp hd
  · rintro rfl; exact f5 p hp hd
  · rintro rfl; exact f7 p hp hd
  · rintro rfl; exact f19 p hp hd
  · rintro rfl; exact f31 p hp hd
  · rintro rfl; exact f8191 p hp hd
  · rintro rfl; exact gp 0 rfl
  · rintro rfl; exact gp 1 rfl
  · rintro rfl; exact gp 2 rfl
  · rintro rfl; exact gp 3 rfl
  · rintro rfl; exact gp 4 rfl
  · rintro rfl; exact gp 5 rfl
  · rintro rfl; exact gp 6 rfl
  · rintro rfl; exact gp 7 rfl

end SingletonPath

namespace SingletonKernelBounds

theorem sumD_singleton (U : Finset ℕ)
    (hU : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ ({65537} : Finset ℕ)) :
    ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤
      2 / (3 * 65537 - 2) + 2 / (65537 * 65536) := by
  have hp : Nat.Prime 65537 := by norm_num
  have smooth := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7.smooth_recip
    ({65537} : Finset ℕ) (by simpa using hp) (insert 1 (insert 65537 (U.erase 65537)))
  have h1 : 1 ∉ insert 65537 (U.erase 65537) := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · norm_num at h
    · exact (hU 1 (Finset.mem_of_mem_erase h)).2.1 rfl
  have hrecip : ∑ u ∈ U.erase 65537, 1 / (u : ℚ) ≤ 1 / (65537 * 65536) := by
    have hs := smooth (by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · refine ⟨one_ne_zero, fun r hr hd => ?_⟩
        have := Nat.le_of_dvd one_pos hd
        have := hr.two_le
        omega
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact ⟨by norm_num, fun r hr hd =>
          Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hr hp).mp hd)⟩
      · have h := hU u (Finset.mem_of_mem_erase hu)
        exact ⟨h.1, h.2.2⟩)
    rw [Finset.sum_insert h1, Finset.sum_insert (Finset.notMem_erase _ _)] at hs
    norm_num at hs ⊢
    linarith
  let w (u : ℕ) : ℚ := if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)
  have htail : ∑ u ∈ U.erase 65537, w u ≤ 2 / (65537 * 65536) := by
    calc
      ∑ u ∈ U.erase 65537, w u ≤ ∑ u ∈ U.erase 65537, 2 * (1 / (u : ℚ)) := by
        refine Finset.sum_le_sum fun u hu => ?_
        obtain ⟨hne0, hne1, hf⟩ := hU u (Finset.mem_of_mem_erase hu)
        have hprime := Finset.mem_singleton.mp (hf _ (Nat.minFac_prime hne1) (Nat.minFac_dvd u))
        have hu' : 65537 ≤ u := hprime ▸ Nat.minFac_le (Nat.pos_of_ne_zero hne0)
        have huq : (65537 : ℚ) ≤ u := by exact_mod_cast hu'
        have hupos : (0 : ℚ) < u := by linarith
        dsimp [w]
        split <;> rw [mul_one_div, div_le_div_iff₀ (by linarith) hupos] <;> linarith
      _ = 2 * (∑ u ∈ U.erase 65537, 1 / (u : ℚ)) := (Finset.mul_sum ..).symm
      _ ≤ 2 / (65537 * 65536) := by linarith
  change ∑ u ∈ U, w u ≤ _
  by_cases hmem : 65537 ∈ U
  · rw [← Finset.sum_erase_add U w hmem]
    norm_num [w] at htail ⊢
    linarith
  · rw [Finset.erase_eq_of_notMem hmem] at htail
    linarith

end SingletonKernelBounds

namespace SingletonKernelBounds

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.Erdos1052C19
open SingletonWeights

set_option maxHeartbeats 3000000 in
theorem singleton_impossible {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n) (hsing : S = {65537})
    (d5 : 5 ∣ n) (d19 : 19 ∣ n) (d223 : 223 ∣ n) (d607 : 607 ∣ n)
    (d3967 : 3967 ∣ n) (d16381 : 16381 ∣ n) (hm : 48 ≤ padicValNat 2 n)
    (d126 : 126943 ∣ n → 126943 ^ 2 ∣ n) (d131 : 131071 ∣ n → 131071 ^ 2 ∣ n)
    (hgap : ∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 68378 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 16381) : False := by
  subst S
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by norm_num) hm)
  obtain ⟨K, K', P, hP, hK, -, hKr0, E, hmem⟩ := setup7 h hS h2
  have hN : ∀ z ∈ ({65537} : Finset ℕ), z.Prime ∧ 128 ≤ z ∧ ({65537} : Finset ℕ).card + 3 ≤ z := by
    intro z hz
    obtain rfl := Finset.mem_singleton.mp hz
    norm_num
  have hKr : (K' : ℚ) / K ≤ 1 + 1 / (125000 * 5000) := hKr0.trans (by norm_num)
  have hNb : ∀ z ∈ ({65537} : Finset ℕ), 2100 ≤ z := by norm_num
  have hPN : ∀ q ∈ P, q ≠ 65537 := fun q hq eq => ((hmem q).mp hq).2.2.2 (Finset.mem_singleton.mpr eq)
  have admitPrime : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ n → q ≠ 65537 → q ∈ P := by
    intro q hqp hq2 hqn hq65
    exact (hmem q).mpr ⟨hqp, hq2, hqn, fun hq => hq65 (Finset.mem_singleton.mp hq)⟩
  have m5 := admitPrime 5 (by norm_num) (by norm_num) d5 (by norm_num)
  have m19 := admitPrime 19 (by norm_num) (by norm_num) d19 (by norm_num)
  have m223 := admitPrime 223 (by norm_num) (by norm_num) d223 (by norm_num)
  have m607 := admitPrime 607 (by norm_num) (by norm_num) d607 (by norm_num)
  have m3967 := admitPrime 3967 (by norm_num) (by norm_num) d3967 (by norm_num)
  have m16381 := admitPrime 16381 (by norm_num) (by norm_num) d16381 (by norm_num)
  have simple : ∀ q ∈ P, ¬ q ^ 2 ∣ n := by
    intro q hq hs
    obtain ⟨hqpr, hq2, -, hqn⟩ := (hmem q).mp hq
    exact hqn ((hS q).mpr ⟨hqpr, hq2, hs⟩)
  have absent : ∀ q : ℕ, (q ∣ n → q ^ 2 ∣ n) → q ∉ P := by
    intro q hd hq
    exact simple q hq (hd ((hmem q).mp hq).2.2.1)
  have hsmall : ∀ q ∈ P, q < 68378 →
      q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨ q = 8191 ∨ q = 16381 := by
    intro q hq hlt
    obtain ⟨hqpr, hq2, hqn, -⟩ := (hmem q).mp hq
    exact (hgap q hqpr hqn (simple q hq) hlt).resolve_left hq2
  have n127 : 127 ∉ P := by
    intro h127
    have bad := hsmall 127 h127 (by norm_num)
    norm_num at bad
  have n131 := absent 131071 d131
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weight p ∧ weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p hp => bounds (hP p hp).1.two_le (fun ep => n127 (ep ▸ hp)) (fun ep => n131 (ep ▸ hp))
  obtain ⟨-, -, hunique, -, -, -, -, -⟩ := facts hP hK E
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    hunique 3 (by norm_num) (by norm_num) (by norm_num) p hp 5 m5 hd (by norm_num)
  have h4 := SingletonPath.edges hP hK E hPN m5 m19 m223 m607 m3967 m16381 (absent 126943 d126) n131 hsmall
  exact masterU_48 hP hN hK hKr hNb _ (by norm_num) sumD_singleton E hm T3
    weight hB h4 (by norm_num [weight]) (by norm_num [weight]) (by norm_num [weight])
    (by norm_num [weight]) final_bound

end SingletonKernelBounds

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hu hsingle _ hm _ d5 _ d19 _ d223 d607 d3967 _ d16381 _ _ d126 d131 hgap
  have hS : ∀ q, q ∈ ({65537} : Finset ℕ) ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n := by
    intro q
    constructor
    · intro hq
      obtain rfl := Finset.mem_singleton.mp hq
      have hp : Nat.Prime 65537 := by norm_num
      exact ⟨hp, by decide, (hsingle 65537 hp (by decide)).mpr rfl⟩
    · rintro ⟨hq, hq2, hd⟩
      exact Finset.mem_singleton.mpr ((hsingle q hq hq2).mp hd)
  exact (SingletonKernelBounds.singleton_impossible hu hS rfl d5 d19 d223 d607 d3967 d16381 hm
    (fun h => (d126 h).elim) (fun h => (d131 h).elim) hgap).elim
