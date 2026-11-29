import SearchBase

/-! Separate lower bounds for the roots of the remaining prime-factor paths. -/

namespace E5RootProducts
open Finset

/-- Each path root uses a distinct endpoint. Unused endpoints have upper bound at least one. -/
theorem endpoint_product {α : Type*} {s : Finset α} {f : α → ℕ} {o : Finset ℕ}
    {W : α → ℚ} {B : ℕ → ℚ} (hinj : Set.InjOn f s) (hincl : s.image f ⊆ o)
    (hB : ∀ c ∈ o, 1 ≤ B c) (hW : ∀ q ∈ s, 0 ≤ W q) (hbound : ∀ q ∈ s, W q ≤ B (f q)) :
    (∏ q ∈ s, W q) ≤ ∏ c ∈ o, B c := by
  calc
    (∏ q ∈ s, W q) ≤ ∏ q ∈ s, B (f q) := prod_le_prod hW hbound
    _ = ∏ c ∈ s.image f, B c := (prod_image hinj).symm
    _ ≤ ∏ c ∈ o, B c := prod_le_prod_of_subset_of_one_le hincl
      (fun c hc => zero_le_one.trans (hB c (hincl hc))) (fun c hc _ => hB c hc)

/-- The listed endpoints may repeat; each repeated factor is at least one. -/
theorem endpoint_list_product {α : Type*} {s : Finset α} {f : α → ℕ} {o : List ℕ}
    {W : α → ℚ} {B : ℕ → ℚ} (hinj : Set.InjOn f s) (hincl : s.image f ⊆ o.toFinset)
    (hB : ∀ c ∈ o, 1 ≤ B c) (hW : ∀ q ∈ s, 0 ≤ W q) (hbound : ∀ q ∈ s, W q ≤ B (f q)) :
    (∏ q ∈ s, W q) ≤ (o.map B).prod := by
  refine (endpoint_product hinj hincl (fun c hc => hB c (List.mem_toFinset.mp hc)) hW hbound).trans ?_
  rw [Finset.prod_list_map_count]
  apply prod_le_prod (fun c hc => zero_le_one.trans (hB c (List.mem_toFinset.mp hc)))
  intro c hc
  have hco := List.mem_toFinset.mp hc
  have hcount : 1 ≤ o.count c := List.count_pos_iff.mpr hco
  simpa using pow_le_pow_right₀ (hB c hco) hcount

/-- Bound each of three classes independently, splitting first on predicate A,
then on predicate B within the complement of A. -/
theorem three_class_product {α : Type*} {s : Finset α} {W : α → ℚ} (A B : α → Prop)
    [DecidablePred A] [DecidablePred B] (hW : ∀ q ∈ s, 0 ≤ W q) {a b c : ℚ}
    (hA : (∏ q ∈ s.filter A, W q) ≤ a)
    (hB : (∏ q ∈ (s.filter (fun x => ¬A x)).filter B, W q) ≤ b)
    (hC : (∏ q ∈ (s.filter (fun x => ¬A x)).filter (fun x => ¬B x), W q) ≤ c) :
    (∏ q ∈ s, W q) ≤ a * (b * c) := by
  have hapos := prod_nonneg (fun q hq => hW q (mem_filter.mp hq).1) (s := s.filter A)
  have hbpos := prod_nonneg (fun q hq => hW q (mem_filter.mp (mem_filter.mp hq).1).1)
    (s := (s.filter (fun x => ¬A x)).filter B)
  have hcpos := prod_nonneg (fun q hq => hW q (mem_filter.mp (mem_filter.mp hq).1).1)
    (s := (s.filter (fun x => ¬A x)).filter (fun x => ¬B x))
  rw [← prod_filter_mul_prod_filter_not s A W,
    ← prod_filter_mul_prod_filter_not (s.filter (fun x => ¬A x)) B W]
  exact mul_le_mul hA (mul_le_mul hB hC hcpos (hbpos.trans hB))
    (mul_nonneg hbpos hcpos) (hapos.trans hA)

end E5RootProducts

namespace OMA.FermatSupport46.Support

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (path_bound tail_bound exists_child two_mul_le B_step B_anti B_nonneg one_add_le_B two_pow_of_no_odd_prime)

def rootWeight (n : ℕ) : ℚ := ((n : ℚ)+1) / ((n : ℚ)-1)

/-- Upper bounds for the contributions of the three kinds of roots of the remaining paths. -/
theorem refined_low {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hN5 : 5 ≤ N) (L : ℕ → ℕ) (hL : ∀ c, N ≤ L c)
    (hchild : ∀ q ∈ P, q ∉ X → ∀ c ∈ opens X, c ∣ q+1 → L c ≤ q)
    (hthree : ∀ q ∈ P, q ∉ X → 3 ∣ q+1 →
      (∀ d : ℕ, d.Prime → d ≠ 2 → d ∣ q+1 → d = 3) → L 3 ≤ q)
    (hmers : ∀ q ∈ P, q ∉ X → (∃ k : ℕ, q+1 = 2^k) → L 0 ≤ q)
    (hfin : (1 + 1 / (2 : ℚ)^46) * (244 / 243) * ((succProd X : ℚ) / X.prod) *
      (((opens X).map (fun c => rootWeight (L c))).prod *
        (rootWeight (L 3) ^ ledgerLeft X * (((L 0 : ℕ) : ℚ)+1)/(((L 0 : ℕ) : ℚ)-3))) < 2) : False := by
  obtain ⟨hXP,hXn,_,hcl⟩ := h
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX (fun e => C.hc61 q hqP (e ▸ (hg q).1))
      fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have wpos (c : ℕ) : 1 ≤ rootWeight (L c) := by
    have hp : (5 : ℚ) ≤ L c := by exact_mod_cast (hN5.trans (hL c))
    unfold rootWeight
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hledB : ¬ 3 ^ 5 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ ledgerLeft X := by
    unfold ledgerLeft ledgerLeftA
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2 h3 h4
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4))
    · exact pow_mul_dvd (by omega : 5 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ (((L 0 : ℕ) : ℚ) + 1) / (((L 0 : ℕ) : ℚ) - 3) := by
    refine tail_bound _ _ (L 0) rfl (by have := hL 0; omega)
      (fun q hq => by
        have hqR := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
        exact hmers q (hRP q hqR) (hQX q (hRQ q hqR)) (hpow q hq))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : (∏ q ∈ R.filter (fun q => g q ≠ 1), rootWeight q) ≤
      ((opens X).map (fun c => rootWeight (L c))).prod := by
    apply E5RootProducts.endpoint_list_product (f := g)
    · intro q hq q' hq' he
      obtain ⟨hqR,h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR',_⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc,hc2,hc3,_,_⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hc3 q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
    · intro c hc
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨hr,h1⟩ := Finset.mem_filter.mp hq
      exact List.mem_toFinset.mpr (hA q hr h1)
    · exact fun c _ => wpos c
    · exact fun q hq => hβ0 q (Finset.mem_filter.mp hq).1
    · intro q hq
      obtain ⟨hr,h1⟩ := Finset.mem_filter.mp hq
      exact B_anti (by have := hL (g q); omega)
        (hchild q (hRP q hr) (hQX q (hRQ q hr)) (g q) (hA q hr h1) (hg q).1)
  have hprodB : (∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q+1), rootWeight q) ≤
      rootWeight (L 3) ^ ledgerLeft X := by
    refine le_trans ?_ (pow_le_pow_right₀ (wpos 3) hcardB)
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    · exact fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · intro q hq
      obtain ⟨hq1,hd⟩ := Finset.mem_filter.mp hq
      obtain ⟨hr,h1⟩ := Finset.mem_filter.mp hq1
      apply B_anti (by have := hL 3; omega)
      apply hthree q (hRP q hr) (hQX q (hRQ q hr)) hd
      intro d hd' hd2 hdq
      exact Finset.mem_singleton.mp ((hg q).2.1 (not_not.mp h1) d hd' hd2 hdq)
  have hRbound := E5RootProducts.three_class_product (W := rootWeight)
    (fun q => g q ≠ 1) (fun q => 3 ∣ q+1) hβ0 hprodA hprodB hprodC
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := C.lower
  rw [← hsplitP] at hbal
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := by positivity
  have h2 := mul_le_mul_of_nonneg_left (hpath.trans hRbound) hSq
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (1 + 1 / (2 : ℚ)^46) * (244/243) by positivity)
  apply (not_lt_of_ge hbal)
  apply lt_of_le_of_lt h3
  simpa only [div_eq_mul_inv, mul_assoc] using hfin

end OMA.FermatSupport46.Support

namespace E5TailArithmetic

def nums (O : List ℕ) (L : ℕ → ℕ) : ℕ := (O.map (fun c => L c + 1)).prod
def dens (O : List ℕ) (L : ℕ → ℕ) : ℕ := (O.map (fun c => L c - 1)).prod

theorem dens_pos (O : List ℕ) (L : ℕ → ℕ) (hL : ∀ c, 5 ≤ L c) : 0 < dens O L := by
  apply List.prod_pos
  intro x hx
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hx
  have := hL c
  omega

theorem prod_ratio (O : List ℕ) (L : ℕ → ℕ) (hL : ∀ c, 5 ≤ L c) :
    (O.map (fun c => ((L c : ℚ)+1)/((L c : ℚ)-1))).prod = (nums O L : ℚ)/dens O L := by
  induction O with
  | nil => simp [nums,dens]
  | cons c t ih =>
    have hle : 1 ≤ L c := by have := hL c; omega
    simp only [List.map_cons, List.prod_cons, ih]
    change _ = (((L c + 1)*nums t L : ℕ) : ℚ) / (((L c - 1)*dens t L : ℕ) : ℚ)
    push_cast [Nat.cast_sub hle]
    exact div_mul_div_comm _ _ _ _

def test (O : List ℕ) (L : ℕ → ℕ) (S Pi E : ℕ) : Bool :=
  Nat.blt ((2^46+1)*244*S*nums O L*(L 3+1)^E*(L 0+1))
    (2*2^46*243*Pi*dens O L*(L 3-1)^E*(L 0-3))

theorem test_sound (O : List ℕ) (L : ℕ → ℕ) (S Pi E : ℕ) (hPi : 0 < Pi)
    (hL : ∀ c, 5 ≤ L c) (ht : test O L S Pi E = true) :
    (1 + 1 / (2 : ℚ)^46) * (244 / 243) * ((S : ℚ) / Pi) *
      ((O.map (fun c => ((L c : ℚ)+1)/((L c : ℚ)-1))).prod *
        ((((L 3 : ℕ) : ℚ)+1)/(((L 3 : ℕ) : ℚ)-1))^E *
        (((L 0 : ℕ) : ℚ)+1)/(((L 0 : ℕ) : ℚ)-3)) < 2 := by
  have ha : (5 : ℚ) ≤ L 3 := by exact_mod_cast hL 3
  have hb : (5 : ℚ) ≤ L 0 := by exact_mod_cast hL 0
  have hd : (0 : ℚ) < dens O L := by exact_mod_cast dens_pos O L hL
  have hp : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hdenA : 0 < ((L 3 : ℚ)-1)^E := pow_pos (by linarith) _
  have hdenB : 0 < (L 0 : ℚ)-3 := by linarith
  have h3 : 1 ≤ L 3 := by have := hL 3; omega
  have h0 : 3 ≤ L 0 := by have := hL 0; omega
  have hnat := Nat.blt_eq.mp ht
  have hrat := (Nat.cast_lt (α := ℚ)).mpr hnat
  push_cast [Nat.cast_sub h3, Nat.cast_sub h0] at hrat
  rw [prod_ratio O L hL, div_pow]
  field_simp
  nlinarith only [hrat]

end E5TailArithmetic

namespace OMA.FermatSupport46.Support
open Finset

/-- Generalization of the `cand_mem` inclusion in the PR #47995 window search,
with membership for the other odd factors supplied directly. -/
theorem cand_mem_of_children {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ}
    {N p : ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hXn : X.Nodup) (hp : p ∈ P)
    (hpN : N ≤ p) (hpN' : p + 1 < 2*N) (hpX : p ∉ X)
    (children : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ X) :
    p ∈ cands X N := by
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcX := children c hc hc2 hcz hcp
    refine mem_opens hcX (fun e => C.hc61 p hp (e ▸ hcp)) fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 5 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 5 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 3 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (3 ^ j * d) := by rw [hiu, hjd]
  have hwN : 3 ^ j * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ j * d) ≤ 2 ^ i * (3 ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hzj : 0 < 3 ^ j := Nat.pos_of_ne_zero (by positivity)
  have hmem : d ∈ subProdsLe (N / 3 ^ j) (opens X) := mem_subProdsLe _ _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
    ((Nat.le_div_iff_mul_le hzj).mpr (by rw [mul_comm]; exact hwN))
  have hled : ¬ 3 ^ 5 ∣ 3 ^ j * succProd X := fun h2 => by
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  have hv : 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1 = p := by
    rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
  unfold cands candsA
  rw [List.mem_filter, List.mem_flatMap, Nat.blt_eq]
  refine ⟨⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hjL, ?_⟩, List.mem_map.mpr ⟨d, hmem, hv⟩⟩, hpN'⟩
  rw [bne_iff_ne]
  exact fun h0 => hled (Nat.dvd_of_mod_eq_zero h0)

/-- A second odd child outside X would consume at least 2*c*N in q+1. -/
theorem children_mem_of_open {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y : List ℕ} {N q c : ℕ} (h : St P X Y N) (hq : q ∈ P)
    (hc : c ∈ opens X) (hcd : c ∣ q+1) (hcap : q+1 < 2*c*N) :
    ∀ t : ℕ, t.Prime → t ≠ 2 → t ≠ 3 → t ∣ q+1 → t ∈ X := by
  have hcX : c ∈ X := (List.mem_filter.mp hc).1
  have hcp := C.hP c (h.1 c hcX)
  have hqp := C.hP q hq
  have he : 2 ∣ q+1 := by
    obtain ⟨k,hk⟩ := hqp.1.odd_of_ne_two hqp.2
    exact ⟨k+1, by omega⟩
  intro t ht ht2 ht3 htd
  by_cases htc : t = c
  · exact htc ▸ hcX
  have hct : Nat.Coprime c t := (Nat.coprime_primes hcp.1 ht).mpr (Ne.symm htc)
  have hco : Nat.Coprime 2 (c*t) :=
    (hcp.1.odd_of_ne_two hcp.2).coprime_two_left.mul_right (ht.odd_of_ne_two ht2).coprime_two_left
  have hdiv := hco.mul_dvd_of_dvd_of_dvd he (hct.mul_dvd_of_dvd_of_dvd hcd htd)
  have hle := Nat.le_of_dvd (Nat.succ_pos q) hdiv
  rw [← Nat.mul_assoc] at hle
  apply h.2.2.2 t (C.s1 t ht ht2 ht3 q hq htd)
  by_contra! hNt
  exact (not_le_of_gt hcap) ((Nat.mul_le_mul_left (2*c) hNt).trans hle)

/-- Enumerate consecutive windows, each starting at twice the previous threshold minus one. -/
def consecutiveCands (X : List ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, N => cands X N ++ consecutiveCands X k (2*N-1)

theorem mem_consecutive_of_children {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X : List ℕ} {q : ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hXn : X.Nodup)
    (hq : q ∈ P) (hqX : q ∉ X)
    (children : ∀ t : ℕ, t.Prime → t ≠ 2 → t ≠ 3 → t ∣ q+1 → t ∈ X) :
    ∀ (k N : ℕ), 0 < N → N ≤ q → q < 2^k*(N-1)+1 → q ∈ consecutiveCands X k N := by
  intro k
  induction k with
  | zero =>
    intro N hN hlo hhi
    simp only [pow_zero, one_mul] at hhi
    omega
  | succ k ih =>
    intro N hN hlo hhi
    rw [consecutiveCands, List.mem_append]
    by_cases hw : q+1 < 2*N
    · exact Or.inl (cand_mem_of_children C hXP hXn hq hlo hw hqX children)
    · refine Or.inr (ih (2*N-1) (by omega) (by omega) ?_)
      have he : 2^k*((2*N-1)-1) = 2^(k+1)*(N-1) := by
        rw [show (2*N-1)-1=2*(N-1) by omega, pow_succ, Nat.mul_assoc]
      simpa only [he] using hhi

theorem mem_consecutive_of_open {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y : List ℕ} {N q c k : ℕ} (h : St P X Y N) (hN : 0 < N)
    (hq : q ∈ P) (hqX : q ∉ X) (hc : c ∈ opens X) (hcd : c ∣ q+1)
    (hlo : N ≤ q) (hwin : q < 2^k*(N-1)+1) (hcap : q+1 < 2*c*N) :
    q ∈ consecutiveCands X k N :=
  mem_consecutive_of_children C h.1 h.2.1 hq hqX (children_mem_of_open C h hq hc hcd hcap)
    k N hN hlo hwin

theorem mem_three_windows_of_open {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y : List ℕ} {N q c : ℕ} (h : St P X Y N) (hN : 0 < N)
    (hq : q ∈ P) (hqX : q ∉ X) (hc : c ∈ opens X) (hc3 : c ≠ 3) (hcd : c ∣ q+1)
    (hlo : N ≤ q) (hwin : q < 8*N-7) :
    q ∈ cands X N ∨ q ∈ cands X (2*N-1) ∨ q ∈ cands X (4*N-3) := by
  have hcp := C.hP c (h.1 c (List.mem_filter.mp hc).1)
  have h2 := hcp.1.two_le
  obtain ⟨k,hk⟩ := hcp.1.odd_of_ne_two hcp.2
  have hlarge : 8*N ≤ (2*c)*N := Nat.mul_le_mul_right N (by omega)
  have hw : q < 2^3*(N-1)+1 := by omega
  have hx := mem_consecutive_of_open C h hN hq hqX hc hcd hlo hw (by omega)
  simpa only [consecutiveCands, List.append_nil, List.mem_append,
    show 2*(2*N-1)-1 = 4*N-3 by omega] using hx

end OMA.FermatSupport46.Support


namespace OMA.FermatSupport46.Support

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_pow_mul_pow_of_odd_primes_eq)

def consecutiveCandsA (O : List ℕ) (S : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, N => candsA O S N ++ consecutiveCandsA O S k (2*N-1)

theorem consecutiveCandsA_eq (X : List ℕ) (k N : ℕ) :
    consecutiveCandsA (opens X) (succProd X) k N = consecutiveCands X k N := by
  induction k generalizing N with
  | zero => rfl
  | succ k ih => simp only [consecutiveCandsA, consecutiveCands, cands, ih]

/-- The compositeness and history tests are performed once for the whole list. -/
def liveCandidatesA (X Y O : List ℕ) (S k N : ℕ) : List ℕ :=
  (consecutiveCandsA O S k N).filter (fun p => !(dead X Y p))

def powerTwo (n : ℕ) : Bool := 2^n.log2 == n

def pureThree (p : ℕ) : Bool :=
  [3,9,27,81].any (fun d => (p+1)%d == 0 && powerTwo ((p+1)/d))

def usesDivisor (threeOpen : Bool) (c : ℕ) : Bool := c != 0 && (c != 3 || threeOpen)

def floorMatches (threeOpen : Bool) (c p : ℕ) : Bool :=
  if usesDivisor threeOpen c then (p+1)%c == 0
  else if c == 0 then powerTwo (p+1) else pureThree p

def floorCap (threeOpen : Bool) (k N c : ℕ) : ℕ :=
  let stop := 2^k*(N-1)+1
  if usesDivisor threeOpen c then min stop (2*c*N-1) else stop

def filteredMin (pred : ℕ → Bool) (cap : ℕ) (V : List ℕ) : ℕ :=
  V.foldl (fun best p => if pred p then min best p else best) cap

def floorFromCandidates (V : List ℕ) (threeOpen : Bool) (k N c : ℕ) : ℕ :=
  max N (filteredMin (floorMatches threeOpen c) (floorCap threeOpen k N c) V)

def candidateFloors (X Y : List ℕ) (k N : ℕ) : ℕ → ℕ :=
  let O := opens X
  let V := liveCandidatesA X Y O (succProd X) k N
  floorFromCandidates V (memB 3 O) k N

private theorem min_le_initial (pred : ℕ → Bool) (V : List ℕ) (cap : ℕ) :
    filteredMin pred cap V ≤ cap := by
  induction V generalizing cap with
  | nil => exact le_rfl
  | cons p V ih =>
    change filteredMin pred (if pred p then min cap p else cap) V ≤ cap
    exact (ih _).trans (by split <;> simp)

private theorem min_le_member {pred : ℕ → Bool} {V : List ℕ} {q : ℕ}
    (hq : q ∈ V) (ha : pred q = true) (cap : ℕ) : filteredMin pred cap V ≤ q := by
  induction V generalizing cap with
  | nil => exact (List.not_mem_nil hq).elim
  | cons p V ih =>
    change filteredMin pred (if pred p then min cap p else cap) V ≤ q
    rcases List.mem_cons.mp hq with rfl | hq
    · rw [if_pos ha]
      exact (min_le_initial _ _ _).trans (min_le_right _ _)
    · exact ih hq _

private theorem actual_live {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ}
    {N q : ℕ} (h : St P X Y N) (hq : q ∈ P) (hqX : q ∉ X) : dead X Y q = false := by
  obtain ⟨hp,h2⟩ := C.hP q hq
  unfold dead
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  refine ⟨⟨⟨hp.ne_zero, not_comp hp h2⟩, ?_⟩, ?_⟩
  · by_contra hf
    rw [Bool.not_eq_false, memB_iff] at hf
    exact hqX hf
  · by_contra hf
    rw [Bool.not_eq_false, memB_iff] at hf
    exact h.2.2.1 q hf hq

private theorem pureThree_of_all {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {q : ℕ} (hq : q ∈ P) (h3 : 3 ∣ q+1)
    (hall : ∀ d : ℕ, d.Prime → d ≠ 2 → d ∣ q+1 → d=3) : pureThree q = true := by
  obtain ⟨i,j,he⟩ := two_pow_mul_pow_of_odd_primes_eq (by omega : q+1 ≠ 0) hall
  have hj0 : 0 < j := by
    by_contra! hj
    have hj' : j = 0 := by omega
    rw [he, hj', pow_zero, mul_one] at h3
    exact (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h3)
  have hj5 : j < 5 := by
    by_contra! hj
    apply C.led
    apply Dvd.dvd.trans _ (Finset.dvd_prod_of_mem (fun p => p+1) hq)
    rw [he]
    exact (pow_dvd_pow 3 hj).trans (dvd_mul_left _ _)
  have hjmem : 3^j ∈ ([3,9,27,81] : List ℕ) := by interval_cases j <;> decide
  apply List.any_eq_true.mpr
  refine ⟨3^j,hjmem,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
  · apply beq_iff_eq.mpr
    exact Nat.mod_eq_zero_of_dvd (he ▸ dvd_mul_left _ _)
  · simp [he, Nat.mul_div_cancel _ (by positivity : 0<3^j), powerTwo, Nat.log2_two_pow]

private theorem floor_via_membership {V : List ℕ} {b : Bool} {k N c q : ℕ} (hlo : N ≤ q)
    (hit : q < floorCap b k N c → q ∈ V ∧ floorMatches b c q = true) :
    floorFromCandidates V b k N c ≤ q := by
  apply max_le hlo
  by_cases h : q < floorCap b k N c
  · exact min_le_member (hit h).1 (hit h).2 _
  · exact (min_le_initial _ _ _).trans (Nat.le_of_not_lt h)

/-- The four conclusions are the numerical floor hypotheses of refined_low. -/
theorem candidateFloors_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ}
    {N : ℕ} (h : St P X Y N) (hN : 0 < N) (k : ℕ) :
    let L := candidateFloors X Y k N
    (∀ c, N ≤ L c) ∧
    (∀ q ∈ P, q ∉ X → ∀ c ∈ opens X, c ∣ q+1 → L c ≤ q) ∧
    (∀ q ∈ P, q ∉ X → 3 ∣ q+1 →
      (∀ d : ℕ, d.Prime → d ≠ 2 → d ∣ q+1 → d=3) → L 3 ≤ q) ∧
    (∀ q ∈ P, q ∉ X → (∃ i : ℕ, q+1=2^i) → L 0 ≤ q) := by
  let b := memB 3 (opens X)
  let V := liveCandidatesA X Y (opens X) (succProd X) k N
  let L := floorFromCandidates V b k N
  have hlo (q : ℕ) (hq : q ∈ P) (hn : q ∉ X) : N ≤ q :=
    Nat.le_of_not_lt (fun hlt => hn (h.2.2.2 q hq hlt))
  have live (q : ℕ) (hq : q ∈ P) (hn : q ∉ X) (hw : q ∈ consecutiveCands X k N) : q ∈ V := by
    apply List.mem_filter.mpr
    refine ⟨?_, by simp [actual_live C h hq hn]⟩
    rwa [consecutiveCandsA_eq]
  have child (q : ℕ) (hq : q ∈ P) (hn : q ∉ X) (c : ℕ) (hc : c ∈ opens X) (hd : c ∣ q+1) :
      L c ≤ q := by
    have hc0 := (C.hP c (h.1 c (List.mem_filter.mp hc).1)).1.ne_zero
    have huse : usesDivisor b c = true := by
      by_cases hc3 : c = 3
      · subst c
        simp [usesDivisor, b, (memB_iff 3 _).mpr hc]
      · simp [usesDivisor, hc0, hc3]
    apply floor_via_membership (hlo q hq hn)
    intro hcap
    simp only [floorCap, huse, if_true, lt_min_iff] at hcap
    obtain ⟨hw,hcN⟩ := hcap
    obtain hm := mem_consecutive_of_open C h hN hq hn hc hd (hlo q hq hn) hw (by omega)
    exact ⟨live q hq hn hm, by simp [floorMatches,huse,Nat.mod_eq_zero_of_dvd hd]⟩
  refine ⟨fun c => le_max_left _ _, child, ?_, ?_⟩
  · intro q hq hn hd hall
    by_cases hc : 3 ∈ opens X
    · exact child q hq hn 3 hc hd
    have hbf : b = false := by
      by_contra hf
      rw [Bool.not_eq_false] at hf
      exact hc ((memB_iff 3 _).mp hf)
    apply floor_via_membership (hlo q hq hn)
    intro hcap
    change q < floorCap b k N 3 at hcap
    have hw : q < 2^k*(N-1)+1 := by simpa [floorCap,usesDivisor,hbf] using hcap
    have hm := mem_consecutive_of_children C h.1 h.2.1 hq hn
      (fun t ht ht2 ht3 htd => (ht3 (hall t ht ht2 htd)).elim) k N hN (hlo q hq hn) hw
    refine ⟨live q hq hn hm, ?_⟩
    change floorMatches b 3 q = true
    simp [floorMatches,usesDivisor,hbf,pureThree_of_all C hq hd hall]
  · intro q hq hn hm
    obtain ⟨i,hi⟩ := hm
    apply floor_via_membership (hlo q hq hn)
    intro hcap
    change q < floorCap b k N 0 at hcap
    have hw : q < 2^k*(N-1)+1 := by simpa [floorCap,usesDivisor] using hcap
    have win := mem_consecutive_of_children C h.1 h.2.1 hq hn (fun t ht ht2 _ htd => by
      rw [hi] at htd
      exact (ht2 ((Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp (ht.dvd_of_dvd_pow htd))).elim)
      k N hN (hlo q hq hn) hw
    exact ⟨live q hq hn win, by simp [floorMatches,usesDivisor,powerTwo,hi,Nat.log2_two_pow]⟩

end OMA.FermatSupport46.Support

namespace OMA.FermatSupport46.Support

def lookaheadLow (X Y O : List ℕ) (S Pi N k : ℕ) : Bool :=
  Nat.ble 5 N &&
    let V := liveCandidatesA X Y O S k N
    let L := floorFromCandidates V (memB 3 O) k N
    E5TailArithmetic.test O L S Pi (ledgerLeftA S)

theorem lookaheadLow_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    {X Y : List ℕ} {N : ℕ} (h : St P X Y N) (k : ℕ)
    (hcheck : lookaheadLow X Y (opens X) (succProd X) X.prod N k = true) : False := by
  unfold lookaheadLow at hcheck
  rw [Bool.and_eq_true] at hcheck
  obtain ⟨h5,hnum⟩ := hcheck
  have hN := Nat.ble_eq.mp h5
  let L := candidateFloors X Y k N
  obtain ⟨hL,hchild,hthree,hmers⟩ := candidateFloors_sound C h (by omega : 0 < N) k
  have hPi := List.prod_pos (fun x hx => (C.hP x (h.1 x hx)).1.pos)
  apply refined_low C h hN L hL hchild hthree hmers
  have hfin := E5TailArithmetic.test_sound (opens X) L (succProd X) X.prod (ledgerLeft X) hPi
    (fun c => hN.trans (hL c)) hnum
  simpa only [rootWeight, div_eq_mul_inv, mul_assoc] using hfin

end OMA.FermatSupport46.Support

namespace OMA.FermatSupport46.Support

/-- First try the inexpensive original bound. The four-window estimate is only needed when that fails. -/
def combinedLow (X Y O : List ℕ) (S Pi N : ℕ) : Bool :=
  lowOkA O S Pi N || lookaheadLow X Y O S Pi N 4

theorem combinedLow_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hc : combinedLow X Y (opens X) (succProd X) X.prod N = true) : False := by
  rw [combinedLow, Bool.or_eq_true] at hc
  exact hc.elim (low_kill C h) (lookaheadLow_sound C h 4)

def searchAhead (holes : List (List ℕ × List ℕ × ℕ)) :
    ℕ → List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _, _ => false
  | f + 1, X, Y, N, O, S, Pi, l =>
    upOkA Pi S || combinedLow X Y O S Pi N || holes.any (fun h => h.1 == X && h.2.1 == Y && h.2.2 == N) ||
      if Nat.blt N (jumpFloor S Pi) then
        searchAhead holes f X Y (jumpFloor S Pi) O S Pi (candsA O S (jumpFloor S Pi))
      else
        match firstPrime X Y l with
        | none => searchAhead holes f X Y (2 * N - 1) O S Pi (candsA O S (2 * N - 1))
        | some y =>
          combinedLow X Y O S Pi y || (searchAhead holes f (y :: X) Y (y + 1) (opensCons y X O) ((y + 1) * S) (y * Pi)
              (candsA (opensCons y X O) ((y + 1) * S) (y + 1)) &&
            searchAhead holes f X Y (y + 1) O S Pi (candsA O S (y + 1)))

theorem soundAhead {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) :
    ∀ (f : ℕ) (X Y : List ℕ) (N : ℕ) (O : List ℕ) (S Pi : ℕ) (l : List ℕ),
      O = opens X → S = succProd X → Pi = X.prod → 1 ≤ N →
      (∀ v ∈ cands X N, dead X Y v = false → v ∈ l) → (∀ v ∈ l, v ∈ cands X N) →
      searchAhead holes f X Y N O S Pi l = true → St P X Y N → False
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => by simp [searchAhead] at h
  | f + 1, X, Y, N, O, S, Pi, l, hO, hS, hPi, hN1, hI, hII, h, hs => by
    subst hO hS hPi
    unfold searchAhead at h
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with ((h | h) | h) | h
    · exact up_kill C hs h
    · exact combinedLow_sound C hs h
    · rw [List.any_eq_true] at h
      obtain ⟨⟨hx, hy, hn⟩, hmem, heq⟩ := h
      rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq] at heq
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
      exact hh _ _ _ hmem hs
    · split at h
      · rename_i hjump
        have hlt : N < jumpFloor (succProd X) X.prod := Nat.blt_eq.mp hjump
        exact soundAhead C holes hh f X Y _ _ _ _ _ rfl rfl rfl (by omega)
          (fun _ hv _ => hv) (fun _ hv => hv) h (jump_sound C hs)
      · split at h
        · rename_i hnone
          have hall := firstPrime_none hnone
          refine soundAhead C holes hh f X Y (2 * N - 1) _ _ _ _ rfl rfl rfl (by omega) (fun v hv _ => hv)
            (fun v hv => hv) h (extend C hs (by omega) fun v hv hd => ?_)
          rw [hall v (hI v hv hd)] at hd
          exact absurd hd (by simp)
        · rename_i y hsome
          obtain ⟨hymem, hyd, hymin⟩ := firstPrime_some hsome
          have hylt : y + 1 < 2 * N := by
            have hyc := hII y hymem
            unfold cands candsA at hyc
            have := (List.mem_filter.mp hyc).2
            rwa [Nat.blt_eq] at this
          have hyd' := hyd
          unfold dead at hyd'
          rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hyd'
          have hyX : y ∉ X := fun hm => by
            rw [(memB_iff y X).mpr hm] at hyd'
            exact absurd hyd'.1.2 (by simp)
          have hs' : St P X Y y := extend C hs (by omega) fun v hv hd => hymin v (hI v hv hd) hd
          rw [Bool.or_eq_true] at h
          rcases h with h | h
          · exact combinedLow_sound C hs' h
          rw [Bool.and_eq_true] at h
          by_cases hy : y ∈ P
          · have hl : candsA (opensCons y X (opens X)) ((y + 1) * succProd X) (y + 1) = cands (y :: X) (y + 1) := by
              unfold cands
              rw [opens_cons]
              rfl
            exact soundAhead C holes hh f (y :: X) Y (y + 1) _ _ _ _ (opens_cons y X).symm rfl rfl (by omega)
              (fun v hv _ => hl ▸ hv) (fun v hv => hl ▸ hv) h.1
              (advance_one (incl hs' hy hyX) (fun _ => by simp))
          · exact soundAhead C holes hh f X Y (y + 1) _ _ _ _ rfl rfl rfl (by omega)
              (fun _ hv _ => hv) (fun _ hv => hv) h.2
              (advance_one hs' (fun ht => (hy ht).elim))

/-- One evaluation of the searchAhead, started at a state with the candidates of its window. -/
theorem chunk_soundAhead {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) (f : ℕ) (X Y : List ℕ) (N : ℕ) (hN : 1 ≤ N)
    (h : searchAhead holes f X Y N (opens X) (succProd X) X.prod (cands X N) = true) : St P X Y N → False :=
  soundAhead C holes hh f X Y N _ _ _ _ rfl rfl rfl hN (fun _ hv _ => hv) (fun _ hv => hv) h


end OMA.FermatSupport46.Support
