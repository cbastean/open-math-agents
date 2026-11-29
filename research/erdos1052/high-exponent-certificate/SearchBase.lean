import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R3

/-! A 46-bit abundance interval for the level-24 exponent-five case.

This adapts PR #47995's reduction to the finite support conditions and its
window search, including the earlier work credited below.
-/
/- Removing the large Fermat prime preserves the support constraints. -/

namespace OMA.FermatSupport46

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (budget_kernel3)

def abund (P : Finset ℕ) : ℚ := ∏ p ∈ P, (1 + 1 / (p : ℚ))

structure Bounds (Q : Finset ℕ) : Prop where
  prime : ∀ p ∈ Q, p.Prime ∧ p ≠ 2
  closed : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ Q, c ∣ p + 1 → c ∈ Q
  unique : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ Q, ∀ p' ∈ Q, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  square : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ Q, ¬ c * c ∣ p + 1
  no61 : ∀ p ∈ Q, ¬ 61 ∣ p + 1
  budget : ¬ 3 ^ 5 ∣ ∏ p ∈ Q, (p + 1)
  upper : (244 / 243) * abund Q < 2
  lower : 2 ≤ (1 + 1 / (2 : ℚ) ^ 46) * (244 / 243) * abund Q

private lemma balance_abund {P : Finset ℕ} {m : ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * 244 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 243 * ∏ p ∈ P, p) :
    (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) * abund P = 2 := by
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := prod_pos fun p hp => by exact_mod_cast (hP p hp).1.pos
  have hpos : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  have hE := congrArg (Nat.cast : ℕ → ℚ) E
  push_cast at hE
  have hf : abund P = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    unfold abund
    rw [← prod_div_distrib]
    refine prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast (hP p hp).1.pos
    field_simp
  rw [hf]
  field_simp
  rw [pow_succ] at hE
  linarith

lemma erase_seed {m r : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 5) * (∏ p ∈ P, (p + 1)) =
      2 ^ (m + 1) * 3 ^ 5 * ∏ p ∈ P, p)
    (hr : r.Prime) (hroot : r ∣ 2 ^ m + 1) (hr3 : 3 ∣ r + 1)
    (hrbig : 2 ^ 47 + 1 ≤ r) (hm : 47 ≤ m) : Bounds (P.erase r) := by
  classical
  have hr2 : r ≠ 2 := by omega
  have hrnot3 : r ≠ 3 := by omega
  have outside3 {c : ℕ} (hc : c ≠ 3) : c ∉ ({3} : Finset ℕ) := by simpa
  obtain ⟨step, seed, un, root_unique, _, sq, _, core_unique⟩ :=
    facts (m := m) (K := 3 ^ 5) (K' := 1 + 3 ^ 5) (N := {3})
      hP (prime_dvd_prime_pow (e := 5) Nat.prime_three) E
  have hrP := seed r hr hr2 (outside3 hrnot3) hroot
  have hnot : ∀ p ∈ P, ¬ r ∣ p + 1 := root_unique r hr hr2 (outside3 hrnot3) hroot
  have hQp : ∀ p ∈ P.erase r, p.Prime ∧ p ≠ 2 := fun p hp => hP p (mem_of_mem_erase hp)
  have hclosed (c : ℕ) (hc : c.Prime) (hc2 : c ≠ 2) (hc3 : c ≠ 3)
      (p : ℕ) (hp : p ∈ P.erase r) (hd : c ∣ p + 1) : c ∈ P.erase r := by
    have hpP := mem_of_mem_erase hp
    exact mem_erase.mpr ⟨fun e => hnot p hpP (e ▸ hd), step c hc hc2 (outside3 hc3) p hpP hd⟩
  have hled : ¬ 3 ^ 5 ∣ ∏ p ∈ P.erase r, (p + 1) := by
    intro hd
    have hfull : 3 ^ (5 + 1) ∣ ∏ p ∈ P, (p + 1) := by
      rw [← mul_prod_erase P (fun p => p + 1) hrP, show 3 ^ (5 + 1) = 3 * 3 ^ 5 by decide]
      exact mul_dvd_mul hr3 hd
    exact budget_kernel3 (m := m) (e := 5) (S := P) hP h3 E (Subset.rfl) (hfull.mul_left _)
  have hab := balance_abund (m := m) hP E
  have hsplit : abund P = (1 + 1 / (r : ℚ)) * abund (P.erase r) := by
    unfold abund
    exact (mul_prod_erase _ _ hrP).symm
  rw [hsplit] at hab
  let correction := (1 + 1 / (2 : ℚ) ^ m) * (1 + 1 / (r : ℚ))
  have hrpos : (0 : ℚ) < r := by exact_mod_cast hr.pos
  have heq : correction * ((244 / 243) * abund (P.erase r)) = 2 := by
    calc
      _ = (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) * ((1 + 1 / (r : ℚ)) * abund (P.erase r)) := by
        dsimp [correction]
        ring
      _ = 2 := hab
  have hcor : (1 : ℚ) < correction := by
    have hpow : (0 : ℚ) < 1 / (2 : ℚ) ^ m := by positivity
    have hrecip : (0 : ℚ) < 1 / (r : ℚ) := by positivity
    exact one_lt_mul_of_lt_of_le (by linarith) (by linarith)
  have hs : (0 : ℚ) < (244 / 243) * abund (P.erase r) := by
    apply mul_pos (by norm_num)
    exact prod_pos fun p _ => by positivity
  have hu : (244 / 243) * abund (P.erase r) < 2 := by
    rw [← heq]
    simpa only [one_mul] using mul_lt_mul_of_pos_right hcor hs
  have hrQ : (2 : ℚ) ^ 47 + 1 ≤ r := by exact_mod_cast hrbig
  have hmQ : (2 : ℚ) ^ 47 ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm
  have hcor' : correction ≤ 1 + 1 / (2 : ℚ) ^ 46 := calc
    _ ≤ (1 + 1 / (2 : ℚ) ^ 47) * (1 + 1 / ((2 : ℚ) ^ 47 + 1)) := by
      dsimp [correction]
      have h1 := one_div_le_one_div_of_le (by positivity) hmQ
      have h2 := one_div_le_one_div_of_le (by positivity) hrQ
      exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    _ = _ := by norm_num
  refine ⟨hQp, hclosed,
    fun c hc hc2 hc3 p hp p' hp' => un c hc hc2 (outside3 hc3) p (mem_of_mem_erase hp) p' (mem_of_mem_erase hp'),
    fun c hc hc2 hc3 p hp => sq c hc hc2 (outside3 hc3) p (mem_of_mem_erase hp),
    fun p hp => core_unique 61 (by decide) (by decide) (by decide) (by decide) p (mem_of_mem_erase hp),
    hled, hu, ?_⟩
  calc
    2 = correction * ((244 / 243) * abund (P.erase r)) := heq.symm
    _ ≤ (1 + 1 / (2 : ℚ) ^ 46) * ((244 / 243) * abund (P.erase r)) :=
      mul_le_mul_of_nonneg_right hcor' hs.le
    _ = _ := (mul_assoc _ _ _).symm


end OMA.FermatSupport46

/- The prime-support search for Fermat-level branches without 13.

The frontier soundness argument is from @aroth01 (PR #42246), using the arithmetic
and Graham path bounds of @adammcarter. This branch uses a new finite certificate.
The verifier uses early modular reduction and tests the lower bound at the next
live candidate as in @stubbi's optimization. Every certificate is kernel checked.
-/

namespace OMA.FermatSupport46.Support

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime three_dvd_two_pow_add_one prime_dvd_prime_pow)

-- Section 1. The checks, as computable functions on lists of numbers.

/-- The products of the sublists of a list that are at most `N`. -/
def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t =>
    let products := subProdsLe N t
    products ++ (products.map (fun d => c * d)).filter (fun d => decide (d ≤ N))

/-- `powMod v f b e` is `b ^ e % v` when `e < 4 ^ f` (two bits of the exponent at a time, so that the kernel
does the arithmetic on numerals). -/
def powMod (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % v
  | f + 1, b, e =>
    if e = 0 then 1 % v else (powMod v f b (e / 4)) ^ 4 * b ^ (e % 4) % v

/-- A certificate that the number `v` is not prime: a small proper factor, or the failure of Fermat's test to the
base 2 or 3. -/
def compOriginal (v : ℕ) : Bool :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q => v % q == 0 && Nat.blt q v) ||
    (Nat.blt v (2 ^ 64) &&
      (powMod v 32 2 (v - 1) != 1 % v || (Nat.blt 3 v && powMod v 32 3 (v - 1) != 1 % v)))

/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => c != 61 && X.all (fun x => (x + 1) % c != 0))

/-- The open members of `y :: X` from those of `X`. -/
def opensCons (y : ℕ) (X O : List ℕ) : List ℕ :=
  (if y != 61 && (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++
    O.filter (fun c => (y + 1) % c != 0)

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- The candidates of the window `[N, 2 * N - 1)`: for `3 ^ j` allowed by the ledger and `d` a product of
distinct open members of `X` with `3 ^ j * d ≤ N`, the only number `2 ^ i * 3 ^ j * d - 1` in `[N, 2 * N)`. -/
def candsA (O : List ℕ) (S N : ℕ) : List ℕ :=
  (((List.range 5).filter (fun j => (3 ^ j * S) % 3 ^ 5 != 0)).flatMap (fun j =>
    (subProdsLe (N / 3 ^ j) O).map (fun d =>
      2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))

/-- The candidates of the state `X`. -/
def cands (X : List ℕ) (N : ℕ) : List ℕ := candsA (opens X) (succProd X) N

/-- The weight of `X` alone is already too large. -/
def upOkA (Pi S : ℕ) : Bool := Nat.ble (2 * 243 * Pi) (244 * S)

/-- The weight of `X` alone is already too large. -/
def upOk (X : List ℕ) : Bool := upOkA X.prod (succProd X)

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeftA (S : ℕ) : ℕ :=
  if (3 ^ 1 * S) % 3 ^ 5 == 0 then 0 else if (3 ^ 2 * S) % 3 ^ 5 == 0 then 1 else if (3 ^ 3 * S) % 3 ^ 5 == 0 then 2 else if (3 ^ 4 * S) % 3 ^ 5 == 0 then 3 else 4

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeft (X : List ℕ) : ℕ := ledgerLeftA (succProd X)

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOkA (O : List ℕ) (S Pi N : ℕ) : Bool :=
  Nat.ble 5 N &&
    Nat.blt ((2 ^ 46 + 1) * 244 * S * (N + 1) ^ (O.length + ledgerLeftA S + 1))
      (2 * 2 ^ 46 * 243 * Pi * (N - 1) ^ (O.length + ledgerLeftA S) * (N - 3))

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOk (X : List ℕ) (N : ℕ) : Bool := lowOkA (opens X) (succProd X) X.prod N

-- Section 2. The setting and the state of the search.

/-- What is known about the set `P` of simple odd primes. -/
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  upper : (244 / 243 : ℚ) * (∏ p ∈ P, (1 + 1 / (p : ℚ))) < 2
  lower : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ)^46) * (244 / 243) * (∏ p ∈ P, (1 + 1 / (p : ℚ)))
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc61 : ∀ p ∈ P, ¬ 61 ∣ p + 1
  led : ¬ 3 ^ 5 ∣ ∏ p ∈ P, (p + 1)

/-- The state: the members of `X` are simple primes, those of `Y` are not, and every simple prime below `N` is
in `X`. -/
def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

theorem excl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∉ P) : St P X (y :: Y) N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, fun x hx => ?_, hcl⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

-- Section 3. Elementary lemmas.

theorem mem_subProdsLe (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ≤ N →
    d ∈ subProdsLe N l
  | [], _, d, hd, _ => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd, hdN => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProdsLe
    rw [List.mem_append, List.mem_filter, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd'N : d' ≤ N := (Nat.le_mul_of_pos_left d' hc.pos).trans hdN
      exact Or.inr ⟨⟨d', mem_subProdsLe N t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd) hd'N, rfl⟩,
        decide_eq_true hdN⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProdsLe N t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd) hdN)

theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 4 ^ f → powMod v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero]
    rfl
  | f + 1, b, e, h => by
    have hlt : e / 4 < 4 ^ f := by
      rw [pow_succ] at h
      omega
    by_cases he : e = 0
    · subst e
      simp [powMod]
    · rw [powMod, if_neg he, powMod_eq v f b (e / 4) hlt]
      conv_rhs => rw [← Nat.div_add_mod e 4, pow_add, pow_mul']
      rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem not_compOriginal {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : compOriginal p = false := by
  have hfermat : ∀ b : ℕ, b.Prime → b ≠ p → b ^ (p - 1) % p = 1 % p := fun b hb hbp => by
    have hcop : Nat.Coprime b p := (Nat.coprime_primes hb hp).mpr hbp
    have h := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hp] at h
    exact h
  have hsm : ∀ q ∈ [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47], 1 < q := by decide
  unfold compOriginal
  rw [Bool.or_eq_false_iff]
  refine ⟨?_, ?_⟩
  · rw [List.any_eq_false]
    intro q hq hc
    rw [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hc
    have hq1 : 1 < q := hsm q hq
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hc.1) with h | h <;> omega
  · rw [Bool.and_eq_false_iff]
    by_cases hlt : p < 2 ^ 64
    · right
      have hfuel : p - 1 < 4 ^ 32 := by
        norm_num at hlt ⊢
        omega
      rw [Bool.or_eq_false_iff, powMod_eq p 32 2 (p - 1) hfuel, hfermat 2 Nat.prime_two (Ne.symm hp2)]
      refine ⟨bne_self_eq_false' .., ?_⟩
      rw [Bool.and_eq_false_iff]
      by_cases h3 : 3 < p
      · right
        rw [powMod_eq p 32 3 (p - 1) hfuel, hfermat 3 Nat.prime_three (by omega)]
        exact bne_self_eq_false' ..
      · left
        by_contra hb
        rw [Bool.not_eq_false, Nat.blt_eq] at hb
        exact h3 hb
    · left
      by_contra hb
      rw [Bool.not_eq_false, Nat.blt_eq] at hb
      exact hlt hb


/-- Only the divisibility of the supplied factor is used in the search. -/
private inductive TrialFactors where
  | leaf (factor : ℕ)
  | split (pivot : ℕ) (left right : TrialFactors)

private def TrialFactors.lookup (v : ℕ) : TrialFactors → ℕ
  | .leaf d => d
  | .split k l r => if v < k then lookup v l else lookup v r

private def hints0 : TrialFactors := (.split 33017 (.split 17287 (.split 10921 (.split 8083 (.split 3551 (.leaf 59) (.leaf 53)) (.split 8383 (.leaf 59) (.split 9727 (.leaf 83) (.leaf 71)))) (.split 13303 (.split 12031 (.leaf 67) (.split 12191 (.leaf 53) (.leaf 73))) (.split 16147 (.leaf 53) (.split 16543 (.leaf 67) (.leaf 71))))) (.split 26023 (.split 19303 (.split 17617 (.leaf 59) (.leaf 79)) (.split 19321 (.leaf 97) (.split 24511 (.leaf 139) (.leaf 127)))) (.split 26857 (.split 26311 (.leaf 53) (.split 26623 (.leaf 83) (.leaf 79))) (.split 28381 (.leaf 107) (.split 32761 (.leaf 101) (.leaf 181)))))) (.split 55567 (.split 47071 (.split 38257 (.split 33043 (.leaf 137) (.leaf 173)) (.split 38911 (.leaf 67) (.split 39547 (.leaf 167) (.leaf 71)))) (.split 50887 (.split 47167 (.leaf 103) (.split 48703 (.leaf 101) (.leaf 113))) (.split 51943 (.leaf 151) (.split 54463 (.leaf 127) (.leaf 107))))) (.split 72511 (.split 64261 (.split 56387 (.leaf 181) (.leaf 113)) (.split 64723 (.leaf 179) (.split 70591 (.leaf 59) (.leaf 73)))) (.split 88063 (.split 75043 (.leaf 59) (.split 78943 (.leaf 101) (.leaf 89))) (.split 91451 (.leaf 83) (.split 96127 (.leaf 109) (.leaf 97)))))))

private def hints1 : TrialFactors := (.split 140927 (.split 108853 (.split 104641 (.split 100423 (.split 98303 (.leaf 227) (.leaf 197)) (.split 101767 (.leaf 233) (.split 101791 (.leaf 149) (.leaf 137)))) (.split 105631 (.split 104647 (.leaf 269) (.split 105463 (.leaf 227) (.leaf 263))) (.split 107017 (.leaf 73) (.split 107431 (.leaf 103) (.leaf 53))))) (.split 121801 (.split 109783 (.split 109477 (.leaf 199) (.leaf 83)) (.split 113401 (.leaf 311) (.split 113653 (.leaf 151) (.leaf 89)))) (.split 132841 (.split 123103 (.leaf 349) (.split 129343 (.leaf 257) (.leaf 211))) (.split 136141 (.leaf 71) (.split 138367 (.leaf 109) (.leaf 179)))))) (.split 155647 (.split 150817 (.split 146371 (.split 141727 (.leaf 53) (.leaf 239)) (.split 146431 (.leaf 197) (.split 150361 (.leaf 127) (.leaf 53)))) (.split 152687 (.split 151891 (.leaf 67) (.split 152587 (.leaf 193) (.leaf 53))) (.split 152731 (.leaf 179) (.split 154177 (.leaf 163) (.leaf 53))))) (.split 182557 (.split 158203 (.split 158173 (.leaf 317) (.leaf 61)) (.split 163201 (.leaf 281) (.split 180223 (.leaf 293) (.leaf 229)))) (.split 195067 (.split 186943 (.leaf 311) (.split 194563 (.leaf 71) (.leaf 53))) (.split 195583 (.leaf 97) (.split 195847 (.leaf 131) (.leaf 151)))))))

private def hints2 : TrialFactors := (.split 309151 (.split 264703 (.split 215071 (.split 205567 (.split 196607 (.leaf 157) (.leaf 421)) (.split 209113 (.leaf 199) (.split 214327 (.leaf 79) (.leaf 79)))) (.split 227327 (.split 225551 (.leaf 449) (.split 227287 (.leaf 283) (.leaf 167))) (.split 242917 (.leaf 59) (.split 264191 (.leaf 421) (.leaf 61))))) (.split 296671 (.split 286207 (.split 276547 (.leaf 151) (.leaf 97)) (.split 292651 (.leaf 503) (.split 292687 (.leaf 311) (.leaf 487)))) (.split 305317 (.split 304783 (.leaf 241) (.split 304921 (.leaf 67) (.leaf 73))) (.split 305467 (.leaf 211) (.split 308863 (.leaf 251) (.leaf 73)))))) (.split 389821 (.split 334003 (.split 315871 (.split 312877 (.leaf 173) (.leaf 59)) (.split 315901 (.leaf 73) (.split 320197 (.leaf 103) (.leaf 97)))) (.split 380143 (.split 350611 (.leaf 569) (.split 360403 (.leaf 67) (.leaf 383))) (.split 380467 (.leaf 97) (.split 383881 (.leaf 101) (.leaf 103))))) (.split 415033 (.split 392191 (.split 391927 (.leaf 457) (.leaf 349)) (.split 401767 (.leaf 173) (.split 407467 (.leaf 383) (.leaf 277)))) (.split 424321 (.split 417607 (.leaf 181) (.split 418567 (.leaf 179) (.leaf 89))) (.split 427543 (.leaf 211) (.split 433933 (.leaf 229) (.leaf 293)))))))

private def hints3 : TrialFactors := (.split 627883 (.split 560011 (.split 516601 (.split 451091 (.split 450733 (.leaf 149) (.leaf 167)) (.split 454591 (.leaf 317) (.split 492493 (.leaf 83) (.leaf 587)))) (.split 526663 (.split 525271 (.leaf 359) (.split 526333 (.leaf 61) (.leaf 107))) (.split 544567 (.leaf 283) (.split 544573 (.leaf 131) (.leaf 227))))) (.split 610751 (.split 580897 (.split 566221 (.leaf 103) (.leaf 137)) (.split 585631 (.leaf 151) (.split 610663 (.leaf 271) (.leaf 313)))) (.split 616711 (.split 610927 (.leaf 149) (.split 611563 (.leaf 179) (.leaf 283))) (.split 617821 (.leaf 149) (.split 627863 (.leaf 53) (.leaf 139)))))) (.split 760663 (.split 652807 (.split 632783 (.split 632767 (.leaf 131) (.leaf 53)) (.split 636583 (.leaf 191) (.split 651787 (.leaf 53) (.leaf 269)))) (.split 731707 (.split 730231 (.leaf 107) (.split 731701 (.leaf 61) (.leaf 409))) (.split 744241 (.leaf 67) (.split 757573 (.leaf 751) (.leaf 131))))) (.split 835231 (.split 814441 (.split 808141 (.leaf 107) (.leaf 229)) (.split 822271 (.leaf 71) (.split 826261 (.leaf 89) (.leaf 79)))) (.split 845311 (.split 836167 (.leaf 523) (.split 845023 (.leaf 71) (.leaf 83))) (.split 850327 (.leaf 887) (.split 859063 (.leaf 199) (.leaf 61)))))))

private def hints4 : TrialFactors := (.split 1127551 (.split 975607 (.split 907261 (.split 869047 (.split 868981 (.leaf 787) (.leaf 181)) (.split 902107 (.leaf 379) (.split 907201 (.leaf 419) (.leaf 53)))) (.split 971647 (.split 909163 (.leaf 149) (.split 971623 (.leaf 181) (.leaf 401))) (.split 971743 (.leaf 229) (.split 975487 (.leaf 881) (.leaf 127))))) (.split 1056751 (.split 1035583 (.split 999121 (.leaf 311) (.leaf 191)) (.split 1048511 (.leaf 137) (.split 1052383 (.leaf 487) (.leaf 59)))) (.split 1106191 (.split 1056767 (.leaf 563) (.split 1105471 (.leaf 53) (.leaf 151))) (.split 1106431 (.leaf 59) (.split 1123753 (.leaf 241) (.leaf 199)))))) (.split 1221343 (.split 1194217 (.split 1160191 (.split 1133617 (.leaf 71) (.leaf 53)) (.split 1171327 (.leaf 569) (.split 1186687 (.leaf 59) (.leaf 523)))) (.split 1207711 (.split 1195903 (.leaf 167) (.split 1202911 (.leaf 331) (.leaf 211))) (.split 1220683 (.leaf 53) (.split 1221271 (.leaf 947) (.leaf 71))))) (.split 1252981 (.split 1223503 (.split 1221887 (.leaf 67) (.leaf 683)) (.split 1236607 (.leaf 83) (.split 1243063 (.leaf 71) (.leaf 89)))) (.split 1265567 (.split 1253233 (.leaf 163) (.split 1253743 (.leaf 877) (.leaf 89))) (.split 1303583 (.leaf 61) (.split 1310983 (.leaf 89) (.leaf 181)))))))

private def hints5 : TrialFactors := (.split 1804343 (.split 1572863 (.split 1539907 (.split 1491487 (.split 1398013 (.leaf 1013) (.leaf 173)) (.split 1501183 (.leaf 67) (.split 1509103 (.leaf 1103) (.leaf 347)))) (.split 1566973 (.split 1540093 (.leaf 167) (.split 1559287 (.leaf 271) (.leaf 113))) (.split 1567231 (.leaf 373) (.split 1572541 (.leaf 661) (.leaf 89))))) (.split 1703623 (.split 1674367 (.split 1628287 (.leaf 71) (.leaf 211)) (.split 1690111 (.leaf 547) (.split 1700701 (.leaf 701) (.leaf 89)))) (.split 1800031 (.split 1710481 (.leaf 509) (.split 1738111 (.leaf 113) (.leaf 317))) (.split 1804111 (.leaf 59) (.split 1804223 (.leaf 311) (.leaf 521)))))) (.split 1965857 (.split 1818493 (.split 1809151 (.split 1804367 (.leaf 1109) (.leaf 241)) (.split 1818301 (.leaf 71) (.split 1818463 (.leaf 541) (.leaf 167)))) (.split 1948831 (.split 1924717 (.leaf 151) (.split 1928263 (.leaf 293) (.leaf 97))) (.split 1950847 (.leaf 257) (.split 1950967 (.leaf 127) (.leaf 479))))) (.split 2080513 (.split 1969951 (.split 1969663 (.leaf 353) (.leaf 379)) (.split 1970047 (.leaf 59) (.split 2017207 (.leaf 139) (.leaf 797)))) (.split 2108023 (.split 2096767 (.leaf 71) (.split 2104831 (.leaf 233) (.leaf 829))) (.split 2113277 (.leaf 827) (.split 2115583 (.leaf 73) (.leaf 197)))))))

private def hints6 : TrialFactors := (.split 2883583 (.split 2443711 (.split 2323771 (.split 2264887 (.split 2240383 (.leaf 59) (.leaf 881)) (.split 2289241 (.leaf 179) (.split 2289631 (.leaf 337) (.leaf 839)))) (.split 2405503 (.split 2323903 (.leaf 109) (.split 2341501 (.leaf 491) (.leaf 89))) (.split 2442751 (.leaf 97) (.split 2443603 (.leaf 97) (.leaf 59))))) (.split 2549221 (.split 2531071 (.split 2505211 (.leaf 167) (.leaf 199)) (.split 2531327 (.leaf 89) (.split 2546023 (.leaf 67) (.leaf 89)))) (.split 2621623 (.split 2607151 (.leaf 883) (.split 2607463 (.leaf 59) (.leaf 577))) (.split 2647423 (.leaf 227) (.split 2786263 (.leaf 467) (.leaf 53)))))) (.split 3133951 (.split 3014623 (.split 2926463 (.split 2903981 (.leaf 743) (.leaf 67)) (.split 2949607 (.leaf 241) (.split 3006463 (.leaf 811) (.leaf 59)))) (.split 3121147 (.split 3029693 (.leaf 641) (.split 3046867 (.leaf 859) (.leaf 97))) (.split 3133687 (.leaf 937) (.split 3133693 (.leaf 577) (.leaf 79))))) (.split 3257767 (.split 3145343 (.split 3145213 (.leaf 379) (.leaf 761)) (.split 3213823 (.leaf 61) (.split 3231133 (.leaf 131) (.leaf 271)))) (.split 3400783 (.split 3346423 (.leaf 523) (.split 3348607 (.leaf 1733) (.leaf 709))) (.split 3400853 (.leaf 503) (.split 3401407 (.leaf 67) (.leaf 311)))))))

private def hints7 : TrialFactors := (.split 4194031 (.split 3628861 (.split 3485707 (.split 3429247 (.split 3421183 (.leaf 797) (.leaf 109)) (.split 3440587 (.leaf 137) (.split 3476191 (.leaf 1607) (.leaf 1129)))) (.split 3608687 (.split 3485893 (.leaf 1619) (.split 3513343 (.leaf 401) (.leaf 281))) (.split 3608831 (.leaf 67) (.split 3628831 (.leaf 101) (.leaf 131))))) (.split 3932177 (.split 3637247 (.split 3636433 (.leaf 1427) (.leaf 97)) (.split 3871213 (.leaf 61) (.split 3871561 (.leaf 1303) (.leaf 97)))) (.split 4039201 (.split 3939967 (.leaf 1733) (.split 4034431 (.leaf 53) (.leaf 367))) (.split 4039933 (.leaf 139) (.split 4160773 (.leaf 509) (.leaf 113)))))) (.split 4535287 (.split 4388863 (.split 4226941 (.split 4210903 (.leaf 79) (.leaf 53)) (.split 4227007 (.leaf 83) (.split 4227071 (.leaf 1657) (.leaf 829)))) (.split 4403863 (.split 4390783 (.leaf 223) (.split 4391143 (.leaf 83) (.leaf 509))) (.split 4409863 (.leaf 443) (.split 4509247 (.leaf 257) (.leaf 269))))) (.split 4685311 (.split 4640743 (.split 4575223 (.leaf 1091) (.leaf 89)) (.split 4640767 (.leaf 983) (.split 4648453 (.leaf 2069) (.leaf 587)))) (.split 4848593 (.split 4783543 (.leaf 337) (.split 4847837 (.leaf 59) (.leaf 307))) (.split 4878751 (.leaf 239) (.split 4885087 (.leaf 877) (.leaf 73)))))))

private def hints8 : TrialFactors := (.split 5767123 (.split 5062271 (.split 4941823 (.split 4887121 (.split 4886911 (.leaf 101) (.leaf 59)) (.split 4887403 (.leaf 1973) (.split 4903621 (.leaf 563) (.leaf 167)))) (.split 4980697 (.split 4946911 (.leaf 439) (.split 4949767 (.leaf 151) (.leaf 457))) (.split 5022911 (.leaf 1747) (.split 5023103 (.leaf 73) (.leaf 929))))) (.split 5222983 (.split 5092201 (.split 5062627 (.leaf 167) (.leaf 1847)) (.split 5213743 (.leaf 67) (.split 5220967 (.leaf 71) (.leaf 103)))) (.split 5343931 (.split 5293471 (.leaf 271) (.split 5335423 (.leaf 491) (.leaf 79))) (.split 5572381 (.leaf 1069) (.split 5593813 (.leaf 811) (.leaf 1423)))))) (.split 6241541 (.split 6034681 (.split 5853103 (.split 5852543 (.leaf 61) (.leaf 751)) (.split 6028207 (.leaf 2053) (.split 6029311 (.leaf 59) (.leaf 103)))) (.split 6159631 (.split 6059387 (.leaf 83) (.split 6093823 (.leaf 89) (.leaf 79))) (.split 6237151 (.leaf 1607) (.split 6238207 (.leaf 313) (.leaf 107))))) (.split 6463783 (.split 6290287 (.split 6242303 (.leaf 829) (.leaf 73)) (.split 6291407 (.leaf 1019) (.split 6428287 (.leaf 1873) (.leaf 97)))) (.split 6662143 (.split 6464791 (.leaf 353) (.split 6513151 (.leaf 389) (.leaf 257))) (.split 6760063 (.leaf 71) (.split 6801481 (.leaf 191) (.leaf 1867)))))))

private def hints9 : TrialFactors := (.split 7795327 (.split 7217471 (.split 6942973 (.split 6827773 (.split 6823087 (.leaf 953) (.leaf 313)) (.split 6857761 (.leaf 157) (.split 6875647 (.leaf 347) (.leaf 181)))) (.split 7111231 (.split 6950767 (.leaf 109) (.split 6952447 (.leaf 61) (.leaf 73))) (.split 7216393 (.leaf 523) (.split 7216511 (.leaf 1367) (.leaf 71))))) (.split 7257631 (.split 7255543 (.split 7217647 (.leaf 107) (.leaf 59)) (.split 7256323 (.leaf 73) (.split 7256761 (.leaf 229) (.leaf 641)))) (.split 7710697 (.split 7273207 (.leaf 3061) (.split 7273471 (.leaf 83) (.leaf 113))) (.split 7773151 (.leaf 1069) (.split 7773823 (.leaf 71) (.leaf 673)))))) (.split 8782303 (.split 8015263 (.split 7880701 (.split 7879903 (.leaf 373) (.leaf 1307)) (.split 7900621 (.leaf 283) (.split 7960663 (.leaf 113) (.leaf 227)))) (.split 8391821 (.split 8387551 (.leaf 107) (.split 8387923 (.leaf 137) (.leaf 683))) (.split 8452607 (.leaf 257) (.split 8781823 (.leaf 173) (.leaf 1973))))) (.split 9017923 (.split 8851327 (.split 8837767 (.leaf 1663) (.leaf 97)) (.split 8863741 (.leaf 313) (.split 8948903 (.leaf 881) (.leaf 101)))) (.split 9156991 (.split 9019391 (.leaf 71) (.split 9069901 (.leaf 227) (.leaf 89))) (.split 9213901 (.leaf 647) (.split 9295087 (.leaf 163) (.leaf 53)))))))

private def hints10 : TrialFactors := (.split 10428073 (.split 9772031 (.split 9604603 (.split 9492487 (.split 9449701 (.leaf 631) (.leaf 269)) (.split 9566503 (.leaf 71) (.split 9601453 (.leaf 541) (.leaf 1279)))) (.split 9697703 (.split 9676231 (.leaf 179) (.split 9697187 (.leaf 151) (.leaf 97))) (.split 9757567 (.leaf 653) (.split 9765127 (.leaf 199) (.leaf 71))))) (.split 9797527 (.split 9773383 (.split 9773327 (.leaf 457) (.leaf 79)) (.split 9773677 (.leaf 449) (.split 9797503 (.leaf 53) (.leaf 71)))) (.split 9959647 (.split 9818623 (.leaf 53) (.split 9894727 (.leaf 157) (.leaf 181))) (.split 10184407 (.leaf 1747) (.split 10427203 (.leaf 619) (.leaf 401)))))) (.split 11930887 (.split 11705087 (.split 10725151 (.split 10444087 (.leaf 59) (.leaf 97)) (.split 11532883 (.leaf 1423) (.split 11614403 (.leaf 479) (.leaf 1571)))) (.split 11707327 (.split 11705783 (.leaf 97) (.split 11707291 (.leaf 113) (.leaf 1019))) (.split 11800231 (.leaf 89) (.split 11907901 (.leaf 73) (.leaf 127))))) (.split 12069373 (.split 12025121 (.split 12023653 (.leaf 179) (.leaf 251)) (.split 12057151 (.leaf 113) (.split 12069247 (.leaf 769) (.leaf 1109)))) (.split 12187471 (.split 12072097 (.leaf 1721) (.split 12119801 (.leaf 313) (.leaf 2551))) (.split 12481813 (.leaf 83) (.split 12534733 (.leaf 557) (.leaf 449)))))))

private def hints11 : TrialFactors := (.split 14511103 (.split 13745023 (.split 12930271 (.split 12581311 (.split 12548611 (.leaf 113) (.leaf 71)) (.split 12927073 (.leaf 61) (.split 12927583 (.leaf 109) (.leaf 67)))) (.split 13575607 (.split 13328383 (.leaf 73) (.split 13497943 (.leaf 653) (.leaf 101))) (.split 13631461 (.leaf 67) (.split 13716991 (.leaf 557) (.leaf 151))))) (.split 13904767 (.split 13794061 (.split 13762351 (.leaf 173) (.leaf 53)) (.split 13832383 (.leaf 1061) (.split 13903711 (.leaf 1451) (.leaf 359)))) (.split 14222371 (.split 13942633 (.leaf 61) (.split 13943581 (.leaf 67) (.leaf 229))) (.split 14297341 (.leaf 73) (.split 14396203 (.leaf 71) (.leaf 1447)))))) (.split 16202623 (.split 15758521 (.split 14515327 (.split 14514341 (.leaf 97) (.leaf 293)) (.split 14546173 (.leaf 1931) (.split 15545983 (.leaf 1523) (.leaf 83)))) (.split 16137727 (.split 15759871 (.leaf 71) (.split 15985951 (.leaf 541) (.leaf 1249))) (.split 16156807 (.leaf 1889) (.split 16200823 (.leaf 2389) (.leaf 983))))) (.split 16777087 (.split 16775071 (.split 16646143 (.leaf 337) (.leaf 113)) (.split 16775167 (.leaf 1447) (.split 16776103 (.leaf 1531) (.leaf 191)))) (.split 17702647 (.split 16817167 (.leaf 71) (.split 16904191 (.leaf 317) (.leaf 53))) (.split 17702911 (.leaf 1553) (.split 17727103 (.leaf 127) (.leaf 937)))))))

private def hints12 : TrialFactors := (.split 19546507 (.split 19246321 (.split 18037247 (.split 17998423 (.split 17897783 (.leaf 457) (.leaf 107)) (.split 18036223 (.leaf 1619) (.split 18036973 (.leaf 139) (.leaf 4241)))) (.split 18732211 (.split 18590527 (.leaf 97) (.split 18722887 (.leaf 157) (.leaf 1693))) (.split 18735103 (.leaf 3581) (.split 19202173 (.leaf 2617) (.leaf 1667))))) (.split 19396963 (.split 19254127 (.split 19246333 (.leaf 1571) (.leaf 1259)) (.split 19304287 (.leaf 2099) (.split 19395407 (.leaf 761) (.leaf 2683)))) (.split 19541503 (.split 19527847 (.leaf 61) (.split 19540351 (.leaf 1123) (.leaf 373))) (.split 19541887 (.leaf 6101) (.split 19544047 (.leaf 2357) (.leaf 79)))))) (.split 20248573 (.split 19799047 (.split 19546777 (.split 19546607 (.leaf 1733) (.leaf 3847)) (.split 19549951 (.leaf 683) (.split 19787623 (.leaf 53) (.leaf 139)))) (.split 20091583 (.split 20047711 (.leaf 181) (.split 20090383 (.leaf 61) (.leaf 113))) (.split 20217853 (.leaf 1609) (.split 20219977 (.leaf 67) (.leaf 53))))) (.split 20883601 (.split 20368807 (.split 20250623 (.leaf 107) (.leaf 79)) (.split 20369023 (.leaf 79) (.split 20720443 (.leaf 137) (.leaf 107)))) (.split 20975743 (.split 20888191 (.leaf 557) (.split 20890921 (.leaf 4877) (.leaf 73))) (.split 21173821 (.leaf 71) (.split 21173863 (.leaf 127) (.leaf 163)))))))

private def hints13 : TrialFactors := (.split 25165631 (.split 24416383 (.split 22436221 (.split 21450271 (.split 21375421 (.leaf 2551) (.leaf 563)) (.split 22075783 (.leaf 83) (.split 22378183 (.leaf 2543) (.leaf 1013)))) (.split 23414591 (.split 23068627 (.leaf 859) (.split 23414527 (.leaf 149) (.leaf 101))) (.split 24112831 (.leaf 239) (.split 24341503 (.leaf 67) (.leaf 131))))) (.split 25069567 (.split 24608767 (.split 24568447 (.leaf 59) (.leaf 79)) (.split 24948733 (.leaf 89) (.split 25068541 (.leaf 941) (.leaf 89)))) (.split 25162723 (.split 25160671 (.leaf 1307) (.split 25161151 (.leaf 2531) (.leaf 2027))) (.split 25162727 (.leaf 227) (.split 25162751 (.leaf 113) (.leaf 787)))))) (.split 27210751 (.split 26309887 (.split 25854151 (.split 25713151 (.leaf 233) (.leaf 83)) (.split 26058751 (.leaf 617) (.split 26076097 (.leaf 181) (.leaf 61)))) (.split 26968063 (.split 26557477 (.leaf 347) (.split 26722567 (.leaf 241) (.leaf 6659))) (.split 27000703 (.leaf 643) (.split 27152407 (.leaf 157) (.leaf 353))))) (.split 27431647 (.split 27259543 (.split 27211727 (.leaf 4259) (.leaf 1621)) (.split 27259621 (.leaf 53) (.split 27262897 (.leaf 6803) (.leaf 59)))) (.split 27592273 (.split 27526207 (.leaf 137) (.split 27578833 (.leaf 79) (.leaf 3571))) (.split 27666607 (.leaf 1171) (.split 27809791 (.leaf 1163) (.leaf 191)))))))

private def hints14 : TrialFactors := (.split 32060983 (.split 30970657 (.split 28869887 (.split 28444903 (.split 28103743 (.leaf 257) (.leaf 2111)) (.split 28534783 (.leaf 59) (.split 28867583 (.leaf 109) (.leaf 3391)))) (.split 28946431 (.split 28870507 (.leaf 269) (.split 28870591 (.leaf 61) (.leaf 103))) (.split 29097983 (.leaf 1129) (.split 30797791 (.leaf 877) (.leaf 97))))) (.split 31215607 (.split 30974623 (.split 30972511 (.leaf 2801) (.leaf 53)) (.split 31092223 (.leaf 2887) (.split 31096831 (.leaf 1307) (.leaf 6113)))) (.split 31457423 (.split 31219711 (.leaf 349) (.split 31457417 (.leaf 107) (.leaf 409))) (.split 31519231 (.leaf 131) (.split 31522807 (.leaf 467) (.leaf 101)))))) (.split 33812447 (.split 33550207 (.split 33062023 (.split 32269591 (.leaf 251) (.leaf 103)) (.split 33288223 (.leaf 877) (.split 33546263 (.leaf 887) (.leaf 8821)))) (.split 33562883 (.split 33552223 (.leaf 761) (.split 33552383 (.leaf 569) (.leaf 643))) (.split 33677311 (.leaf 7349) (.split 33810383 (.leaf 191) (.leaf 109))))) (.split 35955223 (.split 35405311 (.split 33816317 (.leaf 6427) (.leaf 257)) (.split 35450647 (.leaf 617) (.split 35840767 (.leaf 953) (.leaf 787)))) (.split 36627967 (.split 36231751 (.leaf 2251) (.split 36627901 (.leaf 6113) (.leaf 3259))) (.split 36630151 (.leaf 59) (.split 36634111 (.leaf 773) (.leaf 439)))))))

private def hints15 : TrialFactors := (.split 39534883 (.split 38494207 (.split 37971943 (.split 37465633 (.split 37187377 (.leaf 67) (.leaf 1823)) (.split 37480447 (.leaf 6581) (.split 37969951 (.leaf 379) (.leaf 257)))) (.split 38470051 (.split 38403613 (.leaf 173) (.split 38420167 (.leaf 157) (.leaf 127))) (.split 38488063 (.leaf 73) (.split 38492647 (.leaf 257) (.leaf 61))))) (.split 38797237 (.split 38704927 (.split 38608567 (.leaf 211) (.leaf 181)) (.split 38705287 (.leaf 61) (.split 38792353 (.leaf 1381) (.leaf 151)))) (.split 39094711 (.split 39088121 (.leaf 73) (.split 39094567 (.leaf 269) (.leaf 67))) (.split 39099391 (.leaf 593) (.split 39295117 (.leaf 67) (.leaf 2243)))))) (.split 40787941 (.split 40440247 (.split 40414393 (.split 40083391 (.leaf 131) (.leaf 557)) (.split 40428307 (.leaf 193) (.split 40435711 (.leaf 599) (.leaf 97)))) (.split 40500727 (.split 40496297 (.leaf 2633) (.split 40500223 (.leaf 1913) (.leaf 239))) (.split 40501247 (.leaf 59) (.split 40737943 (.leaf 2963) (.leaf 67))))) (.split 42739447 (.split 41779831 (.split 41714303 (.leaf 101) (.leaf 937)) (.split 42346963 (.leaf 3529) (.split 42405553 (.leaf 251) (.leaf 61)))) (.split 44872447 (.split 43081957 (.leaf 857) (.split 44736511 (.leaf 2113) (.leaf 16381))) (.split 45088423 (.leaf 1087) (.split 46131703 (.leaf 1213) (.leaf 1867)))))))

private def hints16 : TrialFactors := (.split 50321407 (.split 48195841 (.split 46829567 (.split 46725001 (.split 46458767 (.leaf 4297) (.leaf 193)) (.split 46820287 (.leaf 199) (.split 46829183 (.leaf 167) (.leaf 337)))) (.split 47825143 (.split 47200927 (.leaf 367) (.split 47641591 (.leaf 607) (.leaf 113))) (.split 48103423 (.leaf 2213) (.split 48192901 (.leaf 71) (.leaf 137))))) (.split 49283071 (.split 48288391 (.split 48234127 (.leaf 73) (.leaf 7477)) (.split 48470423 (.leaf 2069) (.split 48472351 (.leaf 83) (.leaf 173)))) (.split 50139007 (.split 49808383 (.leaf 13469) (.split 49897213 (.leaf 83) (.leaf 1499))) (.split 50143231 (.leaf 53) (.split 50200063 (.leaf 233) (.leaf 53)))))) (.split 52114423 (.split 50331251 (.split 50323453 (.split 50323423 (.leaf 22739) (.leaf 4099)) (.split 50325427 (.leaf 197) (.split 50325503 (.leaf 61) (.leaf 1201)))) (.split 50331583 (.split 50331263 (.leaf 2707) (.split 50331503 (.leaf 97) (.leaf 53))) (.split 50331647 (.leaf 1289) (.split 51423871 (.leaf 7669) (.leaf 97))))) (.split 53576671 (.split 53114917 (.split 52124287 (.leaf 53) (.leaf 359)) (.split 53514751 (.leaf 1283) (.split 53533021 (.leaf 61) (.leaf 53)))) (.split 53844481 (.split 53576701 (.leaf 71) (.split 53579521 (.leaf 3389) (.leaf 443))) (.split 54419251 (.leaf 1123) (.split 54421903 (.leaf 997) (.leaf 5879)))))))

private def hints17 : TrialFactors := (.split 61704421 (.split 57608723 (.split 55326223 (.split 54547621 (.split 54423547 (.leaf 149) (.leaf 59)) (.split 55157671 (.leaf 1487) (.split 55179181 (.leaf 4993) (.leaf 1753)))) (.split 56463853 (.split 55614847 (.leaf 53) (.split 56213503 (.leaf 241) (.leaf 1867))) (.split 56889487 (.leaf 109) (.split 56889823 (.leaf 15497) (.leaf 863))))) (.split 58185727 (.split 57739771 (.split 57739007 (.leaf 83) (.leaf 2671)) (.split 58060927 (.leaf 239) (.split 58062331 (.leaf 67) (.leaf 829)))) (.split 58195967 (.split 58188863 (.leaf 5233) (.split 58191871 (.leaf 4289) (.leaf 383))) (.split 61595353 (.leaf 197) (.split 61595647 (.leaf 3583) (.leaf 233)))))) (.split 64550911 (.split 62430847 (.split 62186071 (.split 62185471 (.leaf 1447) (.leaf 241)) (.split 62187007 (.leaf 601) (.split 62193247 (.leaf 109) (.leaf 593)))) (.split 62438911 (.split 62431231 (.leaf 1567) (.split 62434663 (.leaf 101) (.leaf 179))) (.split 62920867 (.leaf 229) (.split 64133983 (.leaf 3011) (.leaf 3391))))) (.split 67092527 (.split 66576193 (.split 64638943 (.leaf 113) (.leaf 18379)) (.split 66609001 (.leaf 61) (.split 67092503 (.leaf 229) (.leaf 1279)))) (.split 67104727 (.split 67096573 (.leaf 67) (.split 67104671 (.leaf 397) (.leaf 1187))) (.split 67104733 (.leaf 71) (.split 67104761 (.leaf 79) (.leaf 5939)))))))

private def hints18 : TrialFactors := (.split 74257153 (.split 71591423 (.split 67632127 (.split 67125767 (.split 67125763 (.leaf 631) (.leaf 73)) (.split 67620863 (.leaf 12433) (.split 67624891 (.leaf 461) (.leaf 10909)))) (.split 70796287 (.split 70252543 (.leaf 2843) (.split 70258303 (.leaf 2609) (.leaf 751))) (.split 70803001 (.leaf 53) (.split 71591231 (.leaf 887) (.leaf 5527))))) (.split 72476671 (.split 72148991 (.split 72146323 (.leaf 2803) (.leaf 647)) (.split 72163327 (.leaf 307) (.split 72476407 (.leaf 599) (.leaf 139)))) (.split 73260217 (.split 72551551 (.leaf 103) (.split 72559231 (.leaf 229) (.leaf 71))) (.split 73610791 (.leaf 151) (.split 74252287 (.leaf 73) (.leaf 151)))))) (.split 76975543 (.split 74850361 (.split 74375263 (.split 74362111 (.leaf 4217) (.leaf 61)) (.split 74841847 (.leaf 9001) (.split 74842111 (.leaf 83) (.leaf 101)))) (.split 75943927 (.split 74960383 (.leaf 137) (.split 74964991 (.leaf 3361) (.leaf 113))) (.split 76545463 (.leaf 439) (.split 76545901 (.leaf 4987) (.leaf 97))))) (.split 77594623 (.split 77016487 (.split 76986367 (.leaf 211) (.leaf 163)) (.split 77416447 (.leaf 3137) (.split 77480503 (.leaf 14387) (.leaf 2399)))) (.split 78176243 (.split 77621503 (.leaf 61) (.split 78061567 (.leaf 4253) (.leaf 317))) (.split 78181591 (.leaf 9461) (.split 78186431 (.leaf 3413) (.leaf 73)))))))

private def hints19 : TrialFactors := (.split 89456767 (.split 81475231 (.split 79157521 (.split 78187111 (.split 78186623 (.leaf 53) (.leaf 59)) (.split 79069183 (.leaf 233) (.split 79142911 (.leaf 4999) (.leaf 79)))) (.split 80790727 (.split 79196191 (.leaf 2053) (.split 79209343 (.leaf 641) (.leaf 67))) (.split 80881663 (.leaf 1733) (.split 80996351 (.leaf 67) (.leaf 173))))) (.split 83423503 (.split 82777361 (.split 81475783 (.leaf 443) (.leaf 919)) (.split 83236561 (.leaf 53) (.split 83247277 (.leaf 277) (.leaf 79)))) (.split 85775071 (.split 83428607 (.leaf 859) (.split 83769877 (.leaf 643) (.leaf 181))) (.split 89146501 (.leaf 409) (.split 89456701 (.leaf 1153) (.leaf 11251)))))) (.split 93649663 (.split 90177277 (.split 89511943 (.split 89462101 (.leaf 1033) (.leaf 211)) (.split 89512693 (.leaf 73) (.split 90166441 (.leaf 131) (.leaf 2137)))) (.split 92926153 (.split 92263333 (.leaf 113) (.split 92273983 (.leaf 149) (.leaf 683))) (.split 93646831 (.leaf 73) (.split 93646843 (.leaf 499) (.leaf 223))))) (.split 96468247 (.split 93658351 (.split 93657847 (.leaf 197) (.leaf 2477)) (.split 94401511 (.leaf 10357) (.split 96456847 (.leaf 193) (.leaf 1013)))) (.split 96950207 (.split 96468991 (.leaf 1789) (.split 96940847 (.leaf 83) (.leaf 89))) (.split 96951853 (.leaf 311) (.split 96958447 (.leaf 113) (.leaf 67)))))))

private def hints20 : TrialFactors := (.split 108846587 (.split 100651007 (.split 100274221 (.split 97499071 (.split 97062463 (.leaf 61) (.leaf 269)) (.split 98553547 (.leaf 8629) (.split 98565391 (.leaf 167) (.leaf 487)))) (.split 100640767 (.split 100277887 (.leaf 2971) (.split 100401151 (.leaf 1777) (.leaf 131))) (.split 100650463 (.leaf 67) (.split 100650911 (.leaf 22613) (.leaf 17291))))) (.split 106229797 (.split 103453183 (.split 103434313 (.leaf 6761) (.leaf 223)) (.split 104248831 (.leaf 463) (.split 105237967 (.leaf 977) (.leaf 449)))) (.split 107065957 (.split 106249063 (.leaf 487) (.split 106594303 (.leaf 12899) (.leaf 1873))) (.split 108838823 (.leaf 1877) (.split 108838843 (.leaf 61) (.leaf 4673)))))) (.split 115177291 (.split 110098063 (.split 109471231 (.split 109101127 (.leaf 7829) (.leaf 613)) (.split 109735201 (.leaf 211) (.split 110010367 (.leaf 16069) (.leaf 389)))) (.split 113767903 (.split 110592721 (.leaf 313) (.split 112072991 (.leaf 283) (.leaf 83))) (.split 113779711 (.leaf 193) (.split 114220291 (.leaf 53) (.leaf 1021))))) (.split 116124563 (.split 115477931 (.split 115217447 (.leaf 35363) (.leaf 2633)) (.split 115479523 (.leaf 107) (.split 116088757 (.leaf 179) (.leaf 1181)))) (.split 116383711 (.split 116377061 (.leaf 113) (.split 116377727 (.leaf 887) (.leaf 67))) (.split 122222263 (.leaf 1213) (.split 123882631 (.leaf 6653) (.leaf 1283)))))))

private def hints21 : TrialFactors := (.split 135233023 (.split 125837951 (.split 124861951 (.split 123903223 (.split 123896053 (.leaf 89) (.leaf 373)) (.split 124387327 (.leaf 6827) (.split 124847221 (.leaf 883) (.leaf 577)))) (.split 124878847 (.split 124863601 (.leaf 4723) (.split 124878253 (.leaf 53) (.leaf 73))) (.split 125574373 (.leaf 71) (.split 125581711 (.leaf 131) (.leaf 263))))) (.split 134185003 (.split 128244223 (.split 125837983 (.leaf 139) (.leaf 6829)) (.split 133168897 (.leaf 3821) (.split 134176513 (.leaf 109) (.leaf 4973)))) (.split 134216671 (.split 134193151 (.leaf 131) (.split 134209343 (.leaf 1381) (.leaf 229))) (.split 134709247 (.leaf 229) (.split 134743423 (.leaf 2749) (.leaf 6521)))))) (.split 141621247 (.split 135265271 (.split 135241723 (.split 135238783 (.leaf 1277) (.leaf 6133)) (.split 135241727 (.leaf 71) (.split 135249017 (.leaf 101) (.leaf 61)))) (.split 140516863 (.split 135266303 (.leaf 6101) (.split 140486383 (.leaf 127) (.leaf 73))) (.split 141592543 (.leaf 991) (.split 141606007 (.leaf 293) (.leaf 3539))))) (.split 144310267 (.split 143995393 (.split 143182463 (.leaf 53) (.leaf 103)) (.split 144293887 (.leaf 263) (.split 144295807 (.leaf 107) (.leaf 12917)))) (.split 145092097 (.split 144326563 (.leaf 2239) (.split 144326647 (.leaf 229) (.leaf 15349))) (.split 145111753 (.leaf 6229) (.split 148503871 (.leaf 1289) (.leaf 269)))))))

private def hints22 : TrialFactors := (.split 159382297 (.split 155188951 (.split 153941653 (.split 149683711 (.split 148749511 (.leaf 61) (.leaf 3623)) (.split 151879807 (.leaf 739) (.split 153623263 (.leaf 313) (.leaf 409)))) (.split 155163263 (.split 153951103 (.leaf 127) (.split 153972703 (.leaf 829) (.leaf 3701))) (.split 155170153 (.leaf 4423) (.split 155188063 (.leaf 61) (.leaf 157))))) (.split 156378253 (.split 156372847 (.split 156121087 (.leaf 67) (.leaf 2683)) (.split 156372863 (.leaf 281) (.split 156373247 (.leaf 991) (.leaf 317)))) (.split 156760447 (.split 156396853 (.leaf 107) (.split 156760441 (.leaf 79) (.leaf 15581))) (.split 158109157 (.leaf 139) (.split 158159383 (.leaf 229) (.leaf 241)))))) (.split 165555167 (.split 161985191 (.split 161644543 (.split 160333567 (.leaf 9967) (.leaf 683)) (.split 161978623 (.leaf 239) (.split 161984597 (.leaf 457) (.leaf 541)))) (.split 162951541 (.split 161985211 (.leaf 17609) (.split 162004223 (.leaf 229) (.leaf 2341))) (.split 165553643 (.leaf 127) (.split 165554723 (.leaf 191) (.leaf 1259))))) (.split 167119327 (.split 166857727 (.split 166849783 (.leaf 73) (.leaf 1583)) (.split 166858687 (.leaf 53) (.split 166858751 (.leaf 5087) (.leaf 967)))) (.split 178305703 (.split 170957791 (.leaf 719) (.split 171550207 (.leaf 1571) (.leaf 347))) (.split 178913311 (.leaf 101) (.split 178913341 (.leaf 59) (.leaf 617)))))))

private def hints23 : TrialFactors := (.split 193900403 (.split 187292921 (.split 184548841 (.split 178990303 (.split 178945783 (.leaf 89) (.leaf 113)) (.split 179010217 (.leaf 89) (.split 180332023 (.leaf 317) (.leaf 53)))) (.split 186805951 (.split 185836051 (.leaf 317) (.split 185853323 (.leaf 12433) (.leaf 487))) (.split 186901471 (.leaf 127) (.split 187281407 (.leaf 821) (.leaf 61))))) (.split 192380107 (.split 188802937 (.split 187315903 (.leaf 557) (.leaf 103)) (.split 190909951 (.leaf 227) (.split 191430583 (.leaf 227) (.leaf 401)))) (.split 192936511 (.split 192389473 (.leaf 157) (.split 192401947 (.leaf 1493) (.leaf 223))) (.split 193880227 (.leaf 347) (.split 193897663 (.leaf 1811) (.leaf 71)))))) (.split 201300863 (.split 199752197 (.split 193916927 (.split 193916543 (.leaf 1289) (.leaf 73)) (.split 194999551 (.leaf 113) (.split 197131723 (.leaf 373) (.leaf 83)))) (.split 200556541 (.split 199753727 (.leaf 97) (.split 200536201 (.leaf 109) (.leaf 677))) (.split 200572927 (.leaf 331) (.split 201281503 (.leaf 11813) (.leaf 971))))) (.split 206906071 (.split 201326591 (.split 201301823 (.leaf 3089) (.leaf 1319)) (.split 206841343 (.leaf 1223) (.split 206884351 (.leaf 109) (.leaf 379)))) (.split 208497151 (.split 208056703 (.leaf 199) (.split 208469983 (.leaf 1499) (.leaf 811))) (.split 209790463 (.leaf 619) (.split 210501631 (.leaf 631) (.leaf 317)))))))

private def hints24 : TrialFactors := (.split 232216177 (.split 218077183 (.split 215744383 (.split 214310911 (.split 214292941 (.leaf 59) (.leaf 419)) (.split 214318087 (.leaf 1531) (.split 215366167 (.leaf 13963) (.leaf 7817)))) (.split 217694143 (.split 217654607 (.leaf 101) (.split 217677007 (.leaf 167) (.leaf 103))) (.split 218063863 (.leaf 83) (.split 218076871 (.leaf 2503) (.leaf 1307))))) (.split 228278143 (.split 221182501 (.split 220020727 (.leaf 14639) (.leaf 89)) (.split 224145967 (.leaf 2113) (.split 224829823 (.leaf 101) (.leaf 67)))) (.split 230940623 (.split 230434277 (.leaf 379) (.split 230729503 (.leaf 269) (.leaf 4253))) (.split 230956031 (.leaf 409) (.split 230965243 (.leaf 59) (.leaf 103)))))) (.split 247787593 (.split 232767487 (.split 232249151 (.split 232229467 (.leaf 1297) (.leaf 251)) (.split 232249327 (.leaf 941) (.split 232754567 (.leaf 89) (.leaf 109)))) (.split 246337537 (.split 232783427 (.leaf 10223) (.split 240534001 (.leaf 3529) (.leaf 14411))) (.split 247761301 (.leaf 593) (.split 247779967 (.leaf 79) (.leaf 101))))) (.split 249756511 (.split 249708541 (.split 248741887 (.leaf 331) (.leaf 3931)) (.split 249724927 (.leaf 983) (.split 249738751 (.leaf 1367) (.leaf 149)))) (.split 252522481 (.split 251629823 (.leaf 53) (.split 251675903 (.leaf 67) (.leaf 1399))) (.split 258524341 (.leaf 6247) (.split 258555391 (.leaf 1237) (.leaf 211)))))))

private def hints25 : TrialFactors := (.split 286333183 (.split 269779063 (.split 268370111 (.split 266436007 (.split 266337541 (.leaf 2503) (.leaf 131)) (.split 268353031 (.leaf 89) (.split 268369967 (.leaf 2707) (.leaf 181)))) (.split 268419071 (.split 268370303 (.leaf 53) (.split 268418687 (.leaf 10159) (.leaf 4993))) (.split 268534633 (.leaf 3739) (.split 268535831 (.leaf 10133) (.leaf 18947))))) (.split 270499577 (.split 269828023 (.split 269825341 (.leaf 53) (.leaf 1523)) (.split 270270463 (.leaf 883) (.split 270450437 (.leaf 163) (.leaf 83)))) (.split 274169143 (.split 270532607 (.leaf 2647) (.split 272060413 (.leaf 83) (.leaf 269))) (.split 281009023 (.leaf 7349) (.split 283246591 (.leaf 1051) (.leaf 113)))))) (.split 307234783 (.split 288653311 (.split 286364543 (.split 286364227 (.leaf 19501) (.leaf 1223)) (.split 288579583 (.leaf 353) (.split 288591871 (.leaf 193) (.leaf 60337)))) (.split 299843581 (.split 290206141 (.leaf 59) (.split 299714647 (.leaf 137) (.leaf 8923))) (.split 306146377 (.leaf 89) (.split 306182143 (.leaf 14447) (.leaf 839))))) (.split 309642271 (.split 307246273 (.split 307245703 (.leaf 661) (.leaf 157)) (.split 307953661 (.leaf 10009) (.split 308065951 (.leaf 28591) (.leaf 79)))) (.split 310302401 (.split 309665527 (.leaf 53) (.split 309665791 (.leaf 2347) (.leaf 131))) (.split 310303163 (.leaf 101) (.split 312240127 (.leaf 1031) (.leaf 2339)))))))

private def hints26 : TrialFactors := (.split 360710143 (.split 324005881 (.split 321446143 (.split 312746431 (.split 312705023 (.leaf 223) (.leaf 277)) (.split 313979437 (.leaf 607) (.split 316601983 (.leaf 1301) (.leaf 127)))) (.split 323937463 (.split 323078143 (.leaf 24229) (.split 323521837 (.leaf 61) (.leaf 20323))) (.split 323968783 (.leaf 83) (.split 323984383 (.leaf 127597) (.leaf 3727))))) (.split 334246903 (.split 326303743 (.split 324005887 (.leaf 3847) (.leaf 19301)) (.split 333754207 (.leaf 3517) (.split 334238623 (.leaf 3301) (.leaf 97)))) (.split 357826561 (.split 338774893 (.leaf 3389) (.split 342006751 (.leaf 149) (.leaf 1777))) (.split 357892063 (.leaf 491) (.split 358001893 (.leaf 61) (.leaf 2087)))))) (.split 384778213 (.split 374587391 (.split 370882417 (.split 369053161 (.leaf 139) (.leaf 79)) (.split 371660923 (.leaf 173) (.split 374585087 (.leaf 1559) (.leaf 331)))) (.split 374636543 (.split 374633341 (.leaf 5623) (.split 374635903 (.leaf 101) (.leaf 127))) (.split 377538817 (.leaf 15173) (.split 382857247 (.leaf 59) (.leaf 1217))))) (.split 385875967 (.split 385826647 (.split 385805311 (.leaf 487) (.leaf 2473)) (.split 385827391 (.leaf 61) (.split 385872931 (.leaf 103) (.leaf 233)))) (.split 387789823 (.split 387763391 (.leaf 263) (.split 387778471 (.leaf 401) (.leaf 131))) (.split 387800143 (.leaf 373) (.split 387827983 (.leaf 8123) (.leaf 191)))))))

private def hints27 : TrialFactors := (.split 413743933 (.split 401111551 (.split 394264063 (.split 389998927 (.split 389464063 (.leaf 409) (.leaf 1601)) (.split 390662143 (.leaf 1709) (.split 391184383 (.leaf 49823) (.leaf 8819)))) (.split 399504407 (.split 398934463 (.leaf 367) (.split 399434303 (.leaf 313) (.leaf 22699))) (.split 399506693 (.leaf 53) (.split 401096671 (.leaf 233) (.leaf 1009))))) (.split 402604031 (.split 401604607 (.split 401145343 (.leaf 2269) (.leaf 97)) (.split 402602491 (.leaf 127) (.split 402603583 (.leaf 1321) (.leaf 71)))) (.split 411336703 (.split 402652031 (.leaf 103) (.split 402652391 (.leaf 967) (.leaf 2551))) (.split 411390943 (.leaf 157) (.split 413737033 (.leaf 229) (.leaf 1693)))))) (.split 431980543 (.split 417189217 (.split 413796223 (.split 413768617 (.leaf 619) (.leaf 67)) (.split 416841727 (.leaf 6151) (.split 417067921 (.leaf 9437) (.leaf 7331)))) (.split 424919647 (.split 417217153 (.leaf 3571) (.split 420066001 (.leaf 191) (.leaf 1493))) (.split 424995847 (.leaf 163) (.split 428638207 (.leaf 71) (.leaf 317))))) (.split 436127743 (.split 435309283 (.split 432012487 (.leaf 71) (.leaf 53)) (.split 435309311 (.leaf 389) (.split 435317551 (.leaf 149) (.leaf 109)))) (.split 438298813 (.split 436404511 (.leaf 409) (.split 436934143 (.leaf 103) (.leaf 719))) (.split 438466183 (.leaf 1433) (.split 438896767 (.leaf 27239) (.leaf 131)))))))

private def hints28 : TrialFactors := (.split 499511293 (.split 465508543 (.split 449705023 (.split 444849151 (.split 441479263 (.leaf 4951) (.leaf 541)) (.split 446164351 (.leaf 71) (.split 448291967 (.leaf 223) (.leaf 53)))) (.split 464350591 (.split 455118847 (.leaf 173) (.split 461911721 (.leaf 7247) (.leaf 2749))) (.split 464694751 (.leaf 59) (.split 465477631 (.leaf 967) (.leaf 4871))))) (.split 481036441 (.split 465510467 (.split 465509111 (.leaf 853) (.leaf 97)) (.split 465534847 (.leaf 233) (.split 465566411 (.leaf 1181) (.leaf 1153)))) (.split 499371391 (.split 495496237 (.leaf 40063) (.split 495530527 (.leaf 2099) (.leaf 769))) (.split 499449721 (.leaf 479) (.split 499454341 (.leaf 73) (.leaf 709)))))) (.split 536870911 (.split 517067743 (.split 503326391 (.split 503318687 (.leaf 199) (.leaf 53)) (.split 513071617 (.leaf 26189) (.split 517017847 (.leaf 101) (.leaf 109)))) (.split 518520823 (.split 517111807 (.leaf 67) (.split 518488063 (.leaf 6961) (.leaf 1367))) (.split 536740223 (.leaf 107) (.split 536803327 (.leaf 6011) (.leaf 5197))))) (.split 539655847 (.split 537072203 (.split 537006143 (.leaf 233) (.leaf 107)) (.split 537358333 (.leaf 353) (.split 538993561 (.leaf 61) (.leaf 107)))) (.split 540976801 (.split 540943783 (.leaf 7057) (.split 540966143 (.leaf 109) (.leaf 113))) (.split 541048831 (.leaf 331) (.split 541064011 (.leaf 97) (.leaf 107)))))))

private def hints29 : TrialFactors := (.split 599577361 (.split 567271423 (.split 562835551 (.split 544120831 (.split 541064527 (.leaf 131) (.leaf 8233)) (.split 557629543 (.leaf 5903) (.split 560050807 (.leaf 67) (.leaf 131)))) (.split 566484991 (.split 564321607 (.leaf 661) (.split 566424031 (.leaf 59) (.leaf 97))) (.split 566488861 (.leaf 15541) (.split 567210367 (.leaf 83) (.leaf 179))))) (.split 577200913 (.split 572729063 (.split 567279487 (.leaf 97) (.leaf 79)) (.split 573525247 (.leaf 16561) (.split 577135387 (.leaf 997) (.leaf 67)))) (.split 594839551 (.split 577241087 (.leaf 67) (.split 577306591 (.leaf 2287) (.leaf 7121))) (.split 597722623 (.leaf 73) (.split 598734847 (.leaf 443) (.leaf 67)))))) (.split 619255981 (.split 614610943 (.split 607551481 (.split 599687167 (.leaf 151) (.leaf 14713)) (.split 607584253 (.leaf 389) (.split 612293047 (.leaf 421) (.leaf 53)))) (.split 615809023 (.split 615508573 (.leaf 4591) (.split 615520831 (.leaf 197) (.leaf 113))) (.split 615841663 (.leaf 36877) (.split 617737213 (.leaf 1289) (.leaf 113))))) (.split 621012541 (.split 620258887 (.split 620085541 (.leaf 139) (.leaf 3947)) (.split 620524031 (.leaf 281) (.split 620680327 (.leaf 953) (.leaf 79)))) (.split 624480223 (.split 623862571 (.leaf 89) (.split 624155431 (.leaf 709) (.leaf 239))) (.split 624484351 (.leaf 27103) (.split 624492541 (.leaf 97) (.leaf 14633)))))))

private def hints30 : TrialFactors := (.split 713172013 (.split 647888893 (.split 633204223 (.split 625524733 (.split 625492991 (.leaf 67) (.leaf 42461)) (.split 625561933 (.leaf 9679) (.split 628584493 (.leaf 2621) (.leaf 167)))) (.split 637532383 (.split 633208831 (.leaf 1723) (.split 637417471 (.leaf 1571) (.leaf 743))) (.split 637534207 (.leaf 419) (.split 641334271 (.leaf 509) (.leaf 16477))))) (.split 651806167 (.split 648003583 (.split 647940767 (.leaf 1301) (.leaf 433)) (.split 648011647 (.leaf 79) (.split 648011743 (.leaf 14891) (.leaf 347)))) (.split 671135743 (.split 652600831 (.leaf 61) (.split 668421601 (.leaf 71) (.leaf 263))) (.split 678637681 (.leaf 103) (.split 683831167 (.leaf 157) (.leaf 61)))))) (.split 749197237 (.split 721418911 (.split 716102143 (.split 715653247 (.leaf 107) (.leaf 10333)) (.split 721332223 (.leaf 5237) (.split 721414783 (.leaf 113) (.leaf 167)))) (.split 747600031 (.split 738106687 (.leaf 487) (.split 743344207 (.leaf 101) (.leaf 1063))) (.split 747605503 (.leaf 487) (.split 747605941 (.leaf 6691) (.leaf 159779))))) (.split 769495303 (.split 749269523 (.split 749268943 (.leaf 167) (.leaf 79)) (.split 763548637 (.leaf 479) (.split 768604741 (.leaf 3109) (.leaf 59)))) (.split 769652581 (.split 769560823 (.leaf 1187) (.split 769607791 (.leaf 11003) (.leaf 4603))) (.split 769654783 (.leaf 59) (.split 771133471 (.leaf 211) (.leaf 109)))))))

private def hints31 : TrialFactors := (.split 805300031 (.split 798913057 (.split 775644223 (.split 771656623 (.split 771227647 (.leaf 21841) (.leaf 109)) (.split 775460747 (.leaf 233) (.split 775601663 (.leaf 67) (.leaf 457)))) (.split 788384767 (.split 780048223 (.leaf 557) (.split 787349503 (.leaf 53) (.leaf 53))) (.split 788432143 (.leaf 2521) (.split 788529151 (.leaf 103) (.leaf 1171))))) (.split 805125631 (.split 802225663 (.split 802144807 (.leaf 2819) (.leaf 89)) (.split 803111167 (.leaf 71) (.split 803207683 (.leaf 151) (.leaf 83)))) (.split 805204991 (.split 805158911 (.leaf 1493) (.split 805175263 (.leaf 109) (.leaf 5059))) (.split 805206847 (.leaf 53) (.split 805206911 (.leaf 1201) (.leaf 7681)))))) (.split 857119441 (.split 832155607 (.split 805305343 (.split 805304783 (.leaf 3037) (.leaf 113)) (.split 805306367 (.leaf 211) (.split 822781951 (.leaf 51349) (.leaf 1669)))) (.split 841900531 (.split 833873701 (.leaf 89) (.split 834434311 (.leaf 1373) (.leaf 61))) (.split 841916407 (.leaf 233) (.split 856530943 (.leaf 27953) (.leaf 17957))))) (.split 864026623 (.split 863886511 (.split 861464671 (.leaf 12161) (.split 863855623 (.leaf 6571) (.leaf 181))) (.split 863920327 (.leaf 1289) (.split 864024151 (.leaf 149) (.leaf 271)))) (.split 870710647 (.split 868838911 (.leaf 6091) (.split 868864141 (.leaf 53) (.leaf 8741))) (.split 872307487 (.leaf 197) (.split 872415223 (.leaf 229) (.leaf 547)))))))

private def hints32 : TrialFactors := (.split 928996511 (.split 904432897 (.split 882576511 (.split 877887487 (.split 877718791 (.leaf 103) (.leaf 643)) (.split 880790527 (.leaf 3163) (.split 880838653 (.leaf 59) (.leaf 229)))) (.split 896583901 (.split 889905151 (.leaf 53) (.split 896583871 (.leaf 647) (.leaf 431))) (.split 896700641 (.leaf 97) (.split 896763961 (.leaf 659) (.leaf 4651))))) (.split 923823443 (.split 911165911 (.split 910230703 (.leaf 569) (.leaf 107)) (.split 921737111 (.leaf 97) (.split 923686051 (.leaf 313) (.leaf 4423)))) (.split 923856253 (.split 923824127 (.leaf 53) (.split 923856181 (.leaf 167) (.leaf 337))) (.split 928864711 (.leaf 5309) (.split 928992971 (.leaf 2267) (.leaf 29851)))))) (.split 991120177 (.split 931135483 (.split 931016791 (.split 930899467 (.leaf 61) (.leaf 61)) (.split 931018223 (.leaf 67) (.split 931128161 (.leaf 257) (.leaf 349)))) (.split 985530367 (.split 957111817 (.leaf 11471) (.split 977774263 (.leaf 67) (.leaf 53))) (.split 991030783 (.leaf 109) (.split 991091743 (.leaf 233) (.leaf 4679))))) (.split 998895613 (.split 994992127 (.split 991150597 (.leaf 12539) (.leaf 277)) (.split 995049463 (.leaf 39779) (.split 998893561 (.leaf 173) (.leaf 1039)))) (.split 999026047 (.split 998954743 (.leaf 311) (.split 999023161 (.leaf 877) (.leaf 131))) (.split 1004594893 (.leaf 101) (.split 1006650311 (.leaf 12671) (.leaf 79)))))))

private def hints33 : TrialFactors := (.split 1081954303 (.split 1073480063 (.split 1034221567 (.split 1006733887 (.split 1006652783 (.leaf 61) (.leaf 1249)) (.split 1034034241 (.leaf 53) (.split 1034035711 (.leaf 61) (.leaf 59)))) (.split 1036148863 (.split 1034223103 (.leaf 1567) (.split 1034223583 (.leaf 103) (.leaf 173))) (.split 1057808671 (.leaf 151) (.split 1073412127 (.leaf 2531) (.leaf 53))))) (.split 1074012287 (.split 1073676223 (.split 1073545183 (.leaf 251) (.leaf 1483)) (.split 1073733631 (.leaf 103) (.split 1074012223 (.leaf 8941) (.leaf 59)))) (.split 1077665761 (.split 1074147343 (.leaf 1867) (.split 1074716407 (.leaf 53) (.leaf 7027))) (.split 1079301367 (.leaf 71) (.split 1081065463 (.leaf 157) (.leaf 113)))))) (.split 1145459647 (.split 1115259127 (.split 1082130271 (.split 1082097151 (.leaf 71) (.leaf 3019)) (.split 1082130431 (.leaf 947) (.split 1115254561 (.leaf 163) (.leaf 719)))) (.split 1134404353 (.split 1132843741 (.leaf 263) (.split 1132986367 (.leaf 8641) (.leaf 61))) (.split 1134416407 (.leaf 2633) (.split 1145456911 (.leaf 4507) (.leaf 109))))) (.split 1154381791 (.split 1149906943 (.split 1145462783 (.leaf 61) (.leaf 73)) (.split 1154270783 (.leaf 269) (.split 1154294263 (.leaf 677) (.leaf 7237)))) (.split 1159626751 (.split 1154480707 (.leaf 3547) (.split 1154613247 (.leaf 12037) (.leaf 3877))) (.split 1160824831 (.leaf 1201) (.split 1172092927 (.leaf 127) (.leaf 82699)))))))

private def hints34 : TrialFactors := (.split 1255162297 (.split 1235474431 (.split 1215102463 (.split 1188030847 (.split 1172307967 (.leaf 61) (.leaf 829)) (.split 1199220247 (.leaf 1699) (.split 1199366143 (.leaf 6361) (.leaf 241)))) (.split 1228914913 (.split 1215168511 (.leaf 59) (.split 1224727423 (.leaf 571) (.leaf 359))) (.split 1231467703 (.leaf 9277) (.split 1231805257 (.leaf 761) (.leaf 317))))) (.split 1248960511 (.split 1241212507 (.split 1241211317 (.leaf 3769) (.leaf 78157)) (.split 1241511541 (.leaf 311) (.split 1242025087 (.leaf 67) (.leaf 61)))) (.split 1250905471 (.split 1250582503 (.leaf 83) (.split 1250680831 (.leaf 821) (.leaf 809))) (.split 1250982911 (.leaf 1543) (.split 1251175423 (.leaf 647) (.leaf 263)))))) (.split 1355102143 (.split 1295941631 (.split 1275068383 (.split 1266286591 (.leaf 8237) (.leaf 101)) (.split 1285908527 (.leaf 113) (.split 1293156223 (.leaf 181) (.leaf 977)))) (.split 1331697361 (.split 1296039907 (.leaf 97) (.split 1324437791 (.leaf 8273) (.leaf 12809))) (.split 1331924311 (.leaf 521) (.split 1334857723 (.leaf 127) (.leaf 71))))) (.split 1476383347 (.split 1442663071 (.split 1357349527 (.leaf 2029) (.leaf 409)) (.split 1443204011 (.leaf 233) (.split 1476214783 (.leaf 3889) (.leaf 31883)))) (.split 1498349311 (.split 1476383743 (.leaf 4451) (.split 1498075211 (.leaf 457) (.leaf 1747))) (.split 1498525663 (.leaf 131) (.split 1498539047 (.leaf 89) (.leaf 461)))))))

private def hints35 : TrialFactors := (.split 1604386813 (.split 1551332863 (.split 1542258181 (.split 1527283711 (.split 1527004057 (.leaf 79) (.leaf 593)) (.split 1536930943 (.leaf 4987) (.split 1539121663 (.leaf 59) (.leaf 76387)))) (.split 1543491967 (.split 1542267007 (.leaf 61) (.split 1543306591 (.leaf 643) (.leaf 2341))) (.split 1551082927 (.leaf 61) (.split 1551287713 (.leaf 17231) (.leaf 173))))) (.split 1576856767 (.split 1557666043 (.split 1557053293 (.leaf 6421) (.leaf 131)) (.split 1559995711 (.leaf 73) (.split 1574506783 (.leaf 6089) (.leaf 4603)))) (.split 1597826623 (.split 1596981247 (.leaf 103) (.split 1597737191 (.leaf 67) (.leaf 151))) (.split 1598017583 (.leaf 77863) (.split 1598026267 (.leaf 307) (.leaf 53)))))) (.split 1610608127 (.split 1610350591 (.split 1606124287 (.split 1604571181 (.leaf 103) (.leaf 619)) (.split 1606216207 (.leaf 157) (.split 1610317823 (.leaf 1319) (.leaf 1663)))) (.split 1610414591 (.split 1610406911 (.leaf 839) (.split 1610414587 (.leaf 163) (.leaf 137))) (.split 1610600423 (.leaf 3929) (.split 1610600447 (.leaf 71) (.leaf 1823))))) (.split 1654946143 (.split 1645345783 (.split 1610609551 (.leaf 349) (.leaf 197)) (.split 1645373161 (.leaf 457) (.split 1645641721 (.leaf 151) (.leaf 227)))) (.split 1667694463 (.split 1655074471 (.leaf 733) (.split 1655248501 (.leaf 38651) (.leaf 73))) (.split 1667694583 (.leaf 947) (.split 1668284413 (.leaf 131) (.leaf 59)))))))

private def hints36 : TrialFactors := (.split 1793401283 (.split 1741518847 (.split 1728049951 (.split 1714454527 (.split 1714454263 (.leaf 157) (.leaf 181)) (.split 1727605783 (.leaf 827) (.split 1727839831 (.leaf 457) (.leaf 9007)))) (.split 1741236863 (.split 1737677791 (.leaf 131) (.split 1741236851 (.leaf 83) (.leaf 59))) (.split 1741237151 (.leaf 7129) (.split 1741270183 (.leaf 22277) (.leaf 97))))) (.split 1765179391 (.split 1751220223 (.split 1744830463 (.leaf 131) (.leaf 229)) (.split 1761569023 (.leaf 53) (.split 1761677311 (.leaf 26879) (.leaf 227)))) (.split 1765914613 (.split 1765628191 (.leaf 1187) (.split 1765639933 (.leaf 89) (.leaf 53))) (.split 1770661807 (.leaf 167) (.split 1779675133 (.leaf 197) (.leaf 1811)))))) (.split 1862266831 (.split 1857402103 (.split 1847364097 (.split 1793527927 (.leaf 71) (.leaf 3119)) (.split 1847717881 (.leaf 37699) (.split 1857076063 (.leaf 23767) (.leaf 53)))) (.split 1862256323 (.split 1858779007 (.leaf 71) (.split 1861853023 (.leaf 61) (.leaf 367))) (.split 1862256751 (.leaf 5749) (.split 1862265641 (.leaf 179) (.leaf 223))))) (.split 1982300833 (.split 1982090413 (.split 1955555527 (.leaf 1783) (.leaf 2683)) (.split 1982122111 (.leaf 67) (.split 1982135293 (.leaf 21323) (.leaf 1097)))) (.split 1998061567 (.split 1989885943 (.leaf 641) (.split 1997725991 (.leaf 103) (.leaf 1567))) (.split 2013407167 (.leaf 137) (.split 2013407177 (.leaf 2011) (.leaf 197)))))))

private def hints37 : TrialFactors := (.split 2265525061 (.split 2163820543 (.split 2130702367 (.split 2068068487 (.split 2056481527 (.leaf 20357) (.leaf 109)) (.split 2068447231 (.leaf 761) (.split 2115617311 (.leaf 61) (.leaf 61)))) (.split 2147213311 (.split 2146962431 (.leaf 61) (.split 2147090431 (.leaf 191) (.leaf 7247))) (.split 2155347967 (.leaf 71) (.split 2158602751 (.leaf 157) (.leaf 10513))))) (.split 2164256767 (.split 2163907231 (.split 2163867647 (.leaf 67) (.leaf 2161)) (.split 2163908521 (.leaf 617) (.split 2163996671 (.leaf 83) (.leaf 1747)))) (.split 2193616807 (.split 2164260863 (.leaf 353) (.split 2193350077 (.leaf 113) (.leaf 43499))) (.split 2265478273 (.leaf 239) (.split 2265481027 (.leaf 677) (.leaf 89)))))) (.split 2308634623 (.split 2301632383 (.split 2265968413 (.split 2265696127 (.leaf 8069) (.leaf 109)) (.split 2290925563 (.leaf 53) (.split 2299790431 (.leaf 313) (.leaf 397)))) (.split 2303797927 (.split 2303379703 (.leaf 467) (.split 2303509303 (.leaf 61) (.leaf 71))) (.split 2308541551 (.leaf 1307) (.split 2308588543 (.leaf 24421) (.leaf 103))))) (.split 2321787751 (.split 2308763647 (.split 2308701943 (.leaf 1291) (.leaf 137)) (.split 2308767743 (.leaf 263) (.split 2318832127 (.leaf 317) (.leaf 683)))) (.split 2379027631 (.split 2321788093 (.leaf 139) (.split 2376061951 (.leaf 599) (.leaf 2699))) (.split 2379357823 (.leaf 2129) (.split 2379992191 (.leaf 107) (.leaf 229)))))))

private def hints38 : TrialFactors := (.split 2610429823 (.split 2497512781 (.split 2463217663 (.split 2449025023 (.split 2430076927 (.leaf 73) (.leaf 883)) (.split 2449454263 (.leaf 347) (.split 2462785063 (.leaf 6199) (.leaf 389)))) (.split 2482095871 (.split 2463529183 (.leaf 631) (.split 2463529213 (.leaf 379) (.leaf 151))) (.split 2482424941 (.leaf 151) (.split 2483008357 (.leaf 59) (.leaf 15601))))) (.split 2587885567 (.split 2501971903 (.split 2501638141 (.leaf 487) (.leaf 563)) (.split 2567667457 (.leaf 983) (.split 2587885303 (.leaf 55949) (.leaf 83)))) (.split 2592076567 (.split 2588212663 (.leaf 12473) (.split 2592065533 (.leaf 1103) (.leaf 27917))) (.split 2592079871 (.leaf 5923) (.split 2610402943 (.leaf 263) (.leaf 113)))))) (.split 2863136383 (.split 2674041343 (.split 2648875583 (.split 2648740333 (.leaf 55813) (.leaf 72053)) (.split 2669723647 (.leaf 89) (.split 2670033661 (.leaf 72313) (.leaf 149)))) (.split 2862613471 (.split 2735324671 (.leaf 1063) (.split 2848942303 (.leaf 131) (.leaf 107))) (.split 2862614527 (.leaf 1123) (.split 2862616573 (.leaf 61) (.leaf 11393))))) (.split 2885152681 (.split 2864163487 (.split 2863136767 (.leaf 743) (.leaf 149)) (.split 2864405911 (.leaf 1129) (.split 2864406133 (.leaf 3923) (.leaf 127)))) (.split 2952781471 (.split 2885675647 (.leaf 2927) (.split 2952766783 (.leaf 179) (.leaf 40993))) (.split 2952781567 (.leaf 5059) (.split 2952784381 (.leaf 307) (.leaf 2113)))))))

private def hints39 : TrialFactors := (.split 3220827391 (.split 3102670751 (.split 3078594913 (.split 3054307327 (.split 2997078143 (.leaf 139) (.leaf 449)) (.split 3054559231 (.leaf 15451) (.split 3074418967 (.leaf 71) (.leaf 1951)))) (.split 3084910207 (.split 3084345727 (.leaf 103) (.split 3084887053 (.leaf 107) (.leaf 4327))) (.split 3086613247 (.leaf 7247) (.split 3102664703 (.leaf 3461) (.leaf 14533))))) (.split 3204038743 (.split 3154091791 (.split 3144714367 (.leaf 103) (.leaf 73)) (.split 3195474383 (.leaf 941) (.split 3196059583 (.leaf 1847) (.leaf 53)))) (.split 3220308031 (.split 3212215813 (.leaf 3313) (.split 3212432407 (.leaf 281) (.leaf 5167))) (.split 3220701151 (.leaf 953) (.split 3220819933 (.leaf 79) (.leaf 73)))))) (.split 3336148807 (.split 3290680801 (.split 3221200847 (.split 3221200841 (.leaf 971) (.leaf 691)) (.split 3221218303 (.leaf 73) (.split 3221225471 (.leaf 227) (.leaf 431)))) (.split 3310413823 (.split 3290691583 (.leaf 53) (.split 3290882047 (.leaf 157) (.leaf 131))) (.split 3328904167 (.leaf 17291) (.split 3335555401 (.leaf 211) (.leaf 101))))) (.split 3367665661 (.split 3356647423 (.split 3337724671 (.leaf 26683) (.leaf 3529)) (.split 3360940333 (.leaf 1013) (.split 3367602127 (.leaf 151) (.leaf 37831)))) (.split 3428844541 (.split 3368003581 (.leaf 59) (.split 3419124733 (.leaf 131) (.leaf 113))) (.split 3428907007 (.leaf 113) (.split 3451471063 (.leaf 359) (.leaf 691)))))))

private def hints40 : TrialFactors := (.split 3617731591 (.split 3489654061 (.split 3456079303 (.split 3455546047 (.split 3455473663 (.leaf 71) (.leaf 269)) (.split 3455671423 (.leaf 163) (.split 3455681311 (.leaf 137) (.leaf 67)))) (.split 3482755063 (.split 3456096607 (.leaf 887) (.split 3482473727 (.leaf 71) (.leaf 97))) (.split 3489021847 (.leaf 647) (.split 3489229951 (.leaf 4261) (.leaf 61))))) (.split 3531749503 (.split 3506390527 (.split 3495471127 (.leaf 59) (.leaf 311)) (.split 3510906961 (.leaf 83) (.split 3523354591 (.leaf 1459) (.leaf 2729)))) (.split 3559350271 (.split 3531843583 (.leaf 32141) (.split 3541324351 (.leaf 157) (.leaf 58189))) (.split 3566927863 (.leaf 13613) (.split 3569364991 (.leaf 10079) (.leaf 131)))))) (.split 3724512647 (.split 3715971887 (.split 3695435767 (.split 3695049983 (.leaf 73) (.leaf 331)) (.split 3715297303 (.leaf 13721) (.split 3715695901 (.leaf 239) (.leaf 421)))) (.split 3724072861 (.split 3716129503 (.leaf 3571) (.split 3724067167 (.leaf 53) (.leaf 709))) (.split 3724083743 (.leaf 59) (.split 3724275703 (.leaf 53) (.leaf 59))))) (.split 3964270591 (.split 3848290801 (.split 3724537213 (.leaf 59) (.leaf 107)) (.split 3942115327 (.leaf 839) (.split 3963943537 (.leaf 167) (.leaf 769)))) (.split 3995451983 (.split 3964479487 (.leaf 1621) (.split 3980263423 (.leaf 61) (.leaf 83))) (.split 3996090367 (.leaf 10501) (.split 4103824093 (.leaf 307) (.leaf 151)))))))

private def hints41 : TrialFactors := (.split 4617928703 (.split 4295811313 (.split 4293921791 (.split 4231234687 (.split 4136862901 (.leaf 18427) (.leaf 53)) (.split 4261404481 (.leaf 73) (.split 4293920207 (.leaf 3931) (.leaf 40093)))) (.split 4294443007 (.split 4293924343 (.leaf 1889) (.split 4294436863 (.leaf 6803) (.leaf 21407))) (.split 4294959103 (.leaf 33601) (.split 4294967293 (.leaf 59) (.leaf 9241))))) (.split 4496144383 (.split 4317246697 (.split 4316421127 (.leaf 443) (.leaf 59671)) (.split 4352966623 (.leaf 60737) (.split 4461036511 (.leaf 83) (.leaf 347)))) (.split 4617369187 (.split 4530961867 (.leaf 59) (.split 4530962431 (.leaf 23081) (.leaf 64279))) (.split 4617918427 (.leaf 181) (.split 4617922831 (.leaf 269) (.leaf 1499)))))) (.split 4898422783 (.split 4752123391 (.split 4644121021 (.split 4643790847 (.leaf 67) (.leaf 269)) (.split 4644121087 (.leaf 11593) (.split 4745788393 (.leaf 2953) (.leaf 2473)))) (.split 4860374821 (.split 4752998113 (.leaf 4603) (.split 4797759487 (.leaf 9283) (.leaf 12583))) (.split 4860408823 (.leaf 73) (.split 4897824823 (.leaf 36979) (.leaf 67559))))) (.split 4926439423 (.split 4915661857 (.split 4898914303 (.leaf 1129) (.leaf 71)) (.split 4915931263 (.leaf 587) (.split 4917562423 (.leaf 431) (.leaf 28031)))) (.split 4927059967 (.split 4927058431 (.leaf 199) (.split 4927058911 (.leaf 113) (.leaf 18517))) (.split 4927258591 (.leaf 419) (.split 4953855007 (.leaf 61) (.leaf 35747)))))))

private def hints42 : TrialFactors := (.split 5726273023 (.split 5172624823 (.split 4968100351 (.split 4954652671 (.split 4954648561 (.leaf 547) (.leaf 1021)) (.split 4965430783 (.leaf 937) (.split 4966046167 (.leaf 2683) (.leaf 677)))) (.split 5061104947 (.split 5001807301 (.leaf 21061) (.split 5023671007 (.leaf 61) (.leaf 659))) (.split 5061381307 (.leaf 5827) (.split 5143138303 (.leaf 389) (.leaf 439))))) (.split 5297751167 (.split 5183635447 (.split 5175770623 (.leaf 83) (.leaf 6217)) (.split 5183766527 (.leaf 1301) (.split 5184094207 (.leaf 111871) (.leaf 457)))) (.split 5683153543 (.split 5327697247 (.leaf 281) (.split 5347817983 (.leaf 461) (.leaf 4889))) (.split 5697884581 (.leaf 383) (.split 5726265343 (.leaf 3529) (.leaf 73)))))) (.split 6173968291 (.split 5905533391 (.split 5770652287 (.split 5728789993 (.leaf 11351) (.leaf 71)) (.split 5771345791 (.leaf 293) (.split 5771350951 (.leaf 677) (.leaf 149)))) (.split 6108016231 (.split 5946719231 (.leaf 2767) (.split 5994135551 (.leaf 373) (.leaf 181))) (.split 6157226527 (.leaf 83) (.split 6173967871 (.leaf 12619) (.leaf 100999))))) (.split 6204813311 (.split 6204331711 (.split 6174015487 (.leaf 66089) (.leaf 3673)) (.split 6204460543 (.leaf 10979) (.split 6204637183 (.leaf 103) (.leaf 3449)))) (.split 6307454143 (.split 6250594303 (.leaf 61) (.split 6307078111 (.leaf 53197) (.leaf 59))) (.split 6308225023 (.leaf 149) (.split 6391332911 (.leaf 577) (.leaf 53)))))))

private def hints43 : TrialFactors := (.split 6857817853 (.split 6442450943 (.split 6425673343 (.split 6417743743 (.split 6417547231 (.leaf 131) (.leaf 2879)) (.split 6418321453 (.leaf 163) (.split 6425655343 (.leaf 271) (.leaf 193)))) (.split 6442400023 (.split 6441658351 (.leaf 5179) (.split 6441664511 (.leaf 3109) (.leaf 30431))) (.split 6442400057 (.leaf 193) (.split 6442438271 (.leaf 13789) (.leaf 59))))) (.split 6657802783 (.split 6582255103 (.split 6581492647 (.leaf 101) (.leaf 16223)) (.split 6582255583 (.leaf 7481) (.split 6620994007 (.leaf 48341) (.leaf 401)))) (.split 6713206783 (.split 6670703581 (.leaf 631) (.split 6671094421 (.leaf 839) (.leaf 103))) (.split 6721880653 (.leaf 3391) (.split 6736052047 (.leaf 10867) (.leaf 149)))))) (.split 7021750303 (.split 6950711101 (.split 6903824383 (.split 6892093951 (.leaf 3089) (.leaf 107)) (.split 6911368063 (.leaf 113) (.split 6911688703 (.leaf 53) (.leaf 25097)))) (.split 6982095583 (.split 6967855393 (.leaf 2281) (.split 6979268503 (.leaf 12659) (.leaf 3313))) (.split 7012781023 (.leaf 7741) (.split 7015458943 (.leaf 277) (.leaf 97))))) (.split 7063499263 (.split 7046709247 (.split 7023046321 (.leaf 59) (.leaf 397)) (.split 7062506161 (.leaf 64499) (.split 7062803863 (.leaf 30931) (.leaf 373)))) (.split 7119306751 (.split 7063668223 (.leaf 53) (.split 7117586431 (.leaf 139) (.leaf 821))) (.split 7303690423 (.leaf 36709) (.split 7328424967 (.leaf 107) (.leaf 79)))))))

private def hints44 : TrialFactors := (.split 8521265023 (.split 7929595903 (.split 7449062591 (.split 7430594623 (.split 7390099967 (.leaf 109) (.leaf 83)) (.split 7448131967 (.leaf 63421) (.split 7448551423 (.leaf 157) (.leaf 73)))) (.split 7884234751 (.split 7884205543 (.leaf 2309) (.split 7884205561 (.leaf 2383) (.leaf 2243))) (.split 7928481031 (.leaf 317) (.split 7929351007 (.leaf 7873) (.leaf 131))))) (.split 8262516727 (.split 7973957713 (.split 7959936997 (.leaf 631) (.leaf 419)) (.split 7989734461 (.leaf 29153) (.split 7992208381 (.leaf 15299) (.leaf 59)))) (.split 8397710071 (.split 8272273951 (.leaf 103) (.split 8294825983 (.leaf 157) (.leaf 173))) (.split 8462469247 (.leaf 59) (.split 8521264897 (.leaf 97) (.leaf 3079)))))) (.split 9062100247 (.split 8589868927 (.split 8588296201 (.split 8521777213 (.leaf 191) (.leaf 821)) (.split 8588869633 (.leaf 61) (.split 8589410131 (.leaf 1447) (.leaf 13921)))) (.split 8655634087 (.split 8634411007 (.leaf 761) (.split 8655100543 (.leaf 179) (.leaf 179))) (.split 8656777081 (.leaf 372943) (.split 9061924111 (.leaf 1699) (.leaf 109097))))) (.split 9233943643 (.split 9163654561 (.split 9075331261 (.leaf 839) (.leaf 257)) (.split 9163702243 (.leaf 59) (.split 9163702271 (.leaf 229) (.leaf 1367)))) (.split 9236905471 (.split 9234808831 (.leaf 163) (.split 9235857151 (.leaf 83) (.leaf 3851))) (.split 9285894271 (.leaf 21193) (.split 9286596607 (.leaf 449) (.leaf 283)))))))

private def hints45 : TrialFactors := (.split 9854489053 (.split 9721347841 (.split 9594994621 (.split 9376753663 (.split 9288286207 (.leaf 307) (.leaf 61)) (.split 9520553983 (.leaf 71) (.split 9580846591 (.leaf 48299) (.leaf 1201)))) (.split 9720817663 (.split 9594994687 (.leaf 9293) (.split 9595445767 (.leaf 97) (.leaf 1229))) (.split 9720823711 (.leaf 149) (.split 9720823807 (.leaf 14071) (.leaf 3011))))) (.split 9831879751 (.split 9796688767 (.split 9796100023 (.leaf 157) (.leaf 73)) (.split 9797816761 (.leaf 3919) (.split 9797894143 (.leaf 383) (.leaf 277)))) (.split 9854117887 (.split 9848137087 (.leaf 89) (.split 9852944383 (.leaf 367) (.leaf 53))) (.split 9854119927 (.leaf 173) (.split 9854124031 (.leaf 83857) (.leaf 223)))))) (.split 10007812063 (.split 9930292951 (.split 9883795423 (.split 9854517247 (.leaf 103) (.leaf 26489)) (.split 9908552701 (.leaf 227) (.split 9921479863 (.leaf 3709) (.leaf 67)))) (.split 9932083453 (.split 9932033431 (.leaf 71) (.split 9932083423 (.leaf 1759) (.leaf 59))) (.split 9991880671 (.leaf 53) (.split 10005446623 (.leaf 1657) (.leaf 233))))) (.split 10368306271 (.split 10259937283 (.split 10200547327 (.leaf 223) (.leaf 109)) (.split 10368187903 (.leaf 157) (.split 10368188407 (.leaf 2833) (.leaf 8297)))) (.split 10654538623 (.split 10441613311 (.leaf 853) (.split 10595501743 (.leaf 431) (.leaf 19717))) (.split 10693693741 (.leaf 139) (.split 10737627253 (.leaf 107) (.leaf 13331)))))))

private def hints46 : TrialFactors := (.split 12338088991 (.split 11541299071 (.split 11450453983 (.split 10943717503 (.split 10840782361 (.leaf 887) (.leaf 107)) (.split 11026999447 (.leaf 541) (.split 11028976897 (.leaf 239) (.leaf 137)))) (.split 11538514303 (.split 11450454013 (.leaf 277) (.split 11457623647 (.leaf 139) (.leaf 149))) (.split 11540594437 (.leaf 66697) (.split 11540611063 (.leaf 194309) (.leaf 58099))))) (.split 12217229293 (.split 11868148861 (.split 11542636543 (.leaf 5647) (.leaf 5527)) (.split 11894610703 (.leaf 53) (.split 11988269053 (.leaf 1697) (.leaf 6529)))) (.split 12313334023 (.split 12218269663 (.leaf 383) (.split 12312961567 (.leaf 3529) (.leaf 79))) (.split 12314441311 (.leaf 739) (.split 12314452321 (.leaf 3041) (.leaf 53)))))) (.split 12849705151 (.split 12409837303 (.split 12348007423 (.split 12347899903 (.leaf 1063) (.leaf 769)) (.split 12408334591 (.leaf 353) (.split 12409793287 (.leaf 42509) (.leaf 273181)))) (.split 12616370167 (.split 12578857471 (.leaf 151) (.split 12579044641 (.leaf 97) (.leaf 103))) (.split 12784238591 (.leaf 139) (.split 12836667391 (.leaf 149) (.leaf 21227))))) (.split 12883259383 (.split 12851346943 (.split 12851216383 (.leaf 53) (.leaf 97973)) (.split 12882542207 (.leaf 569) (.split 12882804223 (.leaf 59) (.leaf 229)))) (.split 12883329013 (.split 12883263487 (.leaf 367) (.split 12883309567 (.leaf 55163) (.leaf 163))) (.split 12883329023 (.leaf 101) (.split 12884800063 (.leaf 1237) (.leaf 2837)))))))

private def hints47 : TrialFactors := (.split 13958536183 (.split 13706952703 (.split 13162674103 (.split 12884803367 (.split 12884800127 (.leaf 293) (.leaf 97)) (.split 12884865023 (.leaf 6203) (.split 12884901881 (.leaf 153269) (.leaf 109)))) (.split 13164511231 (.split 13162723207 (.leaf 5119) (.split 13162749421 (.leaf 11621) (.leaf 109))) (.split 13343817727 (.leaf 59) (.split 13472065903 (.leaf 8219) (.leaf 89))))) (.split 13821067607 (.split 13716357631 (.split 13715382271 (.leaf 101) (.leaf 229)) (.split 13792817473 (.leaf 24821) (.split 13807622431 (.leaf 131) (.leaf 97)))) (.split 13824386431 (.split 13822736383 (.leaf 149) (.split 13823351041 (.leaf 7879) (.leaf 647))) (.split 13824425983 (.leaf 88747) (.split 13956087391 (.leaf 19571) (.leaf 109)))))) (.split 14607380863 (.split 14165297407 (.split 14043500671 (.split 13958643583 (.leaf 167) (.leaf 421)) (.split 14121434311 (.leaf 113) (.split 14125119487 (.leaf 71) (.leaf 331)))) (.split 14238482431 (.split 14165301823 (.leaf 37139) (.split 14236820341 (.leaf 1493) (.leaf 21157))) (.split 14348223391 (.leaf 223) (.split 14563794943 (.leaf 257) (.leaf 5279))))) (.split 15858701941 (.split 14896268671 (.split 14640478207 (.leaf 3023) (.split 14863944191 (.leaf 149) (.leaf 137))) (.split 15313789087 (.leaf 71) (.split 15768411103 (.leaf 1493) (.leaf 2437)))) (.split 15982538647 (.split 15979468927 (.leaf 1171) (.split 15982395391 (.leaf 61) (.leaf 127))) (.split 15983273983 (.leaf 127) (.split 16525033471 (.leaf 5693) (.leaf 463)))))))

private def hints48 : TrialFactors := (.split 17411865607 (.split 17177673727 (.split 17045521153 (.split 17043505663 (.split 17043473143 (.leaf 73) (.leaf 193)) (.split 17043554431 (.leaf 251) (.split 17045517343 (.leaf 331) (.leaf 131)))) (.split 17175687167 (.split 17175680503 (.leaf 61) (.split 17175680831 (.leaf 71) (.leaf 11887))) (.split 17176690693 (.leaf 5923) (.split 17177640967 (.leaf 263) (.leaf 67))))) (.split 17265684511 (.split 17179738111 (.split 17179737823 (.leaf 73) (.leaf 59)) (.split 17195462527 (.leaf 61) (.split 17244552991 (.leaf 383) (.leaf 859)))) (.split 17313554143 (.split 17310654511 (.leaf 5591) (.split 17311257661 (.leaf 79) (.leaf 431))) (.split 17313824767 (.leaf 38543) (.split 17314084351 (.leaf 53) (.leaf 199)))))) (.split 19441639423 (.split 18569796457 (.split 18152943607 (.split 17984651263 (.leaf 653) (.leaf 1187)) (.split 18428090143 (.leaf 65437) (.split 18471691327 (.leaf 73) (.leaf 103)))) (.split 18754610983 (.split 18573197311 (.leaf 1171) (.split 18576572071 (.leaf 463) (.leaf 37831))) (.split 18756779911 (.leaf 10909) (.split 19187537041 (.leaf 599) (.leaf 223))))) (.split 19706552407 (.split 19593321463 (.split 19441647487 (.leaf 241) (.leaf 3911)) (.split 19593635077 (.leaf 449) (.split 19696274167 (.leaf 5399) (.leaf 109)))) (.split 19818593791 (.split 19708510207 (.leaf 241) (.split 19818516727 (.leaf 281) (.leaf 89273))) (.split 19818594247 (.leaf 251) (.split 19859380591 (.leaf 349) (.leaf 439)))))))

private def hints49 : TrialFactors := (.split 24695866903 (.split 22900903933 (.split 20085148687 (.split 20010893311 (.split 19983761407 (.leaf 4973) (.leaf 131)) (.split 20015624191 (.leaf 971) (.split 20017998463 (.leaf 38327) (.leaf 271)))) (.split 20736524287 (.split 20705705983 (.leaf 409) (.split 20731892107 (.leaf 61) (.leaf 107))) (.split 21681565267 (.leaf 43013) (.split 22824925183 (.leaf 113) (.leaf 379))))) (.split 23622139507 (.split 23078305303 (.split 22900915711 (.leaf 27793) (.leaf 79)) (.split 23078404357 (.leaf 59) (.split 23622133567 (.leaf 557) (.leaf 1987)))) (.split 24679237663 (.split 24595205143 (.leaf 173) (.split 24624442657 (.leaf 2351) (.leaf 44917))) (.split 24692905981 (.leaf 53173) (.split 24695611393 (.leaf 733) (.leaf 7949)))))) (.split 25766518783 (.split 25565331647 (.split 25035768061 (.split 24722747143 (.leaf 401) (.leaf 26849)) (.split 25565317423 (.leaf 149) (.split 25565331641 (.leaf 311) (.leaf 2389)))) (.split 25671135103 (.split 25568477177 (.leaf 79) (.split 25670188927 (.leaf 839) (.leaf 461))) (.split 25702694911 (.leaf 348731) (.split 25765412887 (.leaf 29959) (.leaf 277))))) (.split 26322235063 (.split 25769601007 (.split 25766633471 (.leaf 89) (.leaf 181)) (.split 25769601023 (.leaf 139) (.split 25769754613 (.leaf 4241) (.leaf 10667)))) (.split 26330267581 (.split 26322310381 (.leaf 96289) (.split 26325446431 (.leaf 135617) (.leaf 117353))) (.split 26330267647 (.leaf 73) (.split 26479138303 (.leaf 390211) (.leaf 9377)))))))

private def hints50 : TrialFactors := (.split 31536822271 (.split 28470345727 (.split 27864000013 (.split 26944131223 (.split 26687635423 (.leaf 71) (.leaf 53)) (.split 26944131763 (.leaf 433) (.split 27645476863 (.leaf 479) (.leaf 53)))) (.split 28251736333 (.split 27917072383 (.leaf 3229) (.split 28146796543 (.leaf 647) (.leaf 1319))) (.split 28254748597 (.leaf 107) (.split 28311357313 (.leaf 107) (.leaf 499))))) (.split 29725567231 (.split 28554518527 (.split 28477227007 (.leaf 5693) (.leaf 61)) (.split 28554919807 (.leaf 191) (.split 29481556333 (.leaf 367) (.leaf 1459)))) (.split 29792527823 (.split 29727888383 (.leaf 71) (.split 29788750213 (.leaf 151) (.leaf 191))) (.split 29796269311 (.leaf 101) (.split 30788351521 (.leaf 401) (.leaf 107)))))) (.split 34355412991 (.split 33089095807 (.split 31968833023 (.split 31711964341 (.leaf 137) (.leaf 311)) (.split 32830609633 (.leaf 35797) (.split 33088298071 (.leaf 67) (.leaf 1103)))) (.split 34351361663 (.split 33095155711 (.leaf 1607) (.split 33178951711 (.leaf 149) (.leaf 719))) (.split 34353184807 (.leaf 109) (.split 34355281951 (.leaf 89519) (.leaf 53))))) (.split 34627649527 (.split 34594095103 (.split 34359670783 (.leaf 131) (.leaf 33773)) (.split 34621620223 (.leaf 103) (.split 34622515327 (.leaf 47857) (.leaf 100769)))) (.split 36305608693 (.split 35097933823 (.leaf 2791) (.split 36247652383 (.leaf 89) (.leaf 32233))) (.split 36305887231 (.leaf 61) (.split 36305895421 (.leaf 677) (.leaf 1091)))))))

private def hints51 : TrialFactors := (.split 39416471551 (.split 37513559737 (.split 36939231103 (.split 36860766847 (.split 36854075263 (.leaf 131) (.leaf 127)) (.split 36938116297 (.leaf 139) (.split 36938867087 (.leaf 4591) (.leaf 59)))) (.split 36943429631 (.split 36943347421 (.leaf 709) (.split 36943428607 (.leaf 149) (.leaf 307))) (.split 36946854913 (.leaf 101) (.split 37148608711 (.leaf 997) (.leaf 71))))) (.split 38885391367 (.split 38363162953 (.split 38016991231 (.leaf 337) (.leaf 337)) (.split 38379423793 (.leaf 653) (.split 38379978487 (.leaf 334861) (.leaf 101)))) (.split 39191276983 (.split 39184399207 (.leaf 373) (.split 39191267047 (.leaf 167) (.leaf 101))) (.split 39191464447 (.leaf 24109) (.split 39411482623 (.leaf 71) (.leaf 653)))))) (.split 39939446017 (.split 39637220641 (.split 39417012223 (.split 39416479741 (.leaf 59) (.leaf 4937)) (.split 39432445951 (.leaf 383) (.split 39637188511 (.leaf 991) (.leaf 101)))) (.split 39728144383 (.split 39723444223 (.leaf 59) (.split 39723446143 (.leaf 8627) (.leaf 10837))) (.split 39728369341 (.leaf 107) (.split 39927204607 (.leaf 229) (.leaf 9397))))) (.split 40488196663 (.split 39967522711 (.split 39943778117 (.leaf 59) (.leaf 181)) (.split 40018640383 (.leaf 79) (.split 40170297367 (.leaf 1039) (.leaf 53)))) (.split 42381732857 (.split 41362110721 (.leaf 73) (.split 41469083647 (.leaf 580529) (.leaf 73))) (.split 42617118727 (.leaf 97) (.split 42784661287 (.leaf 131) (.leaf 2027)))))))

private def hints52 : TrialFactors := (.split 51529056223 (.split 49257518623 (.split 46170533791 (.split 45810120703 (.split 45471276511 (.leaf 17729) (.leaf 131)) (.split 45830319217 (.leaf 2111) (.split 46162509823 (.leaf 79) (.leaf 857)))) (.split 47956074241 (.split 46170545401 (.leaf 53) (.split 47953076221 (.leaf 7253) (.leaf 80953))) (.split 49181788741 (.leaf 83) (.split 49248886783 (.leaf 787) (.leaf 2131))))) (.split 49633338367 (.split 49257809287 (.split 49257765247 (.leaf 59) (.leaf 4889)) (.split 49358563327 (.leaf 163) (.split 49385811967 (.leaf 223) (.leaf 607)))) (.split 51136552031 (.split 50316178567 (.leaf 182239) (.split 50465865727 (.leaf 4091) (.leaf 264553))) (.split 51395976703 (.leaf 751) (.split 51528039421 (.leaf 233) (.leaf 36857)))))) (.split 51539607527 (.split 51539202031 (.split 51533242363 (.split 51533053951 (.leaf 223) (.leaf 283)) (.split 51533266937 (.leaf 149) (.split 51533266943 (.leaf 5051) (.leaf 93893)))) (.split 51539213567 (.split 51539202047 (.leaf 211) (.split 51539213471 (.leaf 73061) (.leaf 383))) (.split 51539492863 (.leaf 119653) (.split 51539509247 (.leaf 1487) (.leaf 211))))) (.split 54862544887 (.split 53375270911 (.split 52658044927 (.leaf 1667) (.leaf 107)) (.split 53881634047 (.leaf 349) (.split 54817771543 (.leaf 255847) (.leaf 149)))) (.split 55286680837 (.split 54865430527 (.leaf 43133) (.split 55136749567 (.leaf 1291) (.leaf 4507))) (.split 55293404167 (.leaf 79) (.split 55297281223 (.leaf 27617) (.leaf 113)))))))

private def hints53 : TrialFactors := (.split 66370154623 (.split 59444756863 (.split 56123671447 (.split 55720646143 (.split 55719579647 (.leaf 2081) (.leaf 601)) (.split 55827679231 (.leaf 71) (.split 55834574821 (.leaf 213589) (.leaf 67)))) (.split 57883705471 (.split 56507982367 (.leaf 97) (.split 56953929727 (.leaf 59) (.leaf 487))) (.split 58561912831 (.leaf 6971) (.split 59126800351 (.leaf 199) (.leaf 131))))) (.split 64429029871 (.split 59592671101 (.split 59585055643 (.leaf 313) (.leaf 131)) (.split 63073941901 (.leaf 151) (.split 63436466503 (.leaf 113) (.leaf 421)))) (.split 66178284511 (.split 65661185503 (.leaf 181) (.split 66100133887 (.leaf 20549) (.leaf 2129))) (.split 66184675327 (.leaf 227) (.split 66190180351 (.leaf 53) (.leaf 421)))))) (.split 69647462431 (.split 68984551423 (.split 68706369631 (.split 66646175191 (.leaf 337) (.leaf 127)) (.split 68710563871 (.leaf 139) (.split 68719345663 (.leaf 373) (.leaf 20897)))) (.split 69243610651 (.split 69062738047 (.leaf 643) (.split 69063398407 (.leaf 1783) (.leaf 79))) (.split 69243676687 (.leaf 317) (.split 69254217727 (.leaf 409) (.leaf 127))))) (.split 72611790847 (.split 71925432703 (.split 71376291967 (.leaf 102539) (.leaf 61)) (.split 72610742263 (.leaf 32203) (.split 72611773951 (.leaf 283) (.leaf 1999)))) (.split 73594040017 (.split 73296192751 (.leaf 61) (.split 73309616143 (.leaf 647) (.leaf 9173))) (.split 73874832673 (.leaf 233) (.split 73876373503 (.leaf 1153) (.leaf 245527)))))))

private def hints54 : TrialFactors := (.split 83533755127 (.split 79274376991 (.split 77766589951 (.split 73893709831 (.split 73880434687 (.leaf 157) (.leaf 61)) (.split 75932617087 (.leaf 97) (.split 76518454783 (.leaf 331) (.leaf 463)))) (.split 78824401153 (.split 78383151103 (.leaf 5333) (.split 78824342353 (.leaf 101) (.leaf 11987))) (.split 78832992253 (.leaf 503) (.split 79274369023 (.leaf 8641) (.leaf 13841))))) (.split 81603736567 (.split 79437008257 (.split 79274377183 (.leaf 71) (.leaf 122131)) (.split 79447081981 (.leaf 61) (.split 79489605631 (.leaf 67) (.leaf 7193)))) (.split 82933054663 (.split 82812397783 (.leaf 83) (.split 82927568431 (.leaf 513053) (.leaf 113))) (.split 82940264447 (.leaf 857) (.split 82946097151 (.leaf 8311) (.leaf 673)))))) (.split 95906168431 (.split 91653231541 (.split 85420031491 (.split 85234237447 (.leaf 431) (.leaf 18223)) (.split 86726261071 (.leaf 449) (.split 91620245503 (.leaf 93179) (.leaf 59)))) (.split 94489010131 (.split 92324843551 (.leaf 191) (.split 92341615231 (.leaf 349) (.leaf 53))) (.split 94489280383 (.leaf 80513) (.split 94489280467 (.leaf 53) (.leaf 71719))))) (.split 98704711933 (.split 98503692541 (.split 95906168447 (.leaf 4723) (.leaf 103)) (.split 98507141911 (.leaf 229) (.split 98515624447 (.leaf 9857) (.leaf 2383)))) (.split 98784053503 (.split 98705088511 (.leaf 653) (.split 98717130751 (.leaf 739) (.leaf 113))) (.split 99828643903 (.leaf 79) (.split 100913250301 (.leaf 359) (.leaf 54181)))))))

private def hints55 : TrialFactors := (.split 109711288831 (.split 103078404031 (.split 102809970751 (.split 100931538943 (.split 100930961407 (.leaf 11927) (.leaf 109)) (.split 102680755711 (.leaf 79) (.split 102791954431 (.leaf 3259) (.leaf 173)))) (.split 103062437887 (.split 102810779647 (.leaf 29959) (.split 103061651551 (.leaf 77617) (.leaf 109))) (.split 103066042367 (.leaf 797) (.split 103066533887 (.leaf 207497) (.leaf 233))))) (.split 105935904127 (.split 105301785727 (.split 103079215103 (.leaf 1531) (.leaf 53)) (.split 105316089511 (.leaf 157) (.split 105321070303 (.leaf 67) (.leaf 61)))) (.split 106750803967 (.split 106505579281 (.leaf 19507) (.split 106730995213 (.leaf 1823) (.leaf 52727))) (.split 106787784127 (.leaf 661) (.split 107763268051 (.leaf 89) (.leaf 468371)))))) (.split 118253600767 (.split 111439159291 (.split 110568540847 (.split 109731381247 (.leaf 83) (.leaf 401839)) (.split 110581274623 (.leaf 109) (.split 110594883583 (.leaf 191) (.leaf 97)))) (.split 113015988223 (.split 111668271103 (.leaf 53) (.split 111713518087 (.leaf 461) (.leaf 71261))) (.split 113322343843 (.leaf 107) (.split 114790709941 (.leaf 53) (.leaf 349))))) (.split 126147289087 (.split 119185077247 (.split 119158591093 (.leaf 80909) (.leaf 1913)) (.split 123153406087 (.leaf 208213) (.split 126147288991 (.leaf 499) (.leaf 653)))) (.split 127875334141 (.split 127358991967 (.leaf 163) (.split 127859724361 (.leaf 163) (.leaf 94613))) (.split 132356383231 (.leaf 641) (.split 132356569087 (.leaf 167) (.leaf 139)))))))

private def hints56 : TrialFactors := (.split 151865234167 (.split 137437642753 (.split 136364168977 (.split 132380244103 (.split 132369342463 (.leaf 59) (.leaf 79)) (.split 132380557303 (.leaf 46811) (.split 136340238367 (.leaf 79) (.leaf 210437)))) (.split 137421127807 (.split 137405497331 (.leaf 569) (.split 137405497343 (.leaf 151) (.leaf 97))) (.split 137421651967 (.leaf 619) (.split 137421914143 (.leaf 28627) (.leaf 7817))))) (.split 147752465191 (.split 138490145407 (.split 137438953471 (.leaf 89) (.leaf 223)) (.split 145223548927 (.leaf 2953) (.split 147443067391 (.leaf 503) (.leaf 71)))) (.split 147790486903 (.split 147760873471 (.leaf 367) (.split 147772551461 (.leaf 1091) (.leaf 3511))) (.split 148585544671 (.leaf 79) (.split 148612287013 (.leaf 89527) (.leaf 71)))))) (.split 158548882567 (.split 156765857791 (.split 156730170391 (.split 155541565471 (.leaf 84463) (.leaf 89)) (.split 156737596831 (.leaf 16139) (.split 156765068077 (.leaf 472541) (.leaf 3571)))) (.split 157665918847 (.split 157647110143 (.leaf 127) (.split 157665886207 (.leaf 71) (.leaf 2887))) (.split 157665918967 (.leaf 9377) (.split 158529504967 (.leaf 619) (.leaf 941))))) (.split 159757784071 (.split 158913335221 (.split 158912574871 (.leaf 653) (.leaf 6607)) (.split 158913477367 (.leaf 367) (.split 158913789877 (.leaf 113) (.leaf 198571)))) (.split 165878739043 (.split 160124993023 (.leaf 181) (.split 164158916413 (.leaf 67) (.leaf 9173))) (.split 170472617983 (.leaf 241) (.split 184649676097 (.leaf 103) (.leaf 99089)))))))

private def hints57 : TrialFactors := (.split 213461990431 (.split 201264714271 (.split 196738888831 (.split 188977068541 (.split 184683241471 (.leaf 1429) (.leaf 97)) (.split 191788711423 (.leaf 347) (.split 195491790847 (.leaf 373) (.leaf 1801)))) (.split 197409047293 (.split 197007570943 (.leaf 1759) (.split 197031060991 (.leaf 2663) (.leaf 173))) (.split 197433713023 (.leaf 109) (.split 197543247871 (.leaf 179) (.leaf 2099))))) (.split 206132953087 (.split 206124482623 (.split 204547817423 (.leaf 28547) (.leaf 179)) (.split 206124867583 (.leaf 131) (.split 206124873727 (.leaf 923453) (.leaf 167)))) (.split 210642140671 (.split 206156808191 (.leaf 2237) (.split 206156854271 (.leaf 1151) (.leaf 103))) (.split 211373459893 (.leaf 1213) (.split 211825041943 (.leaf 16693) (.leaf 97)))))) (.split 233718093823 (.split 225174372223 (.split 221163603967 (.split 213501083647 (.leaf 21821) (.leaf 211)) (.split 221189128183 (.leaf 3623) (.split 224494685791 (.leaf 304961) (.leaf 44843)))) (.split 227787692113 (.split 225942948991 (.leaf 20333) (.split 226031929471 (.leaf 79) (.leaf 139))) (.split 227789136481 (.leaf 3217) (.split 227817163537 (.leaf 277) (.leaf 7333))))) (.split 255750668287 (.split 238370684407 (.split 237705734143 (.leaf 223) (.leaf 42293)) (.split 238370684413 (.leaf 3617) (.split 255718326271 (.leaf 52069) (.leaf 139)))) (.split 264761114623 (.split 262644882943 (.leaf 281) (.split 264400534861 (.leaf 72221) (.leaf 53))) (.split 274810994663 (.leaf 15731) (.split 274827567103 (.leaf 7681) (.leaf 677)))))))

private def hints58 : TrialFactors := (.split 366414462943 (.split 313493143423 (.split 276980301823 (.split 276253593631 (.split 274877120383 (.leaf 79) (.leaf 1511)) (.split 276301151743 (.leaf 2663) (.split 276752758783 (.leaf 571) (.leaf 197)))) (.split 293184771007 (.split 276991541251 (.leaf 58271) (.split 289981594621 (.leaf 107) (.leaf 257))) (.split 297171091453 (.leaf 79) (.split 313475193631 (.leaf 128291) (.leaf 32423))))) (.split 317486969983 (.split 315272441863 (.split 313531715437 (.leaf 2153) (.leaf 7949)) (.split 315459510271 (.leaf 443) (.split 317097507967 (.leaf 1277) (.leaf 73)))) (.split 317958422527 (.split 317788479487 (.leaf 1627) (.split 317827579903 (.leaf 15131) (.leaf 1439))) (.split 319695128407 (.leaf 11071) (.split 330918821887 (.leaf 383) (.leaf 131)))))) (.split 390984630271 (.split 369364363903 (.split 369232446721 (.split 366414659581 (.leaf 659) (.leaf 59)) (.split 369364269991 (.leaf 179) (.split 369364281343 (.leaf 487) (.leaf 277)))) (.split 390933616981 (.split 369366130687 (.leaf 1721) (.split 383624673791 (.leaf 59) (.leaf 79))) (.split 390980598727 (.leaf 223) (.split 390981554077 (.leaf 1543) (.leaf 406037))))) (.split 403653001207 (.split 393523370263 (.split 393477777631 (.leaf 1237) (.leaf 61)) (.split 394014770047 (.leaf 113089) (.split 394062497791 (.leaf 38047) (.leaf 751)))) (.split 409095110653 (.split 403675578433 (.leaf 8807) (.split 403723845247 (.leaf 163) (.leaf 10357))) (.split 412264300543 (.leaf 89) (.split 412316073853 (.leaf 179) (.leaf 4903)))))))

private def hints59 : TrialFactors := (.split 553960245247 (.split 492613624351 (.split 446854072351 (.split 438900359101 (.split 430121946391 (.leaf 1901) (.leaf 647)) (.split 442378268677 (.leaf 89) (.split 444858177793 (.leaf 13291) (.leaf 61)))) (.split 476707684351 (.split 456878715967 (.leaf 162709) (.split 471761180353 (.leaf 103) (.leaf 389))) (.split 476740308991 (.leaf 148303) (.split 492613392223 (.leaf 224131) (.leaf 194101))))) (.split 529457347423 (.split 511501328383 (.split 507415041031 (.leaf 139) (.leaf 211)) (.split 511501336447 (.leaf 131) (.split 529453774021 (.leaf 467) (.leaf 9349)))) (.split 549751611391 (.split 549655150591 (.leaf 67) (.split 549684510853 (.leaf 18719) (.leaf 1451))) (.split 553505521663 (.leaf 18583) (.split 553959547051 (.leaf 6121) (.leaf 370571)))))) (.split 630591731551 (.split 594450317311 (.split 580889739103 (.split 553960598143 (.leaf 53) (.leaf 67)) (.split 594342313777 (.leaf 40357) (.split 594448134913 (.leaf 173431) (.leaf 1489)))) (.split 614079655927 (.split 607460936671 (.leaf 367) (.split 608271859711 (.leaf 53) (.leaf 3167))) (.split 627063431167 (.leaf 491) (.split 629236218823 (.leaf 18041) (.leaf 109))))) (.split 635576655871 (.split 630672195583 (.split 630663675391 (.leaf 349) (.leaf 449)) (.split 630672326653 (.leaf 107) (.split 634195530271 (.leaf 1291) (.leaf 72953)))) (.split 738732261031 (.split 635653340887 (.leaf 56671) (.split 639480359191 (.leaf 25469) (.leaf 67))) (.split 738732921853 (.leaf 1543) (.split 767249347453 (.leaf 78437) (.leaf 220673)))))))

private def hints60 : TrialFactors := (.split 884694466687 (.split 818190221311 (.split 789737111551 (.split 788029164541 (.split 781967163391 (.leaf 197) (.leaf 1097)) (.split 788120297983 (.leaf 3167) (.split 789637695487 (.leaf 89) (.leaf 70901)))) (.split 798729699283 (.split 790129255423 (.leaf 613) (.split 790267741183 (.leaf 1699) (.leaf 2209853))) (.split 807447690463 (.leaf 463) (.split 818087223427 (.leaf 401) (.leaf 139))))) (.split 854358006583 (.split 824531877823 (.split 824499494911 (.leaf 149) (.leaf 292661)) (.split 824627232511 (.leaf 269) (.split 824632147711 (.leaf 53) (.leaf 233)))) (.split 882187993087 (.split 877800587263 (.leaf 521) (.split 877800718303 (.leaf 71) (.leaf 433))) (.split 884601257983 (.leaf 223) (.split 884654415871 (.leaf 12959) (.leaf 311)))))) (.split 1181997287551 (.split 1022873305087 (.split 898792177201 (.split 898784043007 (.leaf 95189) (.leaf 677)) (.split 911268654151 (.leaf 229) (.split 985168238401 (.leaf 5737) (.leaf 503)))) (.split 1099371118591 (.split 1061726455807 (.leaf 331) (.split 1099301914111 (.leaf 331) (.leaf 19427))) (.split 1099411226623 (.leaf 1423) (.split 1177504640287 (.leaf 229) (.leaf 127))))) (.split 1253996232703 (.split 1188684357373 (.split 1182323965951 (.leaf 1321) (.leaf 269)) (.split 1227999253801 (.leaf 97613) (.split 1244265439231 (.leaf 127) (.leaf 109)))) (.split 1254130449841 (.split 1254120545791 (.leaf 983) (.split 1254126861751 (.leaf 383) (.leaf 491))) (.split 1261838040823 (.leaf 67) (.split 1268390031871 (.leaf 727241) (.leaf 61)))))))

private def hints61 : TrialFactors := (.split 1769526493183 (.split 1576248487201 (.split 1465657851871 (.split 1271300278111 (.split 1270997009707 (.leaf 271) (.leaf 6247)) (.split 1271307819007 (.leaf 2579) (.split 1323588368383 (.leaf 61) (.leaf 283)))) (.split 1563734467927 (.split 1477197408781 (.leaf 331) (.split 1511828486143 (.leaf 149) (.leaf 149))) (.split 1563938521087 (.leaf 331) (.split 1576118779903 (.leaf 1811) (.leaf 181))))) (.split 1644972474367 (.split 1588384108543 (.split 1580345982847 (.leaf 251) (.leaf 59)) (.split 1642942398463 (.leaf 277) (.split 1644967768063 (.leaf 704303) (.leaf 5171)))) (.split 1724429367007 (.split 1694931525631 (.leaf 571) (.split 1708008669181 (.leaf 1049) (.leaf 1511))) (.split 1755702067423 (.leaf 227) (.split 1769513074711 (.leaf 67) (.leaf 59)))))) (.split 2199006478303 (.split 2045596297951 (.split 1892057612287 (.split 1891708641343 (.leaf 2198003) (.leaf 211663)) (.split 2018356625407 (.leaf 378823) (.split 2029660164127 (.leaf 90703) (.leaf 181)))) (.split 2118084877057 (.split 2045998260223 (.leaf 38377) (.split 2117815096087 (.leaf 70667) (.leaf 137))) (.split 2198740140823 (.leaf 71) (.split 2198746431487 (.leaf 24169) (.leaf 61))))) (.split 2507972732983 (.split 2216136015871 (.split 2199023255551 (.leaf 26627) (.leaf 13367)) (.split 2364173975551 (.leaf 93103) (.split 2507801608183 (.leaf 97) (.leaf 67)))) (.split 2909418624127 (.split 2542306623487 (.leaf 241) (.split 2557921436767 (.leaf 2539) (.leaf 383))) (.split 2931317276413 (.leaf 31387) (.split 3148211026501 (.leaf 197) (.leaf 1093)))))))

private def hints62 : TrialFactors := (.split 4398012882943 (.split 3539053051903 (.split 3370274250751 (.split 3152505995263 (.split 3152231547391 (.leaf 53) (.leaf 277)) (.split 3158948446207 (.leaf 3557) (.split 3220235428351 (.leaf 33721) (.leaf 73)))) (.split 3416007565063 (.split 3415391846623 (.leaf 76283) (.split 3415391846653 (.leaf 281) (.leaf 61))) (.split 3416017334263 (.leaf 293) (.split 3440975571133 (.leaf 40801) (.leaf 1306667))))) (.split 4059254348833 (.split 3616511611423 (.split 3573405759487 (.leaf 2441) (.leaf 53)) (.split 3747584613697 (.leaf 73) (.split 3805526056141 (.leaf 59) (.leaf 251)))) (.split 4236138213121 (.split 4059262091263 (.leaf 251) (.split 4091216981503 (.leaf 102533) (.leaf 16453))) (.split 4397241073663 (.leaf 3571) (.split 4397509640191 (.leaf 401) (.leaf 503)))))) (.split 6254937871711 (.split 4729295863807 (.split 4398012956671 (.split 4398012891133 (.leaf 3299) (.leaf 4421)) (.split 4710252180097 (.leaf 311) (.split 4729282333183 (.leaf 151) (.leaf 67189)))) (.split 5073560127487 (.split 4754737429501 (.leaf 317771) (.split 5045367941377 (.leaf 6257) (.leaf 5813))) (.split 5454388930453 (.leaf 863) (.split 5862634553311 (.leaf 109) (.leaf 863))))) (.split 8118508697671 (.split 6595996024831 (.split 6304993948807 (.leaf 2207) (.leaf 659)) (.split 7149665157631 (.leaf 1457891) (.split 7551313841023 (.leaf 97) (.leaf 1531)))) (.split 8471325450751 (.split 8182385191807 (.leaf 1074299) (.split 8246125248511 (.leaf 192601) (.leaf 131))) (.split 8796023816191 (.leaf 7069) (.split 8796093022207 (.leaf 20333) (.leaf 431)))))))

private def hints63 : TrialFactors := (.split 33885301803007 (.split 14153620127743 (.split 12608926189567 (.split 9509477020447 (.split 9509474859007 (.leaf 757) (.leaf 1297)) (.split 9825274492927 (.leaf 131) (.split 11727390900223 (.leaf 107) (.leaf 1875833)))) (.split 13157369775103 (.split 12608950239103 (.leaf 3067) (.split 12634203127807 (.leaf 719) (.leaf 7547))) (.split 14044809396223 (.leaf 723263) (.split 14114237088961 (.leaf 118163) (.leaf 12853))))) (.split 23636613791743 (.split 17589832533073 (.split 15222104224567 (.leaf 241) (.leaf 73)) (.split 17592152489983 (.leaf 958289) (.split 20294240509951 (.leaf 67) (.leaf 239)))) (.split 25414145736703 (.split 25020837907423 (.leaf 13997) (.split 25268406255607 (.leaf 149) (.leaf 733))) (.split 26319559589887 (.leaf 34231) (.split 32984500994047 (.leaf 83) (.leaf 419)))))) (.split 52767968174083 (.split 40681813827583 (.split 35179842253183 (.split 34909427597311 (.leaf 83) (.leaf 181)) (.split 35184095264767 (.leaf 349) (.split 40681813704703 (.leaf 31013) (.leaf 109)))) (.split 51676979396023 (.split 50045800019143 (.leaf 59233) (.split 50435404137463 (.leaf 199) (.leaf 71))) (.split 52767867551743 (.leaf 32475979) (.split 52767966101503 (.leaf 1889) (.leaf 225263))))) (.split 140737488355327 (.split 70355857178623 (.split 60872812232731 (.leaf 195479) (.split 67770603605983 (.leaf 113) (.leaf 89))) (.split 70359885807487 (.leaf 269) (.split 70368188432383 (.leaf 7129) (.leaf 73523)))) (.split 562949953421311 (.split 161452115099641 (.leaf 2351) (.split 211058849349631 (.leaf 541) (.leaf 26497))) (.split 750553017613303 (.leaf 127) (.split 844235397398527 (.leaf 290369) (.leaf 67)))))))

private def hints64 : TrialFactors := (.split 872761951 (.split 46360333 (.split 4885471 (.split 860191 (.split 196093 (.split 98291 hints0 hints1) (.split 437911 hints2 hints3)) (.split 2213503 (.split 1336147 hints4 hints5) (.split 3413551 hints6 hints7))) (.split 17727487 (.split 9295261 (.split 6814903 hints8 hints9) (.split 12534751 hints10 hints11)) (.split 27885271 (.split 21369727 hints12 hints13) (.split 37181047 hints14 hints15)))) (.split 213254143 (.split 96963343 (.split 67121363 (.split 54423293 hints16 hints17) (.split 78186607 hints18 hints19)) (.split 148709887 (.split 123890047 hints20 hints21) (.split 178913407 hints22 hints23))) (.split 438940807 (.split 312664063 (.split 259213183 hints24 hints25) (.split 387833023 hints26 hints27)) (.split 625340413 (.split 541064191 hints28 hints29) (.split 771227551 hints30 hints31))))) (.split 16546168831 (.split 3455266901 (.split 1714140601 (.split 1172307943 (.split 1006652561 hints32 hints33) (.split 1498539071 hints34 hints35)) (.split 2391438463 (.split 2036086783 hints36 hints37) (.split 2973287423 hints38 hints39))) (.split 7374329491 (.split 4954629181 (.split 4136142847 hints40 hints41) (.split 6392111071 hints42 hints43)) (.split 10738171903 (.split 9287581663 hints44 hints45) (.split 12884800111 hints46 hints47)))) (.split 132364461727 (.split 43363130623 (.split 26483305087 (.split 19872401407 hints48 hints49) (.split 36654808831 hints50 hints51)) (.split 73877728303 (.split 55297595167 hints52 hints53) (.split 100930961311 hints54 hints55))) (.split 767249347583 (.split 274875736063 (.split 184682135167 hints56 hints57) (.split 421284280831 hints58 hints59)) (.split 3151949715391 (.split 1268390034943 hints60 hints61) (.split 9455978300413 hints62 hints63))))))

private def hints : TrialFactors := hints64

def comp (v : ℕ) : Bool :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q => v % q == 0 && Nat.blt q v) ||
    let d := hints.lookup v
    (Nat.blt 1 d && Nat.blt d v && v % d == 0)

lemma not_comp {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : comp p = false := by
  have h := not_compOriginal hp hp2
  unfold compOriginal at h
  refine Bool.or_eq_false_iff.mpr ⟨(Bool.or_eq_false_iff.mp h).1, ?_⟩
  by_contra hf
  simp only [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hf
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hf.2) with h | h <;> omega

/-- Test membership in the known and excluded lists. -/
def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => Nat.beq v x || memB v t

/-- A candidate that needs no attention: zero, certainly not prime, known, or excluded. -/
def dead (X Y : List ℕ) (v : ℕ) : Bool :=
  v == 0 || comp v || memB v X || memB v Y

/-- The least value in a nonempty list. -/
def minOpt : List ℕ → Option ℕ
  | [] => none
  | v :: t => match minOpt t with
    | none => some v
    | some u => some (min v u)

theorem minOpt_none : ∀ l : List ℕ, minOpt l = none → l = []
  | [], _ => rfl
  | v :: t, h => by
    unfold minOpt at h
    split at h <;> exact absurd h (by simp)

theorem minOpt_some : ∀ (l : List ℕ) (y : ℕ), minOpt l = some y → y ∈ l ∧ ∀ v ∈ l, y ≤ v
  | [], y, h => by simp [minOpt] at h
  | v :: t, y, h => by
    unfold minOpt at h
    split at h
    · rename_i hn
      have ht := minOpt_none t hn
      rw [Option.some.injEq] at h
      subst h
      subst ht
      exact ⟨List.mem_cons_self, fun w hw => by rw [List.mem_singleton.mp hw]⟩
    · rename_i u hu
      obtain ⟨hut, hmin⟩ := minOpt_some t u hu
      rw [Option.some.injEq] at h
      subst h
      refine ⟨?_, fun w hw => ?_⟩
      · rcases Nat.le_total v u with hvu | huv
        · rw [Nat.min_eq_left hvu]
          exact List.mem_cons_self
        · rw [Nat.min_eq_right huv]
          exact List.mem_cons_of_mem _ hut
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact Nat.min_le_left _ _
        · exact (Nat.min_le_right _ _).trans (hmin w hw)

theorem memB_iff (v : ℕ) : ∀ l : List ℕ, memB v l = true ↔ v ∈ l
  | [] => by simp [memB]
  | x :: t => by
    unfold memB
    rw [Bool.or_eq_true, memB_iff v t, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ Nat.beq_refl v)
      · exact Or.inr h

theorem dead_cons {X Y : List ℕ} {y v : ℕ} (h : dead X (y :: Y) v = false) : dead X Y v = false ∧ v ≠ y := by
  unfold dead at h ⊢
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at h ⊢
  have h2 : ¬ v ∈ y :: Y := fun hm => by
    rw [(memB_iff v (y :: Y)).mpr hm] at h
    exact absurd h.2 (by simp)
  refine ⟨⟨h.1, ?_⟩, fun hvy => h2 (hvy ▸ List.mem_cons_self)⟩
  by_contra hc
  rw [Bool.not_eq_false, memB_iff] at hc
  exact h2 (List.mem_cons_of_mem _ hc)

def firstPrime (X Y l : List ℕ) : Option ℕ :=
  minOpt (l.filter fun v => !(dead X Y v))

lemma firstPrime_none {X Y l : List ℕ} (h : firstPrime X Y l = none) :
    ∀ v ∈ l, dead X Y v = true := by
  have H := minOpt_none _ h
  intro v hv
  by_contra hd
  have hf : dead X Y v = false := by cases he : dead X Y v <;> simp_all
  have hm : v ∈ l.filter (fun z => !(dead X Y z)) := by simp [hv,hf]
  rw [H] at hm
  exact List.not_mem_nil hm

lemma firstPrime_some {X Y l : List ℕ} {y : ℕ} (h : firstPrime X Y l = some y) :
    y ∈ l ∧ dead X Y y = false ∧ ∀ v ∈ l, dead X Y v = false → y ≤ v := by
  obtain ⟨hy,hm⟩ := minOpt_some _ _ h
  obtain ⟨hyl,hyf⟩ := List.mem_filter.mp hy
  exact ⟨hyl, by simpa using hyf, fun v hv hd => hm v (by simp [hv,hd])⟩

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h61 : c ≠ 61)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨h61, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

theorem opens_cons (y : ℕ) (X : List ℕ) : opens (y :: X) = opensCons y X (opens X) := by
  unfold opens opensCons
  rw [List.filter_cons, List.filter_filter]
  have hrest : List.filter (fun c => c != 61 && (y :: X).all (fun x => (x + 1) % c != 0)) X =
      List.filter (fun c => ((y + 1) % c != 0) && (c != 61 && X.all (fun x => (x + 1) % c != 0))) X := by
    refine List.filter_congr fun c _ => ?_
    rw [List.all_cons]
    cases ((y + 1) % c != 0) <;> simp
  rw [hrest]
  split_ifs <;> rfl

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/-- The ledger: a set `T` of simple primes outside `X` contributes its `q + 1` next to those of `X`. -/
theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 5 ∣ 3 ^ a * s) : 3 ^ 5 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

/-- The only `2 ^ i * w` in `(N, 2 * N)` is the one given by the binary logarithm of `N / w`. -/
theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
    2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

-- Section 4. The window lemma: a simple prime of the window `[N, 2 * N - 1)` outside `X` is a candidate.

theorem cand_mem {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ} (h : St P X Y N)
    {p : ℕ} (hp : p ∈ P) (hpN : ¬ p < N) (hpN' : p + 1 < 2 * N) (hpX : p ∉ X) : p ∈ cands X N ∧ dead X Y p = false := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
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
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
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
  refine ⟨?_, ?_⟩
  · unfold cands candsA
    rw [List.mem_filter, List.mem_flatMap, Nat.blt_eq]
    refine ⟨⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hjL, ?_⟩, List.mem_map.mpr ⟨d, hmem, hv⟩⟩, hpN'⟩
    rw [bne_iff_ne]
    exact fun h0 => hled (Nat.dvd_of_mod_eq_zero h0)
  · unfold dead
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨⟨hpp.ne_zero, not_comp hpp hp2⟩, ?_⟩, ?_⟩
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hpX hc
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hY p hc hp

theorem extend {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N N' : ℕ}
    (h : St P X Y N) (hN' : N' < 2 * N) (hchk : ∀ v ∈ cands X N, dead X Y v = false → N' ≤ v) :
    St P X Y N' := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact h.2.2.2 p hp hpN
  by_contra hpX
  obtain ⟨hc, hd⟩ := cand_mem C h hp hpN (by omega) hpX
  have := hchk p hc hd
  omega

-- Section 5. The two contradictions.

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : upOk X = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOk, upOkA, Nat.ble_eq] at hchk
  have hF : X.toFinset ⊆ P := fun p hp => hXP p (List.mem_toFinset.mp hp)
  have hpos (p : ℕ) (hp : p ∈ X) : 0 < p := (C.hP p (hXP p hp)).1.pos
  have hPi : (0 : ℚ) < X.prod := by exact_mod_cast List.prod_pos hpos
  have hweight : (∏ p ∈ X.toFinset, (1 + 1 / (p : ℚ))) = (succProd X : ℚ) / X.prod := by
    rw [List.prod_toFinset _ hXn, weight_list X hpos]
  have hnum : (2 : ℚ) ≤ (244 / 243) * ((succProd X : ℚ) / X.prod) := by
    have hq : (2 * 243 : ℚ) * (X.prod : ℚ) ≤ 244 * (succProd X : ℚ) := by exact_mod_cast hchk
    rw [← mul_div_assoc, le_div_iff₀ hPi]
    linarith only [hq]
  have hmono : (∏ p ∈ X.toFinset, (1 + 1 / (p : ℚ))) ≤ ∏ p ∈ P, (1 + 1 / (p : ℚ)) :=
    Finset.prod_le_prod_of_subset_of_one_le hF (fun p _ => by positivity)
      (fun p _ _ => le_add_of_nonneg_right (by positivity))
  rw [hweight] at hmono
  exact (not_lt_of_ge (hnum.trans (mul_le_mul_of_nonneg_left hmono (by norm_num)))) C.upper

theorem final_ineq {S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 46 + 1) * 244 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 46 * 243 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 46) * (244 / 243) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) < 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have e : (1 + 1 / (2 : ℚ) ^ 46) * (244 / 243) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 46 + 1) * 244 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 46 * 243 * Pi * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : lowOk X N = true) : False := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  simp only [lowOk, lowOkA, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  change (2 ^ 46 + 1) * 244 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X + 1) <
    2 * 2 ^ 46 * 243 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (N - 3) at hnum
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
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (opens X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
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
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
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
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    have : (5 : ℚ) ≤ N := by exact_mod_cast hN5
    exact div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := C.lower
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq hN5 hPipos hnum
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have h2 := mul_le_mul_of_nonneg_left hQle hSq
  apply (not_lt_of_ge hbal)
  calc
    _ ≤ (1 + 1 / (2 : ℚ) ^ 46) * (244 / 243) * ((succProd X : ℚ) / (X.prod : ℚ) *
        ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3)))) := by
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (1 + 1 / (2 : ℚ) ^ 46) * (244 / 243) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by ring
    _ < 2 := hfin

lemma advance_one {P : Finset ℕ} {X Y : List ℕ} {N : ℕ} (h : St P X Y N)
    (hN : N ∈ P → N ∈ X) : St P X Y (N + 1) := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  intro p hp hlt
  by_cases he : p = N
  · subst p
    exact hN hp
  · exact h.2.2.2 p hp (by omega)

/-- Any additional prime below this floor would push the known product above the target. -/
def jumpFloor (S Pi : ℕ) : ℕ := 244 * S / (486 * Pi - 244 * S) + 1

lemma jump_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (hs : St P X Y N) : St P X Y (jumpFloor (succProd X) X.prod) := by
  refine ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩
  intro p hp hpJ
  by_contra hx
  by_cases hu : upOk X = true
  · exact up_kill C hs hu
  have hb : 244 * succProd X < 486 * X.prod := by
    simp only [upOk, upOkA, Nat.ble_eq] at hu
    omega
  have hp' : p ≤ 244 * succProd X / (486 * X.prod - 244 * succProd X) := by
    unfold jumpFloor at hpJ
    omega
  have hm := (Nat.le_div_iff_mul_le (by omega : 0 < 486 * X.prod - 244 * succProd X)).mp hp'
  apply up_kill C (incl hs hp hx)
  simp only [upOk, upOkA, Nat.ble_eq, List.prod_cons, succProd, List.map_cons]
  calc
    2 * 243 * (p * X.prod) = p * (486 * X.prod) := by ring
    _ = p * (486 * X.prod - 244 * succProd X) + p * (244 * succProd X) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hb.le]
    _ ≤ 244 * succProd X + p * (244 * succProd X) := Nat.add_le_add_right hm _
    _ = 244 * ((p + 1) * succProd X) := by ring

-- Section 6. The search, run by the kernel.

/-- The search with fuel `f` from the state `X`, `Y`, `N`. `O`, `S`, `Pi` are the open members of `X`, the product of
the `x + 1` and the product of `X`, kept up to date; `l` holds the candidates of the window `[N, 2 * N - 1)` that
are still to be looked at. A step is a contradiction of one of the two kinds, a hole (a state proved in another
evaluation), the next window when `l` has no live member, or a split on the least live member `y` of `l`: with `y` the
closure moves to `y`, without `y` the search goes on in the same window. -/
def search (holes : List (List ℕ × List ℕ × ℕ)) :
    ℕ → List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _, _ => false
  | f + 1, X, Y, N, O, S, Pi, l =>
    upOkA Pi S || lowOkA O S Pi N || holes.any (fun h => h.1 == X && h.2.1 == Y && h.2.2 == N) ||
      if Nat.blt N (jumpFloor S Pi) then
        search holes f X Y (jumpFloor S Pi) O S Pi (candsA O S (jumpFloor S Pi))
      else
        match firstPrime X Y l with
        | none => search holes f X Y (2 * N - 1) O S Pi (candsA O S (2 * N - 1))
        | some y =>
          lowOkA O S Pi y || (search holes f (y :: X) Y (y + 1) (opensCons y X O) ((y + 1) * S) (y * Pi)
              (candsA (opensCons y X O) ((y + 1) * S) (y + 1)) &&
            search holes f X Y (y + 1) O S Pi (candsA O S (y + 1)))

theorem sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) :
    ∀ (f : ℕ) (X Y : List ℕ) (N : ℕ) (O : List ℕ) (S Pi : ℕ) (l : List ℕ),
      O = opens X → S = succProd X → Pi = X.prod → 1 ≤ N →
      (∀ v ∈ cands X N, dead X Y v = false → v ∈ l) → (∀ v ∈ l, v ∈ cands X N) →
      search holes f X Y N O S Pi l = true → St P X Y N → False
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => by simp [search] at h
  | f + 1, X, Y, N, O, S, Pi, l, hO, hS, hPi, hN1, hI, hII, h, hs => by
    subst hO hS hPi
    unfold search at h
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with ((h | h) | h) | h
    · exact up_kill C hs h
    · exact low_kill C hs h
    · rw [List.any_eq_true] at h
      obtain ⟨⟨hx, hy, hn⟩, hmem, heq⟩ := h
      rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq] at heq
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
      exact hh _ _ _ hmem hs
    · split at h
      · rename_i hjump
        have hlt : N < jumpFloor (succProd X) X.prod := Nat.blt_eq.mp hjump
        exact sound C holes hh f X Y _ _ _ _ _ rfl rfl rfl (by omega)
          (fun v hv _ => hv) (fun v hv => hv) h (jump_sound C hs)
      · split at h
        · rename_i hnone
          have hall := firstPrime_none hnone
          refine sound C holes hh f X Y (2 * N - 1) _ _ _ _ rfl rfl rfl (by omega) (fun v hv _ => hv)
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
          · exact low_kill C hs' h
          rw [Bool.and_eq_true] at h
          by_cases hy : y ∈ P
          · have hl : candsA (opensCons y X (opens X)) ((y + 1) * succProd X) (y + 1) = cands (y :: X) (y + 1) := by
              unfold cands
              rw [opens_cons]
              rfl
            exact sound C holes hh f (y :: X) Y (y + 1) _ _ _ _ (opens_cons y X).symm rfl rfl (by omega)
              (fun v hv _ => hl ▸ hv) (fun v hv => hl ▸ hv) h.1
              (advance_one (incl hs' hy hyX) (fun _ => by simp))
          · exact sound C holes hh f X Y (y + 1) _ _ _ _ rfl rfl rfl (by omega)
              (fun v hv _ => hv) (fun v hv => hv) h.2
              (advance_one hs' (fun ht => (hy ht).elim))

/-- One evaluation of the search, started at a state with the candidates of its window. -/
theorem chunk_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) (f : ℕ) (X Y : List ℕ) (N : ℕ) (hN : 1 ≤ N)
    (h : search holes f X Y N (opens X) (succProd X) X.prod (cands X N) = true) : St P X Y N → False :=
  sound C holes hh f X Y N _ _ _ _ rfl rfl rfl hN (fun v hv _ => hv) (fun v hv => hv) h

def x0 : List ℕ := [5, 7, 11, 13, 19, 31, 61]
def y0 : List ℕ := [3]

end OMA.FermatSupport46.Support
