import Mathlib.NumberTheory.Fermat
import Mathlib.Tactic

/-! When the binary exponent is eight times a prime, all roots except 257
    are large. Their combined contribution to abundancy tends uniformly to one. -/
namespace PrimeCofactor

theorem large_order {r q : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hq : q.Prime)
    (h257 : q ≠ 257) (hd : q ∣ 2^(8*r)+1) : 32*r ∣ q-1 := by
  have hq2 : q ≠ 2 := (even_two.pow_of_ne_zero (mul_ne_zero (by decide) hr.ne_zero)).add_one.ne_two_of_dvd_nat hd
  have : Fact q.Prime := ⟨hq⟩
  have : Fact r.Prime := ⟨hr⟩
  have hor := hr.odd_of_ne_two hr2
  have h256 : q ∣ 256^r+1 := by
    simpa only [pow_mul, show (2:ℕ)^8 = 256 by decide] using hd
  have hcast := (ZMod.natCast_eq_zero_iff _ _).mpr h256
  push_cast at hcast
  have hone : (-(256 : ZMod q))^r = 1 := by rw [hor.neg_pow]; linear_combination -hcast
  have hne : -(256 : ZMod q) ≠ 1 := by
    intro h
    have hn : q ∣ 257 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      norm_num1
      linear_combination -h
    exact h257 ((Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 257)).mp hn)
  have hnonzero : -(256 : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow hr.ne_zero] at hone
    exact zero_ne_one hone
  have hrdiv := ZMod.orderOf_dvd_card_sub_one hnonzero
  rw [orderOf_eq_prime hone hne] at hrdiv
  have hd16 : q ∣ (2^r)^(2^3)+1 := by
    rw [← pow_mul, show r*2^3 = 8*r by ring]
    exact hd
  obtain ⟨k,hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hq hq2 hd16
  have h8 : q%8 = 1 := by norm_num1 at hk; omega
  obtain ⟨y,hy⟩ := (ZMod.exists_sq_eq_two_iff hq2).mpr (Or.inl h8)
  have hd32 : q ∣ (y.val^r)^(2^4)+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [ZMod.natCast_val, ZMod.cast_id, ← pow_mul, show r*16 = 2*(8*r) by ring, pow_mul, sq, ← hy]
    simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using
      (ZMod.natCast_eq_zero_iff _ _).mpr hd
  obtain ⟨l,hl⟩ := Nat.pow_pow_add_primeFactors_one_lt hq hq2 hd32
  have h32 : 32 ∣ q-1 := ⟨l, by norm_num1 at hl; omega⟩
  have hcop := (Nat.coprime_primes Nat.prime_two hr).mpr hr2.symm
  exact (show Nat.Coprime 32 r from hcop.pow_left 5).mul_dvd_of_dvd_of_dvd h32 hrdiv

set_option maxHeartbeats 600000 in
theorem combined_abundancy {r k : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hk : 0 < k) (hsize : 2^k ≤ 32*r) :
    let T : Finset ℕ := (2^(8*r)+1).primeFactors.erase 257
    (∏ q ∈ T, (1 + 1/(q:ℚ))) ≤ (4*(k:ℚ))/(4*k-1) := by
  intro T
  let s := 2^(8*r)+1
  have hlarge {q : ℕ} (h : q ∈ T) : 32*r < q := by
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp h
    have hp := Nat.prime_of_mem_primeFactors hm
    have hd := large_order hr hr2 hp hne (Nat.dvd_of_mem_primeFactors hm)
    have hq2 := hp.two_le
    have hle := Nat.le_of_dvd (show 0 < q-1 by omega) hd
    omega
  have hcard : k*T.card ≤ 8*r := by
    have hlow : 2^(k*T.card) ≤ ∏ q ∈ T, q := calc
      _ = ∏ _q ∈ T, 2^k := by simp [pow_mul]
      _ ≤ _ := Finset.prod_le_prod' (fun q hq => hsize.trans (hlarge hq).le)
    have hdiv := (Finset.prod_dvd_prod_of_subset T s.primeFactors id
      (Finset.erase_subset ..)).trans (Nat.prod_primeFactors_dvd s)
    have htop : ∏ q ∈ T, q ≤ s := Nat.le_of_dvd (Nat.succ_pos _) hdiv
    by_contra! h
    have hpow := Nat.pow_le_pow_right (n := 2) (by decide) (show 8*r+1 ≤ k*T.card by omega)
    rw [pow_succ] at hpow
    have hbig : 1 < (2:ℕ)^(8*r) := Nat.one_lt_pow (mul_ne_zero (by decide) hr.ne_zero) (by decide)
    change ∏ q ∈ T, q ≤ 2^(8*r)+1 at htop
    omega
  let Y : ℚ := 32*r
  have hY : 1 ≤ Y := by dsimp [Y]; exact_mod_cast (show 1 ≤ 32*r by have := hr.pos; omega)
  have hz : 0 ≤ 1 - 1/Y := sub_nonneg.mpr ((div_le_one (by linarith)).mpr hY)
  have hbr := one_add_mul_le_pow (a := -(1/Y)) (by linarith) T.card
  have hfactor {q : ℕ} (hq : q ∈ T) : 1 - 1/Y ≤ (q:ℚ)/(q+1) := by
    have hqY : Y ≤ (q:ℚ) := by dsimp [Y]; exact_mod_cast (hlarge hq).le
    have hp1 : 0 < (q:ℚ)+1 := by positivity
    have hrec := one_div_le_one_div_of_le (by linarith : 0 < Y) (by linarith : Y ≤ q+1)
    rw [le_div_iff₀ hp1]
    nlinarith [mul_le_mul_of_nonneg_right hrec hp1.le, div_mul_cancel₀ (1:ℚ) hp1.ne']
  let V : ℚ := ∏ q ∈ T, (q:ℚ)/(q+1)
  have hprod : (1 - 1/Y)^T.card ≤ V := calc
    _ = ∏ _q ∈ T, (1 - 1/Y) := by simp
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => hz) fun _ h => hfactor h
  have hcost : (T.card:ℚ)*k ≤ 8*r := by exact_mod_cast (Nat.mul_comm k T.card ▸ hcard)
  have hkq : 0 < (k:ℚ) := by exact_mod_cast hk
  have hc : (T.card:ℚ)/Y ≤ 1/(4*k) := by
    rw [div_le_div_iff₀ (by linarith : 0 < Y) (by positivity)]
    dsimp [Y]; nlinarith
  have hv : 1 - 1/(4*(k:ℚ)) ≤ V := by
    simp only [← sub_eq_add_neg, mul_neg, ← div_eq_mul_one_div] at hbr
    linarith
  let U : ℚ := ∏ q ∈ T, (1+1/(q:ℚ))
  have hid : U*V = 1 := by
    dsimp [U,V]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro q hq
    have hqp : 0 < (q:ℚ) := by exact_mod_cast (show 0 < q by have := hlarge hq; omega)
    field_simp
  have hU : 0 ≤ U := Finset.prod_nonneg fun q _ => by positivity
  have hmul := mul_le_mul_of_nonneg_left hv hU
  rw [hid] at hmul
  change U ≤ _
  have h1k : 1 ≤ (k:ℚ) := by exact_mod_cast hk
  apply (le_div_iff₀ (show (0:ℚ) < 4*k-1 by linarith)).mpr
  have hz4 : 4*(k:ℚ) ≠ 0 := by positivity
  field_simp [hz4] at hmul ⊢
  linarith

/-- Every prime cofactor beyond the desk's cutoff has total contribution
    from its non-257 roots at most 68/67. -/
theorem desk_tail {r : ℕ} (hr : r.Prime) (hcut : 5653 < r) :
    (∏ q ∈ ((2^(8*r)+1).primeFactors.erase 257 : Finset ℕ), (1 + 1/(q:ℚ))) ≤ 68/67 := by
  have h := combined_abundancy (k := 17) hr (by omega) (by decide)
    (show 2^17 ≤ 32*r by norm_num1; omega)
  norm_num1 at h ⊢
  exact h

end PrimeCofactor
