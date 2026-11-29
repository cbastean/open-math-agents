import Mathlib

/-! Checked trial division for the Fermat number at level 24.

A possible divisor in the target residue classes has the form (3i+2)2^25+1.
For each block of 512 consecutive indices, take the product of their candidates.
Twenty-four modular squarings and one gcd certify that none divides the Fermat number.
-/
namespace F24Range

def residue (q : ℕ) : ℕ → ℕ
  | 0 => 2 % q
  | n+1 => let r := residue q n; (r*r) % q

theorem residue_spec (q n : ℕ) : residue q n = 2^(2^n) % q := by
  induction n with
  | zero => simp [residue]
  | succ n ih =>
    simp only [residue, ih, pow_succ (2 : ℕ) n, pow_mul, pow_two, Nat.mul_mod_mod,
      Nat.mod_mul_mod]

def candidate (j : ℕ) := (3*j+2)*2^25+1

def block (j : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => candidate (j+n) * block j n

theorem candidate_dvd_block {i j n : ℕ} (lo : j ≤ i) (hi : i < j+n) :
    candidate i ∣ block j n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge i (j+n) with hin | hin
    · exact dvd_mul_of_dvd_right (ih hin) _
    · have hi' : i = j+n := by omega
      exact hi'.symm ▸ dvd_mul_right _ _

def clearBlock (b : ℕ) := let v := block (512*b) 512; Nat.gcd (residue v 24 + 1) v == 1

theorem clearBlock_spec {i b : ℕ} (hb : clearBlock b = true)
    (lo : 512*b ≤ i) (hi : i < 512*b+512) :
    ¬candidate i ∣ 2^(2^24)+1 := by
  let q := candidate i
  let v := block (512*b) 512
  have hqv : q ∣ v := candidate_dvd_block lo hi
  have hc : Nat.gcd (residue v 24 + 1) v = 1 := of_decide_eq_true hb
  intro hF
  have hqR : q ∣ residue v 24 + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [residue_spec, Nat.add_mod, Nat.mod_mod_of_dvd _ hqv, ← Nat.add_mod]
    exact Nat.mod_eq_zero_of_dvd hF
  have h1 := Nat.dvd_gcd hqR hqv
  rw [hc] at h1
  have hsmall := Nat.le_of_dvd (by decide : 0<1) h1
  dsimp [q, candidate] at hsmall
  omega

def batches (b : ℕ) : ℕ → Bool
  | 0 => if 2731 ≤ b then true else clearBlock b
  | k+1 => batches b k && batches (b+2^k) k

theorem batches_spec {b k i : ℕ} (h : batches b k = true) (lo : 512*b ≤ i)
    (hi : i < 512*(b+2^k)) (cap : i < 2731*512) : ¬candidate i ∣ 2^(2^24)+1 := by
  induction k generalizing b with
  | zero =>
    have hb : ¬2731 ≤ b := by omega
    simp [batches, hb] at h
    apply clearBlock_spec h lo
    simp only [pow_zero] at hi
    omega
  | succ k ih =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    by_cases hlt : i < 512*(b+2^k)
    · exact ih hl lo hlt
    · apply ih hr (by omega)
      rw [pow_succ] at hi
      omega

private theorem join {b k : ℕ} (hl : batches b k = true) (hr : batches (b+2^k) k = true) :
    batches b (k+1) = true := Bool.and_eq_true_iff.mpr ⟨hl,hr⟩

private theorem beyond (b k : ℕ) (hb : 2731 ≤ b) : batches b k = true := by
  induction k generalizing b with
  | zero => simp [batches, hb]
  | succ k ih =>
    exact join (ih b hb) (ih (b+2^k) (hb.trans (Nat.le_add_right _ _)))

-- Each declaration independently checks 64 blocks, keeping kernel memory bounded.
private theorem block_0 : batches 0 6 = true := by decide +kernel
private theorem block_64 : batches 64 6 = true := by decide +kernel
private theorem block_128 : batches 128 6 = true := by decide +kernel
private theorem block_192 : batches 192 6 = true := by decide +kernel
private theorem block_256 : batches 256 6 = true := by decide +kernel
private theorem block_320 : batches 320 6 = true := by decide +kernel
private theorem block_384 : batches 384 6 = true := by decide +kernel
private theorem block_448 : batches 448 6 = true := by decide +kernel
private theorem block_512 : batches 512 6 = true := by decide +kernel
private theorem block_576 : batches 576 6 = true := by decide +kernel
private theorem block_640 : batches 640 6 = true := by decide +kernel
private theorem block_704 : batches 704 6 = true := by decide +kernel
private theorem block_768 : batches 768 6 = true := by decide +kernel
private theorem block_832 : batches 832 6 = true := by decide +kernel
private theorem block_896 : batches 896 6 = true := by decide +kernel
private theorem block_960 : batches 960 6 = true := by decide +kernel
private theorem block_1024 : batches 1024 6 = true := by decide +kernel
private theorem block_1088 : batches 1088 6 = true := by decide +kernel
private theorem block_1152 : batches 1152 6 = true := by decide +kernel
private theorem block_1216 : batches 1216 6 = true := by decide +kernel
private theorem block_1280 : batches 1280 6 = true := by decide +kernel
private theorem block_1344 : batches 1344 6 = true := by decide +kernel
private theorem block_1408 : batches 1408 6 = true := by decide +kernel
private theorem block_1472 : batches 1472 6 = true := by decide +kernel
private theorem block_1536 : batches 1536 6 = true := by decide +kernel
private theorem block_1600 : batches 1600 6 = true := by decide +kernel
private theorem block_1664 : batches 1664 6 = true := by decide +kernel
private theorem block_1728 : batches 1728 6 = true := by decide +kernel
private theorem block_1792 : batches 1792 6 = true := by decide +kernel
private theorem block_1856 : batches 1856 6 = true := by decide +kernel
private theorem block_1920 : batches 1920 6 = true := by decide +kernel
private theorem block_1984 : batches 1984 6 = true := by decide +kernel
private theorem block_2048 : batches 2048 6 = true := by decide +kernel
private theorem block_2112 : batches 2112 6 = true := by decide +kernel
private theorem block_2176 : batches 2176 6 = true := by decide +kernel
private theorem block_2240 : batches 2240 6 = true := by decide +kernel
private theorem block_2304 : batches 2304 6 = true := by decide +kernel
private theorem block_2368 : batches 2368 6 = true := by decide +kernel
private theorem block_2432 : batches 2432 6 = true := by decide +kernel
private theorem block_2496 : batches 2496 6 = true := by decide +kernel
private theorem block_2560 : batches 2560 6 = true := by decide +kernel
private theorem block_2624 : batches 2624 6 = true := by decide +kernel
private theorem block_2688 : batches 2688 6 = true := by decide +kernel

theorem checked : batches 0 12 = true :=
  (join
    (join
      (join
        (join
          (join (join block_0 block_64) (join block_128 block_192))
          (join (join block_256 block_320) (join block_384 block_448)))
        (join
          (join (join block_512 block_576) (join block_640 block_704))
          (join (join block_768 block_832) (join block_896 block_960))))
      (join
        (join
          (join (join block_1024 block_1088) (join block_1152 block_1216))
          (join (join block_1280 block_1344) (join block_1408 block_1472)))
        (join
          (join (join block_1536 block_1600) (join block_1664 block_1728))
          (join (join block_1792 block_1856) (join block_1920 block_1984)))))
    (join
      (join
        (join
          (join (join block_2048 block_2112) (join block_2176 block_2240))
          (join (join block_2304 block_2368) (join block_2432 block_2496)))
        (join
          (join (join block_2560 block_2624) (join block_2688 (beyond 2752 6 (by decide))))
          (beyond 2816 8 (by decide))))
      (beyond 3072 10 (by decide))))

/-- The order argument is the one from @DPS0340's merged reduction, PR #43665. -/
theorem stride {q k : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hdiv : q ∣ 2^(2^k)+1) :
    2^(k+1) ∣ q-1 := by
  let : Fact q.Prime := ⟨hq⟩
  have htwo : (2 : ZMod q) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)
  have hbase : (2 : ZMod q)^(2^k : ℕ) = -1 := by
    have h0 := (ZMod.natCast_eq_zero_iff (2^(2^k)+1) q).mpr hdiv
    push_cast at h0
    linear_combination h0
  have horder : orderOf (2 : ZMod q) ∣ 2^(k+1) := orderOf_dvd_of_pow_eq_one (by
    rw [pow_succ, pow_mul, hbase]
    norm_num)
  obtain ⟨j,hjle,hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp horder
  have hjeq : j = k+1 := by
    by_contra hn
    have hd : orderOf (2 : ZMod q) ∣ 2^k := hj ▸ pow_dvd_pow 2 (by omega)
    have h1 := hbase.symm.trans (orderOf_dvd_iff_pow_eq_one.mp hd)
    apply htwo
    linear_combination -h1
  rw [hjeq] at hj
  exact hj ▸ ZMod.orderOf_dvd_card_sub_one htwo

theorem parameterize {q t : ℕ} (hbig : 2 ≤ q) (h3 : 3 ∣ q+1)
    (ht : q-1 = 2^25*t) (hsmall : q < 2^47+1) :
    ∃ i, candidate i = q ∧ i < 2731*512 := by
  have hq : q = 33554432*t+1 := by
    change q-1 = 33554432*t at ht
    omega
  have hm := Nat.mod_eq_zero_of_dvd h3
  rw [hq, Nat.add_assoc, Nat.add_mod, Nat.mul_mod, Nat.mod_add_mod] at hm
  change (2*(t%3)+2)%3=0 at hm
  have ht2 : t % 3 = 2 := by
    clear hq hsmall ht h3 hbig
    omega
  have ht' := Nat.mod_add_div t 3
  rw [ht2] at ht'
  have htc : 3*(t/3)+2=t := (Nat.add_comm _ _).trans ht'
  clear hm ht2 ht' h3 hbig ht
  refine ⟨t/3, ?_, ?_⟩
  · unfold candidate
    rw [hq, htc, Nat.mul_comm t (2^25), show (2^25 : ℕ) = 33554432 by decide]
  · change q < 140737488355329 at hsmall
    clear htc
    omega

theorem fermat_prime_ge {q : ℕ} (hq : q.Prime) (h3 : 3 ∣ q+1)
    (hdiv : q ∣ 2^(2^24)+1) : 2^47+1 ≤ q := by
  by_contra! hsmall
  have hq2 : q ≠ 2 := by
    rintro rfl
    have hpow : 2 ∣ (2 : ℕ)^(2^24) := dvd_pow_self 2 (by positivity)
    exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_right hpow).mp hdiv)
  obtain ⟨t,ht⟩ := stride (k := 24) hq hq2 hdiv
  obtain ⟨i,heq,hcap⟩ := parameterize hq.two_le h3 ht hsmall
  have hx := batches_spec (i := i) checked (Nat.zero_le _)
    (hcap.trans_le (by decide : 2731*512 ≤ 512*(0+2^12))) hcap
  exact hx (heq ▸ hdiv)

end F24Range
