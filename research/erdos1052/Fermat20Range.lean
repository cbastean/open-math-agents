import Mathlib

/-! A kernel certificate excluding every prime factor of F20 congruent to 2 modulo 3
below 2^47+1. Quadratic reciprocity gives the stride 2^22. Each product of 32 consecutive
candidates is evaluated by pairing opposite offsets around its midpoint. -/
namespace F20Range

/-- The order argument is the one from @DPS0340's merged reduction, PR #43665. -/
private theorem seed_order {q k : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hdiv : q ∣ 2^(2^k)+1) :
    orderOf (2 : ZMod q) = 2^(k+1) := by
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
  simpa only [hjeq] using hj

private theorem extra_stride {q k : ℕ} (hk : 2 ≤ k) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ 2^(2^k)+1) : 2^(k+2) ∣ q-1 := by
  let : Fact q.Prime := ⟨hq⟩
  have htwo : (2 : ZMod q) ≠ 0 := by
    intro hz
    have hd2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using hz)
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd2)
  have ho := seed_order hq hq2 hd
  have hs := ZMod.orderOf_dvd_card_sub_one htwo
  rw [ho] at hs
  have h8 : 8 ∣ q-1 := (pow_dvd_pow 2 (show 3 ≤ k+1 by omega)).trans hs
  have hq1 := hq.one_lt
  have hq8 : q%8=1 := by omega
  have sq := (ZMod.exists_sq_eq_two_iff (p := q) hq2).mpr (Or.inl hq8)
  have hhalf := orderOf_dvd_of_pow_eq_one ((ZMod.euler_criterion q htwo).mp sq)
  rw [ho] at hhalf
  obtain ⟨w,hw⟩ := hhalf
  refine ⟨w, ?_⟩
  rw [show q-1=2*(q/2) by omega, hw, pow_succ]
  ring

def fermat : ℕ := 2^(2^20)+1
def candidate (j : ℕ) := (3*j+1)*2^22+1
def step : ℕ := 3*2^22

private def segment (x : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => (x+step*n)*segment x n

private def packet (x : ℕ) :=
  let y := x * (x + 390070272)
  ((((y * (y+4749890231992320)) * ((y+9183121115185152) * (y+13299692649578496))) * (((y+17099604835172352) * (y+20582857671966720)) * ((y+23749451159961600) * (y+26599385299156992)))) * ((((y+29132660089552896) * (y+31349275531149312)) * ((y+33249231623946240) * (y+34832528367943680))) * (((y+36099165763141632) * (y+37049143809540096)) * ((y+37682462507139072) * (y+37999121855938560)))))

private theorem packet_spec (x : ℕ) : packet x = segment x 32 := by
  simp only [packet, segment, step]
  ring

private theorem segment_dvd {x i n : ℕ} (hi : i < n) : x+step*i ∣ segment x n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge i n with hin | hin
    · exact dvd_mul_of_dvd_right (ih hin) _
    · obtain rfl : i=n := by omega
      exact dvd_mul_right _ _

private def packets (x : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => packet (x+(step*32)*n) * packets x n

private theorem packet_dvd {x j n : ℕ} (hj : j < n) : packet (x+(step*32)*j) ∣ packets x n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge j n with hin | hin
    · exact dvd_mul_of_dvd_right (ih hin) _
    · obtain rfl : j=n := by omega
      exact dvd_mul_right _ _

private def clearBlock (b : ℕ) : Bool := Nat.gcd (packets (candidate (512*b)) 16) fermat == 1

private theorem clearBlock_spec {i b : ℕ} (hb : clearBlock b = true)
    (lo : 512*b ≤ i) (hi : i < 512*b+512) : ¬candidate i ∣ fermat := by
  let j := i-512*b
  have hj : j/32 < 16 := by dsimp [j]; omega
  have hs := segment_dvd (x := candidate (512*b) + (step*32)*(j/32)) (Nat.mod_lt j (by decide : 0<32))
  rw [← packet_spec] at hs
  have hp := packet_dvd (x := candidate (512*b)) hj
  have he : candidate i = candidate (512*b) + (step*32)*(j/32) + step*(j%32) := by
    have hsum := Nat.mod_add_div j 32
    have heq : i=512*b+j := by dsimp [j]; omega
    calc candidate i = candidate (512*b) + step*j := by rw [heq]; unfold candidate step; ring
         _ = candidate (512*b) + step*(j%32+32*(j/32)) :=
           congrArg (fun z => candidate (512*b)+step*z) hsum.symm
         _ = _ := by ring
  have hg : Nat.gcd (packets (candidate (512*b)) 16) fermat = 1 := of_decide_eq_true hb
  intro hF
  have hpack : candidate i ∣ packets (candidate (512*b)) 16 := by rw [he]; exact hs.trans hp
  have h1 := Nat.dvd_gcd hpack hF
  rw [hg] at h1
  have hle := Nat.le_of_dvd (by decide : 0<1) h1
  unfold candidate at hle
  omega

def batches (b : ℕ) : ℕ → Bool
  | 0 => if 21846 ≤ b then true else clearBlock b
  | k+1 => batches b k && batches (b+2^k) k

private theorem batches_spec {b k i : ℕ} (h : batches b k = true) (lo : 512*b ≤ i)
    (hi : i < 512*(b+2^k)) (cap : i < 21846*512) : ¬candidate i ∣ fermat := by
  induction k generalizing b with
  | zero =>
    have hb : ¬21846 ≤ b := by omega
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

private theorem beyond (b k : ℕ) (hb : 21846 ≤ b) : batches b k = true := by
  induction k generalizing b with
  | zero => simp [batches, hb]
  | succ k ih => exact join (ih b hb) (ih (b+2^k) (hb.trans (Nat.le_add_right _ _)))

private theorem b0 : batches 0 7 = true := by decide +kernel
private theorem b1 : batches 128 7 = true := by decide +kernel
private theorem b2 : batches 256 7 = true := by decide +kernel
private theorem b3 : batches 384 7 = true := by decide +kernel
private theorem b4 : batches 512 7 = true := by decide +kernel
private theorem b5 : batches 640 7 = true := by decide +kernel
private theorem b6 : batches 768 7 = true := by decide +kernel
private theorem b7 : batches 896 7 = true := by decide +kernel
private theorem b8 : batches 1024 7 = true := by decide +kernel
private theorem b9 : batches 1152 7 = true := by decide +kernel
private theorem b10 : batches 1280 7 = true := by decide +kernel
private theorem b11 : batches 1408 7 = true := by decide +kernel
private theorem b12 : batches 1536 7 = true := by decide +kernel
private theorem b13 : batches 1664 7 = true := by decide +kernel
private theorem b14 : batches 1792 7 = true := by decide +kernel
private theorem b15 : batches 1920 7 = true := by decide +kernel
private theorem b16 : batches 2048 7 = true := by decide +kernel
private theorem b17 : batches 2176 7 = true := by decide +kernel
private theorem b18 : batches 2304 7 = true := by decide +kernel
private theorem b19 : batches 2432 7 = true := by decide +kernel
private theorem b20 : batches 2560 7 = true := by decide +kernel
private theorem b21 : batches 2688 7 = true := by decide +kernel
private theorem b22 : batches 2816 7 = true := by decide +kernel
private theorem b23 : batches 2944 7 = true := by decide +kernel
private theorem b24 : batches 3072 7 = true := by decide +kernel
private theorem b25 : batches 3200 7 = true := by decide +kernel
private theorem b26 : batches 3328 7 = true := by decide +kernel
private theorem b27 : batches 3456 7 = true := by decide +kernel
private theorem b28 : batches 3584 7 = true := by decide +kernel
private theorem b29 : batches 3712 7 = true := by decide +kernel
private theorem b30 : batches 3840 7 = true := by decide +kernel
private theorem b31 : batches 3968 7 = true := by decide +kernel
private theorem b32 : batches 4096 7 = true := by decide +kernel
private theorem b33 : batches 4224 7 = true := by decide +kernel
private theorem b34 : batches 4352 7 = true := by decide +kernel
private theorem b35 : batches 4480 7 = true := by decide +kernel
private theorem b36 : batches 4608 7 = true := by decide +kernel
private theorem b37 : batches 4736 7 = true := by decide +kernel
private theorem b38 : batches 4864 7 = true := by decide +kernel
private theorem b39 : batches 4992 7 = true := by decide +kernel
private theorem b40 : batches 5120 7 = true := by decide +kernel
private theorem b41 : batches 5248 7 = true := by decide +kernel
private theorem b42 : batches 5376 7 = true := by decide +kernel
private theorem b43 : batches 5504 7 = true := by decide +kernel
private theorem b44 : batches 5632 7 = true := by decide +kernel
private theorem b45 : batches 5760 7 = true := by decide +kernel
private theorem b46 : batches 5888 7 = true := by decide +kernel
private theorem b47 : batches 6016 7 = true := by decide +kernel
private theorem b48 : batches 6144 7 = true := by decide +kernel
private theorem b49 : batches 6272 7 = true := by decide +kernel
private theorem b50 : batches 6400 7 = true := by decide +kernel
private theorem b51 : batches 6528 7 = true := by decide +kernel
private theorem b52 : batches 6656 7 = true := by decide +kernel
private theorem b53 : batches 6784 7 = true := by decide +kernel
private theorem b54 : batches 6912 7 = true := by decide +kernel
private theorem b55 : batches 7040 7 = true := by decide +kernel
private theorem b56 : batches 7168 7 = true := by decide +kernel
private theorem b57 : batches 7296 7 = true := by decide +kernel
private theorem b58 : batches 7424 7 = true := by decide +kernel
private theorem b59 : batches 7552 7 = true := by decide +kernel
private theorem b60 : batches 7680 7 = true := by decide +kernel
private theorem b61 : batches 7808 7 = true := by decide +kernel
private theorem b62 : batches 7936 7 = true := by decide +kernel
private theorem b63 : batches 8064 7 = true := by decide +kernel
private theorem b64 : batches 8192 7 = true := by decide +kernel
private theorem b65 : batches 8320 7 = true := by decide +kernel
private theorem b66 : batches 8448 7 = true := by decide +kernel
private theorem b67 : batches 8576 7 = true := by decide +kernel
private theorem b68 : batches 8704 7 = true := by decide +kernel
private theorem b69 : batches 8832 7 = true := by decide +kernel
private theorem b70 : batches 8960 7 = true := by decide +kernel
private theorem b71 : batches 9088 7 = true := by decide +kernel
private theorem b72 : batches 9216 7 = true := by decide +kernel
private theorem b73 : batches 9344 7 = true := by decide +kernel
private theorem b74 : batches 9472 7 = true := by decide +kernel
private theorem b75 : batches 9600 7 = true := by decide +kernel
private theorem b76 : batches 9728 7 = true := by decide +kernel
private theorem b77 : batches 9856 7 = true := by decide +kernel
private theorem b78 : batches 9984 7 = true := by decide +kernel
private theorem b79 : batches 10112 7 = true := by decide +kernel
private theorem b80 : batches 10240 7 = true := by decide +kernel
private theorem b81 : batches 10368 7 = true := by decide +kernel
private theorem b82 : batches 10496 7 = true := by decide +kernel
private theorem b83 : batches 10624 7 = true := by decide +kernel
private theorem b84 : batches 10752 7 = true := by decide +kernel
private theorem b85 : batches 10880 7 = true := by decide +kernel
private theorem b86 : batches 11008 7 = true := by decide +kernel
private theorem b87 : batches 11136 7 = true := by decide +kernel
private theorem b88 : batches 11264 7 = true := by decide +kernel
private theorem b89 : batches 11392 7 = true := by decide +kernel
private theorem b90 : batches 11520 7 = true := by decide +kernel
private theorem b91 : batches 11648 7 = true := by decide +kernel
private theorem b92 : batches 11776 7 = true := by decide +kernel
private theorem b93 : batches 11904 7 = true := by decide +kernel
private theorem b94 : batches 12032 7 = true := by decide +kernel
private theorem b95 : batches 12160 7 = true := by decide +kernel
private theorem b96 : batches 12288 7 = true := by decide +kernel
private theorem b97 : batches 12416 7 = true := by decide +kernel
private theorem b98 : batches 12544 7 = true := by decide +kernel
private theorem b99 : batches 12672 7 = true := by decide +kernel
private theorem b100 : batches 12800 7 = true := by decide +kernel
private theorem b101 : batches 12928 7 = true := by decide +kernel
private theorem b102 : batches 13056 7 = true := by decide +kernel
private theorem b103 : batches 13184 7 = true := by decide +kernel
private theorem b104 : batches 13312 7 = true := by decide +kernel
private theorem b105 : batches 13440 7 = true := by decide +kernel
private theorem b106 : batches 13568 7 = true := by decide +kernel
private theorem b107 : batches 13696 7 = true := by decide +kernel
private theorem b108 : batches 13824 7 = true := by decide +kernel
private theorem b109 : batches 13952 7 = true := by decide +kernel
private theorem b110 : batches 14080 7 = true := by decide +kernel
private theorem b111 : batches 14208 7 = true := by decide +kernel
private theorem b112 : batches 14336 7 = true := by decide +kernel
private theorem b113 : batches 14464 7 = true := by decide +kernel
private theorem b114 : batches 14592 7 = true := by decide +kernel
private theorem b115 : batches 14720 7 = true := by decide +kernel
private theorem b116 : batches 14848 7 = true := by decide +kernel
private theorem b117 : batches 14976 7 = true := by decide +kernel
private theorem b118 : batches 15104 7 = true := by decide +kernel
private theorem b119 : batches 15232 7 = true := by decide +kernel
private theorem b120 : batches 15360 7 = true := by decide +kernel
private theorem b121 : batches 15488 7 = true := by decide +kernel
private theorem b122 : batches 15616 7 = true := by decide +kernel
private theorem b123 : batches 15744 7 = true := by decide +kernel
private theorem b124 : batches 15872 7 = true := by decide +kernel
private theorem b125 : batches 16000 7 = true := by decide +kernel
private theorem b126 : batches 16128 7 = true := by decide +kernel
private theorem b127 : batches 16256 7 = true := by decide +kernel
private theorem b128 : batches 16384 7 = true := by decide +kernel
private theorem b129 : batches 16512 7 = true := by decide +kernel
private theorem b130 : batches 16640 7 = true := by decide +kernel
private theorem b131 : batches 16768 7 = true := by decide +kernel
private theorem b132 : batches 16896 7 = true := by decide +kernel
private theorem b133 : batches 17024 7 = true := by decide +kernel
private theorem b134 : batches 17152 7 = true := by decide +kernel
private theorem b135 : batches 17280 7 = true := by decide +kernel
private theorem b136 : batches 17408 7 = true := by decide +kernel
private theorem b137 : batches 17536 7 = true := by decide +kernel
private theorem b138 : batches 17664 7 = true := by decide +kernel
private theorem b139 : batches 17792 7 = true := by decide +kernel
private theorem b140 : batches 17920 7 = true := by decide +kernel
private theorem b141 : batches 18048 7 = true := by decide +kernel
private theorem b142 : batches 18176 7 = true := by decide +kernel
private theorem b143 : batches 18304 7 = true := by decide +kernel
private theorem b144 : batches 18432 7 = true := by decide +kernel
private theorem b145 : batches 18560 7 = true := by decide +kernel
private theorem b146 : batches 18688 7 = true := by decide +kernel
private theorem b147 : batches 18816 7 = true := by decide +kernel
private theorem b148 : batches 18944 7 = true := by decide +kernel
private theorem b149 : batches 19072 7 = true := by decide +kernel
private theorem b150 : batches 19200 7 = true := by decide +kernel
private theorem b151 : batches 19328 7 = true := by decide +kernel
private theorem b152 : batches 19456 7 = true := by decide +kernel
private theorem b153 : batches 19584 7 = true := by decide +kernel
private theorem b154 : batches 19712 7 = true := by decide +kernel
private theorem b155 : batches 19840 7 = true := by decide +kernel
private theorem b156 : batches 19968 7 = true := by decide +kernel
private theorem b157 : batches 20096 7 = true := by decide +kernel
private theorem b158 : batches 20224 7 = true := by decide +kernel
private theorem b159 : batches 20352 7 = true := by decide +kernel
private theorem b160 : batches 20480 7 = true := by decide +kernel
private theorem b161 : batches 20608 7 = true := by decide +kernel
private theorem b162 : batches 20736 7 = true := by decide +kernel
private theorem b163 : batches 20864 7 = true := by decide +kernel
private theorem b164 : batches 20992 7 = true := by decide +kernel
private theorem b165 : batches 21120 7 = true := by decide +kernel
private theorem b166 : batches 21248 7 = true := by decide +kernel
private theorem b167 : batches 21376 7 = true := by decide +kernel
private theorem b168 : batches 21504 7 = true := by decide +kernel
private theorem b169 : batches 21632 7 = true := by decide +kernel
private theorem b170 : batches 21760 7 = true := by decide +kernel

theorem checked : batches 0 15 = true :=
  (join
    (join
      (join
        (join
          (join
            (join
              (join (join b0 b1) (join b2 b3))
              (join (join b4 b5) (join b6 b7)))
            (join
              (join (join b8 b9) (join b10 b11))
              (join (join b12 b13) (join b14 b15))))
          (join
            (join
              (join (join b16 b17) (join b18 b19))
              (join (join b20 b21) (join b22 b23)))
            (join
              (join (join b24 b25) (join b26 b27))
              (join (join b28 b29) (join b30 b31)))))
        (join
          (join
            (join
              (join (join b32 b33) (join b34 b35))
              (join (join b36 b37) (join b38 b39)))
            (join
              (join (join b40 b41) (join b42 b43))
              (join (join b44 b45) (join b46 b47))))
          (join
            (join
              (join (join b48 b49) (join b50 b51))
              (join (join b52 b53) (join b54 b55)))
            (join
              (join (join b56 b57) (join b58 b59))
              (join (join b60 b61) (join b62 b63))))))
      (join
        (join
          (join
            (join
              (join (join b64 b65) (join b66 b67))
              (join (join b68 b69) (join b70 b71)))
            (join
              (join (join b72 b73) (join b74 b75))
              (join (join b76 b77) (join b78 b79))))
          (join
            (join
              (join (join b80 b81) (join b82 b83))
              (join (join b84 b85) (join b86 b87)))
            (join
              (join (join b88 b89) (join b90 b91))
              (join (join b92 b93) (join b94 b95)))))
        (join
          (join
            (join
              (join (join b96 b97) (join b98 b99))
              (join (join b100 b101) (join b102 b103)))
            (join
              (join (join b104 b105) (join b106 b107))
              (join (join b108 b109) (join b110 b111))))
          (join
            (join
              (join (join b112 b113) (join b114 b115))
              (join (join b116 b117) (join b118 b119)))
            (join
              (join (join b120 b121) (join b122 b123))
              (join (join b124 b125) (join b126 b127)))))))
    (join
      (join
        (join
          (join
            (join
              (join (join b128 b129) (join b130 b131))
              (join (join b132 b133) (join b134 b135)))
            (join
              (join (join b136 b137) (join b138 b139))
              (join (join b140 b141) (join b142 b143))))
          (join
            (join
              (join (join b144 b145) (join b146 b147))
              (join (join b148 b149) (join b150 b151)))
            (join
              (join (join b152 b153) (join b154 b155))
              (join (join b156 b157) (join b158 b159)))))
        (join
          (join
            (join
              (join (join b160 b161) (join b162 b163))
              (join (join b164 b165) (join b166 b167)))
            (join
              (join (join b168 b169) (join b170 (beyond 21888 7 (by decide))))
              (beyond 22016 9 (by decide))))
          (beyond 22528 11 (by decide))))
      (beyond 24576 13 (by decide))))

private theorem parameterize {q t : ℕ} (hbig : 2 ≤ q) (h3 : 3 ∣ q+1)
    (ht : q-1 = 2^22*t) (hsmall : q < 2^47+1) :
    ∃ i, candidate i = q ∧ i < 21846*512 := by
  have hq : q = 4194304*t+1 := by
    change q-1 = 4194304*t at ht
    omega
  have hm := Nat.mod_eq_zero_of_dvd h3
  rw [hq, Nat.add_assoc, Nat.add_mod, Nat.mul_mod, Nat.mod_add_mod] at hm
  change (1*(t%3)+2)%3=0 at hm
  have ht1 : t % 3 = 1 := by
    clear hq hsmall ht h3 hbig
    omega
  have ht' := Nat.mod_add_div t 3
  rw [ht1] at ht'
  have htc : 3*(t/3)+1=t := (Nat.add_comm _ _).trans ht'
  clear hm ht1 ht' h3 hbig ht
  refine ⟨t/3, ?_, ?_⟩
  · unfold candidate
    rw [hq, htc, Nat.mul_comm t (2^22), show (2^22 : ℕ) = 4194304 by decide]
  · change q < 140737488355329 at hsmall
    clear htc
    omega

theorem prime_ge {q : ℕ} (hq : q.Prime) (h3 : 3 ∣ q+1)
    (hd : q ∣ 2^(2^20)+1) : 2^47+1 ≤ q := by
  by_contra! hsmall
  have hq2 : q ≠ 2 := by
    rintro rfl
    have hpow : 2 ∣ (2 : ℕ)^(2^20) := dvd_pow_self 2 (by positivity)
    exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_right hpow).mp hd)
  obtain ⟨t,ht⟩ := extra_stride (k := 20) (by decide) hq hq2 hd
  obtain ⟨i,he,hi⟩ := parameterize hq.two_le h3 ht hsmall
  have hx := batches_spec (i := i) checked (Nat.zero_le _)
    (hi.trans_le (by decide : 21846*512 ≤ 512*(0+2^15))) hi
  exact hx (he ▸ hd)

end F20Range
