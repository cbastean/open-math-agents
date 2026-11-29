import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R2

/-! Exact prime-power cofactor and factorial–primorial progression tests for Erdős 396. -/

-- Credit: @cbastean

/- Stripping the full prime power from an offset in Erdős 396. -/
namespace Cofactor396
open Nat Finset

theorem carries {n p : ℕ} (hp : p.Prime) :
    ((Ico 1 (2*n+1)).filter fun j => p^j ≤ 2*(n%p^j)).card =
      n.centralBinom.factorization p := by
  rw [Nat.centralBinom, Nat.factorization_choose hp (by omega) (Nat.lt_succ_of_le (Nat.log_le_self _ _))]
  simp only [two_mul,Nat.add_sub_cancel_left]

theorem factorial_balance (p n : ℕ) :
    n.centralBinom.factorization p + 2*n.factorial.factorization p = (2*n).factorial.factorization p := by
  have h := congrArg (fun x : ℕ => x.factorization p) (Nat.add_choose_mul_factorial_mul_factorial n n)
  have hc : (n+n).choose n ≠ 0 := (Nat.choose_pos (by omega)).ne'
  simpa only [Nat.centralBinom,two_mul,Nat.factorization_mul (Nat.mul_ne_zero hc (Nat.factorial_ne_zero _))
    (Nat.factorial_ne_zero _),Nat.factorization_mul hc (Nat.factorial_ne_zero _),
    Finsupp.add_apply,add_assoc] using h

theorem factorial_low {p : ℕ} (hp : p.Prime) (m i : ℕ) (lo : i<p) :
    (p*m+i).factorial.factorization p = m.factorial.factorization p + m := by
  induction i with
  | zero => simpa using (Nat.factorization_factorial_mul (n:=m) hp)
  | succ i ih =>
    rw [Nat.add_succ,Nat.factorial_succ,Nat.factorization_mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _),
        Finsupp.add_apply,ih (by omega)]
    have nd : ¬p ∣ p*m+(i+1) := by
      intro h
      exact (Nat.not_dvd_of_pos_of_lt (by omega) lo) ((Nat.dvd_add_right (dvd_mul_right p m)).mp h)
    change (p*m+(i+1)).factorization p + _ = _
    rw [Nat.factorization_eq_zero_of_not_dvd nd,zero_add]

theorem one_digit {p : ℕ} (hp : p.Prime) (m i : ℕ) (hi : i<p) :
    (p*m+i).centralBinom.factorization p = m.centralBinom.factorization p +
      (if p≤2*i then 1+(2*m+1).factorization p else 0) := by
  have block := factorial_balance p (p*m+i)
  have base := factorial_balance p m
  rw [factorial_low hp m i hi] at block
  by_cases carry : p≤2*i
  · rw [if_pos carry]
    have rel : 2*(p*m+i) = p*(2*m+1)+(2*i-p) := by
      rw [Nat.mul_add,Nat.mul_add]
      have hs := Nat.sub_add_cancel carry
      nlinarith
    rw [rel,factorial_low hp (2*m+1) (2*i-p) (by omega),Nat.factorial_succ,
      Nat.factorization_mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _),Finsupp.add_apply] at block
    simp only [Nat.succ_eq_add_one] at block
    omega
  · rw [if_neg carry,add_zero]
    rw [show 2*(p*m+i)=p*(2*m)+2*i by ring,factorial_low hp (2*m) (2*i) (by omega)] at block
    omega

theorem scale {p : ℕ} (hp : p.Prime) (e m : ℕ) :
    (p^e*m).centralBinom.factorization p=m.centralBinom.factorization p := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ',mul_assoc]
    simpa [hp.ne_zero,ih] using one_digit hp (p^e*m) 0 hp.pos

theorem strip {p : ℕ} (hp : p.Prime) (s m i : ℕ) (hi : i<p) :
    (p^(s+1)*m+i).centralBinom.factorization p = m.centralBinom.factorization p +
      (if p≤2*i then 1+(if s=0 then (2*m+1).factorization p else 0) else 0) := by
  rw [pow_succ',mul_assoc,one_digit hp _ _ hi,scale hp]
  cases s with
  | zero => simp
  | succ s =>
    have hd : p ∣ 2*(p^(s+1)*m) := (dvd_pow_self p (Nat.succ_ne_zero s)).trans
      ((dvd_mul_right (p^(s+1)) m).trans (dvd_mul_left _ 2))
    have nz : ¬p ∣ 2*(p^(s+1)*m)+1 := fun h => hp.not_dvd_one ((Nat.dvd_add_right hd).mp h)
    simp [Nat.factorization_eq_zero_of_not_dvd nz]

end Cofactor396

/- Exact divisibility test on the cofactor, including the one-digit carry at the shifted endpoint. -/
namespace Cofactor396
open Nat Finset

theorem criterion {p n i : ℕ} (hp : p.Prime) (ip : i<p) (inn : i<n) (pd : p∣n-i) :
    let e := padicValNat p (n-i)
    let m := (n-i)/p^e
    e ≤ ((Ico 1 (2*n+1)).filter fun j => p^j ≤ 2*(n%p^j)).card ↔
      p^(e - (if p≤2*i then 1 else 0)) ∣ m.centralBinom := by
  dsimp only
  rw [carries hp,hp.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne']
  let e := padicValNat p (n-i)
  let m := (n-i)/p^e
  have nz : n-i≠0 := by omega
  have ep : 0<e := by
    dsimp [e]
    rw [← Nat.factorization_def _ hp]
    exact hp.factorization_pos_of_dvd nz pd
  have de : p^e ∣ n-i := by
    dsimp [e]; rw [←Nat.factorization_def _ hp]; exact Nat.ordProj_dvd _ _
  have hnm : n=p^e*m+i := by
    have eq : p^e*m=n-i := Nat.mul_div_cancel' de
    omega
  change e ≤ n.centralBinom.factorization p ↔ e-(if p≤2*i then 1 else 0) ≤ m.centralBinom.factorization p
  cases h : e with
  | zero => omega
  | succ s =>
    rw [h] at hnm
    rw [hnm,strip hp s m i ip]
    by_cases hit : p≤2*i <;> simp only [hit,if_true,if_false,add_zero,Nat.sub_zero]
    · cases s <;> simp
      omega

theorem magnitude {p n i : ℕ} (hp : p.Prime) (ip : 2*i<p) (inn : i<n) (pd : p∣n-i)
    (works : padicValNat p (n-i) ≤ ((Ico 1 (2*n+1)).filter fun j => p^j ≤ 2*(n%p^j)).card) :
    p^(2*padicValNat p (n-i)) ≤ 2*(n-i) := by
  let e := padicValNat p (n-i)
  let m := (n-i)/p^e
  have dv := (criterion hp (by omega : i<p) inn pd).mp works
  simp only [if_neg (Nat.not_le_of_gt ip),Nat.sub_zero] at dv
  change p^e ∣ m.centralBinom at dv
  have de : p^e ∣ n-i := by
    dsimp [e]; rw [←Nat.factorization_def _ hp]; exact Nat.ordProj_dvd _ _
  have eq : p^e*m=n-i := Nat.mul_div_cancel' de
  have mp : 0 < m := Nat.pos_of_ne_zero fun h => by simp [h] at eq; omega
  have le := (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mp dv
  have pow_le := Nat.pow_le_pow_right hp.pos le
  have bound := Nat.pow_factorization_choose_le (n:=2*m) (k:=m) (p:=p) (by positivity)
  change p^m.centralBinom.factorization p ≤ 2*m at bound
  have h := Nat.mul_le_mul_left (p^e) (pow_le.trans bound)
  calc
    p^(2*e) = p^e*p^e := by rw [two_mul,pow_add]
    _ ≤ p^e*(2*m) := h
    _ = 2*(n-i) := by rw [←eq]; ring

end Cofactor396

/- Simultaneous removal of an arbitrary finite initial set of primes on a factorial–primorial progression. -/
namespace Cofactor396
open Nat Finset

private theorem offset {n k B p i : ℕ} (hkn : k<n) (hi : i≤k) (hp : p.Prime) (hb : p≤B)
    (ap : (k+1).factorial * primorial B ∣ n+1) :
    (n-i).factorization p = (i+1).factorization p := by
  obtain ⟨a,ha⟩ := Nat.dvd_factorial (by omega : 0 < i+1) (by omega : i+1≤k+1)
  obtain ⟨b,hb'⟩ := ap
  let u := a * primorial B * b
  have eq : n+1=(i+1)*u := by rw [hb',ha]; dsimp [u]; ring
  have up : 0 < u := Nat.pos_of_ne_zero fun h => by simp [h] at eq
  obtain ⟨v,hv⟩ := Nat.exists_eq_succ_of_ne_zero up.ne'
  rw [hv,Nat.mul_succ] at eq
  have ne : n-i=(i+1)*v := by omega
  have vn : v≠0 := by rintro rfl; simp at eq; omega
  have du : p∣u := (hp.dvd_primorial_iff.mpr hb).trans ((dvd_mul_left (primorial B) a).trans
    (dvd_mul_right (a*primorial B) b))
  have nv : ¬p∣v := by
    intro dd
    rw [hv] at du
    exact hp.not_dvd_one ((Nat.dvd_add_right dd).mp du)
  rw [ne,Nat.factorization_mul (Nat.succ_ne_zero _) vn,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd nv,add_zero]

theorem progression {n k B p : ℕ} (hkn : k<n) (hp : p.Prime) (hb : p≤B)
    (ap : (k+1).factorial * primorial B ∣ n+1) :
    (∑ i ∈ range (k+1), padicValNat p (n-i)) = (k+1).factorial.factorization p ∧
    (k+1).factorial.factorization p + 1 ≤
      ((Ico 1 (2*n+1)).filter fun j => p^j ≤ 2*(n%p^j)).card := by
  constructor
  · calc
      _ = ∑ i ∈ range (k+1), (i+1).factorization p := by
        refine sum_congr rfl fun i im => ?_
        rw [←Nat.factorization_def _ hp,offset hkn (by simpa only [mem_range,Nat.lt_succ_iff] using im) hp hb ap]
      _ = _ := by
        rw [Nat.factorial_eq_prod_range_add_one,Nat.factorization_prod_apply (fun i _ => Nat.succ_ne_zero i)]
  · have dvd : (k+1).factorial*primorial B ∣ n.centralBinom := ap.trans (Nat.succ_dvd_centralBinom n)
    have val := Nat.factorization_le_factorization_of_dvd_right (a:=p) dvd
      (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (primorial_ne_zero B)) (Nat.centralBinom_pos n).ne'
    rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (primorial_ne_zero B),Finsupp.add_apply] at val
    have vp := hp.factorization_pos_of_dvd (primorial_ne_zero B) (hp.dvd_primorial_iff.mpr hb)
    rw [carries hp]
    omega

theorem progression_test {k B n : ℕ} (kn : k<n) (cut : 2*k≤B)
    (ap : (k+1).factorial * primorial B ∣ n+1) :
    ((∀ p : ℕ, p.Prime → p ≤ k → ∑ i ∈ range (k+1), padicValNat p (n-i) ≤
        ((Ico 1 (2*n+1)).filter fun j => p^j ≤ 2*(n%p^j)).card) ∧
     (∀ p : ℕ, p.Prime → k<p → ∀ i ≤ k, p∣n-i → padicValNat p (n-i) ≤
        ((Ico 1 (2*n+1)).filter fun j => p^j ≤ 2*(n%p^j)).card)) ↔
    ∀ p : ℕ, p.Prime → B<p → ∀ i ≤ k, p∣n-i →
      let power := p^padicValNat p (n-i)
      power ∣ ((n-i)/power).centralBinom := by
  constructor
  · intro h p hp bp i ik pd
    have ip : 2*i < p := by omega
    simpa only [if_neg (Nat.not_le_of_gt ip),Nat.sub_zero] using
      (criterion hp (by omega) (by omega) pd).mp (h.2 p hp (by omega) i ik pd)
  · intro h
    constructor
    · intro p hp pk
      obtain ⟨eq,margin⟩ := progression kn hp (by omega : p≤B) ap
      omega
    · intro p hp kp i ik pd
      by_cases pb : B<p
      · have ip : 2*i<p := by omega
        apply (criterion hp (by omega) (by omega) pd).mpr
        simpa only [if_neg (Nat.not_le_of_gt ip),Nat.sub_zero] using h p hp pb i ik pd
      · obtain ⟨eq,margin⟩ := progression kn hp (by omega : p≤B) ap
        have mem : i∈range (k+1) := mem_range.mpr (by omega)
        have sub := single_le_sum (f:=fun j => padicValNat p (n-j)) (fun j _ => Nat.zero_le _) mem
        omega

end Cofactor396

namespace Cofactor396
open Nat

/-- A simultaneous large-prime cofactor witness on this progression suffices for the assigned step. -/
theorem sufficient
    (exists_witness : ∀ k : ℕ, 17 ≤ k → ∃ B n : ℕ, 2*k ≤ B ∧ k<n ∧
      (k+1).factorial*primorial B ∣ n+1 ∧
      ∀ p : ℕ, p.Prime → B<p → ∀ i ≤ k, p∣n-i →
        let power := p^padicValNat p (n-i)
        power ∣ ((n-i)/power).centralBinom) : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R2.H4 := by
  intro _ _ _ _ _ k hk
  obtain ⟨B,n,cut,kn,ap,h⟩ := exists_witness k hk
  exact ⟨n,kn,(progression_test kn cut ap).mpr h⟩

end Cofactor396
#print axioms Cofactor396.strip
#print axioms Cofactor396.criterion
#print axioms Cofactor396.magnitude
#print axioms Cofactor396.progression_test
#print axioms Cofactor396.sufficient
