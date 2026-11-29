import Albert142

/-!
# Fixed-window obstruction for the Erdős 142 minimizing-core bound

The explicit two-run family satisfies strict cubic flatness and all the numerical
ambient hypotheses of the reduction. Every interval of a prescribed fixed
length sees at most one point, yet all minimizing cores are asymptotically too
small. The proof uses the positive-fraction three-progression-free subset lemma
from Albert's argument on open-math-agents PR #51046, formalized in Albert142,
and Mathlib's quantitative formulation of Roth's theorem.
-/

/- Fixed-window obstructions to bounding the size of the minimizing core.
Roth's theorem and the minimizing-core result imply that the core of any
positive-density example has vanishing relative size. -/

namespace CoreGrowthBarrier
open Finset Filter AlbertBranches142

theorem small_core (C : ℕ) : ∀ᶠ N : ℕ in atTop,
    ∀ A S : Finset ℕ, A ⊆ Icc 1 N → S ⊆ A → S.Nonempty → minimizing N A S → C*S.card<N := by
  let D := 4*(C+1)*1166
  have dp : 0<D := by dsimp [D]; positivity
  have rr := (Asymptotics.isLittleO_iff.mp rothNumberNat_isLittleO_id)
    (show (0:ℝ) < 1/(D:ℝ) by positivity)
  simp only [Real.norm_natCast] at rr
  obtain ⟨cut,hcut⟩ := eventually_atTop.mp rr
  filter_upwards [eventually_ge_atTop (max 1 cut)] with N hN
  intro A S hA hS hne hopt
  obtain ⟨U,hU,hfree,hcard⟩ := Albert142.free_fraction hA hS hne hopt
  have hroth : U.card ≤ rothNumberNat (N+1) :=
    hfree.le_addRothNumber (fun x hx => mem_range.mpr (by have := (mem_Icc.mp (hA (hS (hU hx)))).2; omega))
  have hh := hcut (N+1) (by omega)
  have hreal : (D:ℝ)*rothNumberNat (N+1) ≤ ((N+1:ℕ):ℝ) := by
    have h' := mul_le_mul_of_nonneg_left hh (by positivity : 0≤(D:ℝ))
    field_simp [show (D:ℝ)≠0 by positivity] at h' ⊢
    nlinarith
  have hnat : D*rothNumberNat (N+1) ≤ N+1 := by exact_mod_cast hreal
  have htotal : 4*(C+1)*S.card ≤ N+1 := by
    calc 4*(C+1)*S.card ≤ 4*(C+1)*(1166*rothNumberNat (N+1)) :=
           Nat.mul_le_mul_left _ (hcard.trans (Nat.mul_le_mul_left _ hroth))
      _ = D*rothNumberNat (N+1) := by dsimp [D]; ring
      _ ≤ N+1 := hnat
  have := card_pos.mpr hne
  nlinarith

/-- Any fixed positive density eventually defeats the desired core-size
estimate without a global four-term exclusion. -/
theorem dense_core_barrier (q K : ℕ) : ∀ᶠ N : ℕ in atTop,
    ∀ A S : Finset ℕ, A ⊆ Icc 1 N → N≤q*A.card → S ⊆ A → S.Nonempty → minimizing N A S →
      K*N*S.card^2 < A.card^3 := by
  filter_upwards [small_core ((K+1)*q^2),eventually_ge_atTop 1] with N hcut hN
  intro A S hA dense sub ne opt
  have hq : 0<q := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at dense; omega
  have hs := card_pos.mpr ne
  have hsa := card_le_card sub
  have hh := (hcut A S hA sub ne opt).trans_le dense
  have hb : (K+1)*q*S.card < A.card := by
    apply Nat.lt_of_mul_lt_mul_left (a:=q)
    calc q*((K+1)*q*S.card) = ((K+1)*q^2)*S.card := by ring
      _ < _ := hh
  have hsmall : K*q*S.card < A.card := by nlinarith only [hb,Nat.zero_le (q*S.card)]
  calc K*N*S.card^2 ≤ K*(q*A.card)*S.card^2 :=
         Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ dense)
    _ = (K*q*S.card)*(A.card*S.card) := by ring
    _ < A.card*(A.card*S.card) := Nat.mul_lt_mul_of_pos_right hsmall (Nat.mul_pos (hs.trans_le hsa) hs)
    _ ≤ A.card^3 := (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsa)).trans_eq (by ring)

end CoreGrowthBarrier

/- A long progression of gap `q` followed by one of gap `q+1` is locally
singleton on any prescribed fixed scale, has a large mixed sumset, and is
strictly flat for the cubic interval-density functional. -/

namespace CoreGrowthBarrier
open Finset

def pos (q m i : ℕ) := 1+q*i+(i-m)
def runs (q m : ℕ) := (range (2*m+1)).image (pos q m)
def len (q m : ℕ) := pos q m (2*m)

private theorem gap {i j : ℕ} (q m : ℕ) (h : i≤j) :
    pos q m i + q*(j-i) ≤ pos q m j ∧ pos q m j ≤ pos q m i + (q+1)*(j-i) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [pos,Nat.add_sub_cancel_left,Nat.mul_add,Nat.add_mul,one_mul]
  omega

private theorem inj (q m : ℕ) (hq : 0<q) : Function.Injective (pos q m) := by
  apply StrictMono.injective
  intro i j h
  have := (gap q m h.le).1
  have := Nat.mul_pos hq (Nat.sub_pos_of_lt h)
  omega

theorem runs_card {q m : ℕ} (hq : 0<q) : (runs q m).card=2*m+1 := by
  rw [runs,card_image_of_injective _ (inj q m hq),card_range]

theorem runs_interval (q m : ℕ) : runs q m ⊆ Icc 1 (len q m) := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have h := (gap q m (show i≤2*m from by have := mem_range.mp hi; omega)).1
  exact mem_Icc.mpr ⟨by dsimp [pos]; omega,by dsimp [len]; omega⟩

private theorem len_eq (q m : ℕ) : len q m = (2*q+1)*m+1 := by
  unfold len pos
  rw [show 2*m-m=m by omega]
  ring

private theorem span {q m t M : ℕ} (hq : 0<q)
    (ne : (runs q m ∩ Icc (t+1) (t+M)).Nonempty) :
    let k := (runs q m ∩ Icc (t+1) (t+M)).card
    q*(k-1)+1 ≤ M ∧ len q m ≤ M+(q+1)*(2*m+1-k) := by
  let I := Icc (t+1) (t+M)
  let E := (range (2*m+1)).filter (fun i => pos q m i ∈ I)
  have decomp : runs q m ∩ I = E.image (pos q m) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hm,hI⟩ := mem_inter.mp hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hI⟩,rfl⟩
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
  have card : (runs q m ∩ I).card = E.card := by
    rw [decomp,card_image_of_injective _ (inj q m hq)]
  have nE : E.Nonempty := by
    obtain ⟨x,hx⟩ := ne
    change x ∈ runs q m ∩ I at hx
    rw [decomp] at hx
    obtain ⟨i,hi,_⟩ := mem_image.mp hx
    exact ⟨i,hi⟩
  let i := E.min' nE
  let j := E.max' nE
  have hi := E.min'_mem nE
  have hj := E.max'_mem nE
  have ij : i≤j := E.min'_le _ hj
  have jr : j≤2*m := by have := mem_range.mp (mem_filter.mp hj).1; dsimp [j]; omega
  have inside : E ⊆ Icc i j := fun x hx => mem_Icc.mpr ⟨E.min'_le _ hx,E.le_max' _ hx⟩
  have kc := card_le_card inside
  rw [Nat.card_Icc] at kc
  have il : t+1≤pos q m i := (mem_Icc.mp (mem_filter.mp hi).2).1
  have ju : pos q m j≤t+M := (mem_Icc.mp (mem_filter.mp hj).2).2
  have low := (gap q m ij).1
  have high1 := (gap q m (Nat.zero_le i)).2
  have high2 := (gap q m jr).2
  change q*((runs q m ∩ I).card-1)+1 ≤ M ∧ len q m ≤ M+(q+1)*(2*m+1-(runs q m ∩ I).card)
  rw [card]
  constructor
  · have := Nat.mul_le_mul_left q (show E.card-1≤j-i by omega)
    omega
  · have p0 : pos q m 0=1 := by simp [pos]
    rw [p0,Nat.sub_zero] at high1
    have hsum := Nat.mul_le_mul_left (q+1) (show i+(2*m-j) ≤ 2*m+1-E.card by omega)
    rw [Nat.mul_add] at hsum
    dsimp [len]
    omega

private theorem flat_arith {q a N k M : ℕ} (_hq : 2≤q) (ha : 0<a) (hk : k<a)
    (hN : N<a^3) (hNup : N<(2*q)*a) (hNlo : 2*(q+1)*a<3*N)
    (hM : 0<M) (low : q*(k-1)+1≤M) (high : N≤M+(q+1)*(a-k)) : N*k^3<M*a^3 := by
  rcases k with _ | k
  · simpa using Nat.mul_pos hM (pow_pos ha 3)
  rcases k with _ | k
  · simpa using hN.trans_le (by simpa using Nat.mul_le_mul_right (a^3) hM : a^3 ≤ M*a^3)
  let x := k+2
  change N*x^3<M*a^3
  have hx : 0<x := by dsimp [x]; omega
  change x<a at hk
  change q*(x-1)+1≤M at low
  change N≤M+(q+1)*(a-x) at high
  by_cases hs : 2*x≤a
  · have hq1 := Nat.mul_le_mul_left q (show 1≤x-1 by dsimp [x]; omega)
    have hx' : x=(x-1)+1 := by omega
    have hqx : q*x≤2*M := by
      calc q*x = q*(x-1)+q := by conv_lhs => rw [hx',Nat.mul_add,Nat.mul_one]
        _ ≤ _ := by simp only [Nat.mul_one] at hq1; omega
    calc N*x^3 < (2*q*a)*x^3 := Nat.mul_lt_mul_of_pos_right hNup (pow_pos hx 3)
      _ = (q*x)*(2*x)*(x*a) := by ring
      _ ≤ (2*M)*a*(x*a) := Nat.mul_le_mul_right _ (Nat.mul_le_mul hqx hs)
      _ = M*(2*x)*a^2 := by ring
      _ ≤ M*a*a^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left M hs)
      _ = _ := by ring
  · have c1 := Nat.mul_lt_mul_of_pos_right hNlo (pow_pos ha 2)
    have c2 := Nat.mul_le_mul_left (N*a) (show a≤2*x by omega)
    have coeff : (q+1)*a^3 < N*(a^2+a*x+x^2) := by nlinarith only [c1,c2,Nat.zero_le (N*x^2)]
    have cf := Nat.mul_lt_mul_of_pos_right coeff (Nat.sub_pos_of_lt hk)
    have ht := Nat.mul_le_mul_right (a^3) high
    have rep : N*a^3=N*x^3+N*(a^2+a*x+x^2)*(a-x) := by
      obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hk.le
      rw [hd,Nat.add_sub_cancel_left]
      ring
    nlinarith only [cf,ht,rep]

theorem runs_flat {q m : ℕ} (hq : 2 ≤ q) (hm : q ≤ m) (t M : ℕ) (hM : 0 < M) (hn : M < len q m) :
    len q m * (runs q m ∩ Icc (t+1) (t+M)).card^3 < M*(runs q m).card^3 := by
  rw [runs_card (by omega : 0<q)]
  by_cases ne : (runs q m ∩ Icc (t+1) (t+M)).Nonempty
  · obtain ⟨low,high⟩ := span (by omega : 0<q) ne
    have hk : (runs q m ∩ Icc (t+1) (t+M)).card < 2*m+1 := by
      by_contra! hh
      rw [Nat.sub_eq_zero_of_le hh,Nat.mul_zero,Nat.add_zero] at high
      omega
    apply flat_arith hq (by omega) hk _ _ _ hM low high
    · rw [len_eq]
      have := Nat.mul_le_mul_right m hm
      nlinarith
    · rw [len_eq]; nlinarith
    · rw [len_eq]
      have := Nat.mul_le_mul_left q (show 2≤ m by omega)
      nlinarith
  · rw [not_nonempty_iff_eq_empty.mp ne,card_empty,zero_pow (by decide : 3≠0),Nat.mul_zero]
    positivity

end CoreGrowthBarrier

/- The two-run obstruction satisfies the local progression tests, the global
sumset cut, and the lower bound on its positive-step triple count. -/

namespace CoreGrowthBarrier
open Finset AlbertBranches142

private theorem lower_mem {q m i : ℕ} (hi : i≤ m) : 1+q*i ∈ runs q m := by
  exact mem_image.mpr ⟨i,mem_range.mpr (by omega),by simp [pos,Nat.sub_eq_zero_of_le hi]⟩

private theorem upper_mem {q m j : ℕ} (hj : j≤ m) : 1+q*(m+j)+j ∈ runs q m := by
  exact mem_image.mpr ⟨m+j,mem_range.mpr (by omega),by simp [pos]⟩

private theorem length_eq (q m : ℕ) : len q m=(2*q+1)*m+1 := by
  unfold len pos
  rw [show 2*m-m=m by omega]
  ring

/-- Every window of length at most `q` contains at most one point. -/
theorem local_singletons (q m t M : ℕ) (hM : M≤q) :
    (runs q m ∩ Icc (t+1) (t+M)).card≤1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hxr,hxi⟩ := mem_inter.mp hx
  obtain ⟨hyr,hyi⟩ := mem_inter.mp hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hxr
  obtain ⟨j,_,rfl⟩ := mem_image.mp hyr
  obtain ⟨hix,hxu⟩ := mem_Icc.mp hxi
  obtain ⟨hiy,hyu⟩ := mem_Icc.mp hyi
  have spaced {u v : ℕ} (huv : u<v) : pos q m u+q≤pos q m v := by
    unfold pos
    have step := Nat.mul_le_mul_left q (show u+1≤v from huv)
    rw [Nat.mul_add,Nat.mul_one] at step
    omega
  rcases lt_trichotomy i j with h|h|h
  · have := spaced h; omega
  · rw [h]
  · have := spaced h; omega

theorem large_sumset {q m : ℕ} (hq : 8 ≤ q) (hm : q ≤ m) :
    len q m*(runs q m).card < (((runs q m) ×ˢ (runs q m)).image (fun w => w.1+w.2)).card^2 := by
  let H := range (m+1) ×ˢ range q
  let f (u : ℕ×ℕ) := 2+q*(m+u.1+u.2)+u.2
  have injF : Set.InjOn f H := by
    rintro ⟨i,j⟩ ha ⟨k,l⟩ hb he
    have hj := mem_range.mp (mem_product.mp ha).2
    have hl := mem_range.mp (mem_product.mp hb).2
    change 2+q*(m+i+j)+j=2+q*(m+k+l)+l at he
    have h : q*(m+i+j)+j=q*(m+k+l)+l := by omega
    have rem := congrArg (fun x=>x%q) h
    have je : j=l := by simpa only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hl] using rem
    subst l
    have hp : 0<q := by omega
    have hh : m+i+j=m+k+j := by
      apply Nat.eq_of_mul_eq_mul_left hp
      omega
    simp [show i=k by omega]
  have sub : H.image f ⊆ (((runs q m) ×ˢ (runs q m)).image (fun w => w.1+w.2)) := by
    intro x hx
    obtain ⟨⟨i,j⟩,hz,rfl⟩ := mem_image.mp hx
    have hi := mem_range.mp (mem_product.mp hz).1
    have hj := mem_range.mp (mem_product.mp hz).2
    exact mem_image.mpr ⟨⟨1+q*i,1+q*(m+j)+j⟩,mem_product.mpr
      ⟨lower_mem (by omega),upper_mem (by omega)⟩,by dsimp [f]; ring⟩
  have lower := card_le_card sub
  rw [card_image_of_injOn injF] at lower
  simp only [H,card_product,card_range] at lower
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_left lower 2)
  rw [runs_card (by omega : 0<q), length_eq]
  have p1 : (2*q+1)*m+1≤(2*q+1)*(m+1) := by nlinarith
  have p2 : 2*m+1≤2*(m+1) := by omega
  have p3 : 2*(2*q+1)<q^2 := by have := Nat.mul_le_mul_left q hq; nlinarith
  calc ((2*q+1)*m+1)*(2*m+1) ≤ ((2*q+1)*(m+1))*(2*(m+1)) := Nat.mul_le_mul p1 p2
    _ = (2*(2*q+1))*(m+1)^2 := by ring
    _ < q^2*(m+1)^2 := Nat.mul_lt_mul_of_pos_right p3 (by positivity)
    _ = _ := by ring

/-- Positive-step triples in just the first run already suffice for the threshold. -/
theorem many_triples {q m : ℕ} (hq : 0<q) (hm : 128*(q+1)≤ m) :
    4*len q m < (triples (len q m) (runs q m)).card := by
  let s := m-64*(q+1)
  let H := range s ×ˢ Icc 1 (32*(q+1))
  let f (u : ℕ×ℕ) := (1+q*u.1,q*u.2)
  have injF : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    have hi : 1+q*i=1+q*k := congrArg Prod.fst h
    have hj : q*j=q*l := congrArg Prod.snd h
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel hi)) (Nat.eq_of_mul_eq_mul_left hq hj)
  have sub : H.image f ⊆ triples (len q m) (runs q m) := by
    intro x hx
    obtain ⟨⟨i,j⟩,hz,rfl⟩ := mem_image.mp hx
    have hi := mem_range.mp (mem_product.mp hz).1
    obtain ⟨hjp,hj⟩ := mem_Icc.mp (mem_product.mp hz).2
    have hsum : i+2*j≤ m := by dsimp [s] at hi; omega
    have hstep : q*j≤len q m := by
      have h := Nat.mul_le_mul_left q (show j≤ m by omega)
      rw [length_eq]
      nlinarith
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨lower_mem (by omega),mem_Icc.mpr ⟨Nat.mul_pos hq hjp,hstep⟩⟩,?_,?_⟩
    · change 1+q*i+q*j ∈ runs q m
      rw [show 1+q*i+q*j=1+q*(i+j) by ring]
      exact lower_mem (by omega)
    · change 1+q*i+2*(q*j) ∈ runs q m
      rw [show 1+q*i+2*(q*j)=1+q*(i+2*j) by ring]
      exact lower_mem hsum
  have hcard := card_le_card sub
  rw [card_image_of_injective _ injF] at hcard
  simp only [H,card_product,card_range,Nat.card_Icc,Nat.add_sub_cancel] at hcard
  apply lt_of_lt_of_le _ hcard
  rw [length_eq]
  have hs : m≤2*s := by dsimp [s]; omega
  have hh := Nat.mul_le_mul_left (8*(q+1)) hs
  nlinarith only [hh,show 0<s by dsimp [s]; omega,Nat.zero_le (q*s),hm]

end CoreGrowthBarrier

/- Every fixed positive density eventually crosses all three scalar size
cutoffs and the Behrend cutoff appearing in the high-density reduction. -/

namespace CoreGrowthBarrier
open Filter

theorem dense_cutoffs (Q : ℕ) (hQ : 0<Q) : ∀ᶠ N : ℕ in atTop, ∀ a : ℕ, N≤Q*a →
    N<a^3 ∧ N^2≤4*a^3 ∧ (rothNumberNat N)^2<a*N ∧
    (N:ℝ)*Real.exp (-8*Real.sqrt (Real.log N)) < (a:ℝ) := by
  obtain ⟨e,he⟩ := exists_nat_ge (Real.exp ((Q:ℝ)^2))
  have rr := (Asymptotics.isLittleO_iff.mp rothNumberNat_isLittleO_id)
    (show (0:ℝ) < 1/((Q:ℝ)+1) by positivity)
  simp only [Real.norm_natCast] at rr
  filter_upwards [rr,eventually_ge_atTop e,eventually_ge_atTop (Q^3+2)] with N hr hNe hN
  intro a dense
  have hn : 0<N := by omega
  have ha : 0<a := by by_contra! h; rw [Nat.eq_zero_of_le_zero h,Nat.mul_zero] at dense; omega
  have aq : Q^2≤a := by
    by_contra! h
    have lt := Nat.mul_lt_mul_of_pos_left h hQ
    rw [show Q*Q^2=Q^3 by ring] at lt
    omega
  have hpow : N^2 ≤ a^3 := by
    calc N^2 ≤ (Q*a)^2 := Nat.pow_le_pow_left dense 2
      _ = Q^2*a^2 := by ring
      _ ≤ a*a^2 := Nat.mul_le_mul_right _ aq
      _ = a^3 := by ring
  have hr' : (((Q:ℝ)+1)*(rothNumberNat N:ℝ)) ≤ (N:ℝ) := by
    have h := mul_le_mul_of_nonneg_left hr (by positivity : 0≤(Q:ℝ)+1)
    field_simp [show (Q:ℝ)+1≠0 by positivity] at h ⊢
    nlinarith
  have hnat : (Q+1)*rothNumberNat N ≤ N := by exact_mod_cast hr'
  have ra : rothNumberNat N ≤ a := Nat.le_of_mul_le_mul_left
    ((Nat.mul_le_mul_right _ (Nat.le_succ Q)).trans (hnat.trans dense)) hQ
  have rn : rothNumberNat N < N := by
    rcases eq_or_ne (rothNumberNat N) 0 with hz|hz
    · simpa [hz] using hn
    · have := Nat.mul_pos hQ (Nat.pos_of_ne_zero hz)
      nlinarith
  have hlog : (Q:ℝ)^2 ≤ Real.log N := (Real.le_log_iff_exp_le (by exact_mod_cast hn)).2
    (he.trans (by exact_mod_cast hNe))
  have hqroot := Real.le_sqrt_of_sq_le hlog
  have egt : (Q:ℝ) < Real.exp (8*Real.sqrt (Real.log N)) := by
    linarith [Real.add_one_le_exp (8*Real.sqrt (Real.log N)),Real.sqrt_nonneg (Real.log N)]
  refine ⟨?_,by omega,?_,?_⟩
  · have : 2≤N := by omega
    have hh := Nat.mul_le_mul_left N this
    nlinarith only [hh,hpow,hn]
  · calc (rothNumberNat N)^2 = rothNumberNat N*rothNumberNat N := by ring
         _ ≤ a*rothNumberNat N := Nat.mul_le_mul_right _ ra
         _ < _ := Nat.mul_lt_mul_of_pos_left rn ha
  · rw [show -8*Real.sqrt (Real.log N)=-(8*Real.sqrt (Real.log N)) by ring,Real.exp_neg,← div_eq_mul_inv]
    apply (div_lt_iff₀ (Real.exp_pos _)).2
    calc (N:ℝ) ≤ (a:ℝ)*Q := by exact_mod_cast (dense.trans_eq (Nat.mul_comm _ _))
         _ < _ := mul_lt_mul_of_pos_left egt (by exact_mod_cast ha)

end CoreGrowthBarrier

/- The fixed-window local hypotheses cannot replace global 4-AP-freeness in
the common core-growth estimate of PR #51046. The example meets the other
ambient hypotheses and every window of the prescribed length is a singleton
or empty. The ambient set itself contains long arithmetic progressions. -/

namespace CoreGrowthBarrier
open Finset Filter AlbertBranches142
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1 (exists_min_subset)

theorem fixed_window_barrier (R K cutoff : ℕ) : ∃ (N : ℕ) (A : Finset ℕ), cutoff≤N ∧
    0<N ∧ A⊆Icc 1 N ∧
    (∀ t M : ℕ, M≤R → (A ∩ Icc (t+1) (t+M)).card≤1) ∧
    (∀ t M : ℕ, 0<M → M<N → N*(A ∩ Icc (t+1) (t+M)).card^3 < M*A.card^3) ∧
    N<A.card^3 ∧ 4*N<(triples N A).card ∧
    N*A.card<((A ×ˢ A).image (fun w => w.1+w.2)).card^2 ∧ N^2≤4*A.card^3 ∧
    (rothNumberNat N)^2<A.card*N ∧ (N:ℝ)*Real.exp (-8*Real.sqrt (Real.log N))<(A.card:ℝ) ∧
    (∃ S⊆A, S.Nonempty ∧ minimizing N A S) ∧
    (∀ S⊆A, S.Nonempty → minimizing N A S → K*N*S.card^2<A.card^3) := by
  let q := max 8 R
  let Q := 2*q+1
  have hq : 8≤q := le_max_left _ _
  have hQ : 0<Q := by dsimp [Q]; omega
  obtain ⟨c,hc⟩ := eventually_atTop.mp ((dense_cutoffs Q hQ).and (dense_core_barrier Q K))
  let m := max (max cutoff c) (128*(q+1))
  have hm : 128*(q+1)≤ m := le_max_right _ _
  have hmc : c≤ m := (le_max_right cutoff c).trans (le_max_left _ _)
  have hmu : cutoff≤ m := (le_max_left cutoff c).trans (le_max_left _ _)
  let N := len q m
  let A := runs q m
  have hn : N=Q*m+1 := by
    dsimp [N,Q,len,pos]
    rw [show 2*m-m=m by omega]
    ring
  have mn : m≤N := by have := Nat.mul_le_mul_right m hQ; omega
  have card : A.card=2*m+1 := runs_card (by omega : 0<q)
  have dense : N≤Q*A.card := by
    rw [hn,card]
    nlinarith only [hQ,Nat.zero_le (Q*m)]
  obtain ⟨hscalar,hcores⟩ := hc N (hmc.trans mn)
  obtain ⟨hcubic,hsquare,hroth,hbeh⟩ := hscalar A.card dense
  have hA : A⊆Icc 1 N := runs_interval _ _
  refine ⟨N,A,hmu.trans mn,by omega,hA,?_,?_,hcubic,many_triples (by omega) hm,
    large_sumset hq (by omega),hsquare,hroth,hbeh,?_,?_⟩
  · intro t M hM
    exact local_singletons _ _ _ _ (hM.trans (le_max_right _ _))
  · exact runs_flat (by omega) (by omega)
  · exact exists_min_subset (triples N) (card_pos.mp (by omega : 0<A.card))
  · intro S hS hne opt
    exact hcores A S hA dense hS hne opt

#print axioms fixed_window_barrier
end CoreGrowthBarrier
