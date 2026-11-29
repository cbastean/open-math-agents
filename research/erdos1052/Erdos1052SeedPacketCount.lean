import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H1_R2_H1_R1
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar

/-!
# Bounds for opposite-residue seed packets in Erdős 1052

This file treats the H2 child of Left to Solve reduction #61569 by @Anuraag-Tripathi.
It uses the prime-factor conservation law `omega_conservation` by @Progren.
For fixed odd core c and binary exponent a, let F be the number of seed primes
counted in H2. Write Ω(c) for the number of prime factors counted with multiplicity.
We prove (max(2F + 1 - Ω(c), 0))² + F ≤ a + 1 and, for every L, an estimate
L F² ≤ a + B(L,c). A uniform bound on F for unrestricted a is still open.
The final example exhibits two disjoint packets whose odd factors close at one common
exponent. The remaining seed factors and the full balance equation are unconstrained there.
-/

/- The Mersenne divisors of a balanced configuration consume a quadratic binary valuation budget. -/
namespace SeedPackets
open Finset Nat ArithmeticFunction

theorem index_sum (s : Finset ℕ) : s.card^2 ≤ ∑ j ∈ s, (2*j+1) := by
  refine Finset.induction_on_max s (by simp) ?_
  intro j T hj ih
  have no : j∉T := fun h => (lt_irrefl j) (hj j h)
  have sub : T ⊆ range j := fun i hi => mem_range.mpr (hj i hi)
  have size : T.card ≤ j := by simpa using card_le_card sub
  rw [card_insert_of_notMem no,sum_insert no]
  nlinarith

private def index (p : ℕ) := if p=2 then 0 else p/2

theorem prime_sum (s : Finset ℕ) (hp : ∀ p∈s, p.Prime) :
    s.card^2 ≤ ∑ p∈s, p := by
  have inj : Set.InjOn index (s : Set ℕ) := by
    intro p pm q qm eq
    have pp := hp p pm
    have qq := hp q qm
    have pl := pp.two_le
    have ql := qq.two_le
    dsimp [index] at eq
    have pp2 := pp.eq_two_or_odd
    have qq2 := qq.eq_two_or_odd
    split_ifs at eq <;> omega
  have cost (p : ℕ) (pm : p∈s) : 2*index p+1 ≤ p := by
    dsimp [index]
    have h := (hp p pm).eq_two_or_odd
    split_ifs <;> omega
  have low := index_sum (s.image index)
  rw [Finset.card_image_of_injOn inj,sum_image (fun _ h _ k eq => inj h k eq)] at low
  exact low.trans (sum_le_sum cost)

def terminals (S : Finset ℕ) := S.filter (fun q => ordCompl[2] (1+q)=1)
def exponent (q : ℕ) := (1+q).factorization 2

theorem terminal_power {S : Finset ℕ} {q : ℕ} (hq : q ∈ terminals S) : 2^(exponent q)=1+q := by
  have h := Nat.ordProj_mul_ordCompl_eq_self (1+q) 2
  rw [(mem_filter.mp hq).2,mul_one] at h
  exact h

theorem terminal_injective (S : Finset ℕ) : Set.InjOn exponent (terminals S : Set ℕ) := by
  intro p pm q qm he
  have eq := congrArg (fun k : ℕ => 2^k) he
  change 2^exponent p=2^exponent q at eq
  rw [terminal_power pm,terminal_power qm] at eq
  omega

theorem terminal_prime {S : Finset ℕ} (hp : ∀ p∈S, p.Prime)
    (k : ℕ) (h : k∈(terminals S).image exponent) : k.Prime := by
  obtain ⟨q,qm,rfl⟩ := mem_image.mp h
  apply Nat.Prime.of_mersenne
  simpa only [mersenne,terminal_power qm,Nat.add_sub_cancel_left] using hp q (mem_filter.mp qm).1

theorem terminal_sum {S : Finset ℕ} (hp : ∀ p∈S, p.Prime) :
    (terminals S).card^2 ≤ ∑ q∈terminals S, exponent q := by
  have inj := terminal_injective S
  have h := prime_sum ((terminals S).image exponent) (terminal_prime hp)
  rwa [Finset.card_image_of_injOn inj,sum_image (fun _ h _ k eq => inj h k eq)] at h

/-- Taking the 2-adic valuation of the balance identity bounds the sum of all shift exponents. -/
theorem two_budget {a c : ℕ} {S : Finset ℕ} (hc : Odd c)
    (hp : ∀ q∈S, q.Prime ∧ q≠2)
    (hbal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p∈S,(1+p)) = 2*(2^a*c)*(∏ p∈S,p)) :
    (∑ q∈S,exponent q) ≤ a+1 := by
  let U := ∏ p∈(2^a*c).primeFactors, (1+p^(2^a*c).factorization p)
  have hu : U ≠ 0 := (prod_pos (fun _ _ => by omega)).ne'
  have hprod : (∏ q ∈ S, q) ≠ 0 := (prod_pos (fun q h => (hp q h).1.pos)).ne'
  have eq := congrArg (fun n : ℕ => n.factorization 2) hbal
  change (U*(∏ p∈S,(1+p))).factorization 2 = (2*(2^a*c)*(∏ p∈S,p)).factorization 2 at eq
  have oddc : ¬2∣c := by rcases hc with ⟨v,h⟩; omega
  have rem : (∏ q∈S,q).factorization 2=0 := by
    rw [Nat.factorization_prod_apply (fun q qm => (hp q qm).1.ne_zero)]
    exact sum_eq_zero (fun q qm => Nat.factorization_eq_zero_of_not_dvd
      (by rcases (hp q qm).1.odd_of_ne_two (hp q qm).2 with ⟨v,h⟩; omega))
  have t : (2:ℕ).factorization 2=1 := Nat.Prime.factorization_self Nat.prime_two
  have tp : (2^a).factorization 2=a := by simp [t]
  have cpos := hc.pos
  rw [Nat.factorization_mul hu (prod_pos (fun q (_ : q∈S) => by omega)).ne',Finsupp.add_apply,
      Nat.factorization_prod_apply (fun q (_ : q∈S) => by omega),Nat.factorization_mul (by positivity) hprod,
      Finsupp.add_apply,rem,add_zero,Nat.factorization_mul (by decide) (by positivity),
      Finsupp.add_apply,t,Nat.factorization_mul (by positivity) hc.pos.ne',Finsupp.add_apply,tp,
      Nat.factorization_eq_zero_of_not_dvd oddc,add_zero] at eq
  unfold exponent
  omega
end SeedPackets

/- Count both the seed divisor and the branching shift contributed by each packet. -/
namespace SeedPackets
open Finset Nat ArithmeticFunction
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1 (omega_conservation)

def packets (a : ℕ) (S : Finset ℕ) := S.filter (fun p =>
  p ∣ 2^a+1 ∧ p%8=5 ∧ ∃ r∈S, ∃ t∈S, 7≤r ∧ r<t ∧ r%3=1 ∧ t%3=1 ∧ 1+p=2*(r*t))

theorem branch_cost {a : ℕ} {S : Finset ℕ} (hp : ∀ q∈S,q.Prime ∧ q≠2)
    {p : ℕ} (pm : p∈packets a S) : cardFactors (ordCompl[2] (1+p))=2 := by
  obtain ⟨r,rm,t,tm,_,_,_,_,shape⟩ := (mem_filter.mp pm).2.2.2
  have pr := (hp r rm).1
  have pt := (hp t tm).1
  have odd : Odd (r*t) := (pr.odd_of_ne_two (hp r rm).2).mul (pt.odd_of_ne_two (hp t tm).2)
  have nd : ¬2∣r*t := by rcases odd with ⟨v,h⟩; omega
  rw [shape,show 2*(r*t)=2^1*(r*t) by simp,Nat.ordCompl_pow_mul_of_not_dvd 1 Nat.prime_two nd,
      cardFactors_mul pr.ne_zero pt.ne_zero,cardFactors_apply_prime pr,cardFactors_apply_prime pt]

theorem seed_charge {a : ℕ} {S : Finset ℕ} (ha : a%4=2) (hp : ∀ q∈S,q.Prime) :
    (packets a S).card+1 ≤ cardFactors (2^a+1) := by
  have pf : Nat.Prime 5 := by decide
  have odd := (show Odd (a/2) by exact ⟨a/4,by omega⟩)
  have h5 : 5 ∣ 2^a+1 := by
    have hd := odd.nat_add_dvd_pow_add_pow (2^2) 1
    simpa only [one_pow,←pow_mul,show 2*(a/2)=a by omega,show (2:ℕ)^2+1=5 by decide] using hd
  have no : 5 ∉ packets a S := by
    intro h
    obtain ⟨r,_,t,_,hr,ht,_,_,eq⟩ := (mem_filter.mp h).2.2.2
    nlinarith
  have sub : insert 5 (packets a S) ⊆ (2^a+1).primeFactors := by
    intro p hm
    rcases mem_insert.mp hm with he|h
    · exact he ▸ Nat.mem_primeFactors.mpr ⟨pf,h5,by positivity⟩
    · exact Nat.mem_primeFactors.mpr ⟨hp p (mem_filter.mp h).1,(mem_filter.mp h).2.1,by positivity⟩
  have n := card_le_card sub
  rw [card_insert_of_notMem no] at n
  exact n.trans (List.toFinset_card_le _)

/-- Each packet contributes once as a seed divisor and once as a shift with two odd factors.
The seed also contains 5, which cannot be a packet because both children are at least 7. -/
theorem conservation {a c : ℕ} {S : Finset ℕ} (ha : 0<a) (ha4 : a%4=2)
    (hc : Odd c) (hp : ∀ q∈S, q.Prime ∧ q≠2)
    (bal : (∏ p∈(2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p∈S,(1+p)) = 2*(2^a*c)*(∏ p∈S,p)) :
    2*(packets a S).card+1 ≤ (terminals S).card + cardFactors c := by
  have seed := seed_charge ha4 (fun q qm => (hp q qm).1)
  have branch : (packets a S).card ≤ ∑ q∈S,(cardFactors (ordCompl[2] (1+q))-1) := calc
    _ = ∑ _q∈packets a S, 1 := by simp
    _ = ∑ q∈packets a S,(cardFactors (ordCompl[2] (1+q))-1) :=
      sum_congr rfl (fun q h => by rw [branch_cost hp h])
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  have eq := omega_conservation ha hc hp bal
  change 2*(packets a S).card+1 ≤ ((S.filter (fun q => ordCompl[2] (1+q)=1)).card + cardFactors c)
  omega

/-- Mersenne terminals and packet roots consume disjoint portions of the 2-adic budget. -/
theorem quadratic {a c : ℕ} {S : Finset ℕ} (ha : 0<a) (ha4 : a%4=2)
    (hc : Odd c) (hp : ∀ q∈S, q.Prime ∧ q≠2)
    (bal : (∏ p∈(2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p∈S,(1+p)) = 2*(2^a*c)*(∏ p∈S,p)) :
    (2*(packets a S).card+1-cardFactors c)^2 + (packets a S).card ≤ a+1 := by
  have n := conservation ha ha4 hc hp bal
  have sq := Nat.pow_le_pow_left (show 2*(packets a S).card+1-cardFactors c ≤ (terminals S).card by omega) 2
  have term := sq.trans (terminal_sum (fun q qm => (hp q qm).1))
  have disj : Disjoint (terminals S) (packets a S) := by
    refine Finset.disjoint_left.mpr ?_
    intro q ht hf
    have h := branch_cost hp hf
    rw [(mem_filter.mp ht).2,cardFactors_one] at h
    contradiction
  have sub : terminals S ∪ packets a S ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
  have both := sum_le_sum_of_subset_of_nonneg (f:=exponent) sub (fun _ _ _ => Nat.zero_le _)
  rw [sum_union disj] at both
  have ene (q : ℕ) (qm : q∈packets a S) : 1 ≤ exponent q := by
    have pr := hp q (mem_filter.mp qm).1
    have odd := pr.1.odd_of_ne_two pr.2
    apply Nat.prime_two.factorization_pos_of_dvd (by omega)
    rcases odd with ⟨v,h⟩
    exact ⟨v+1,by omega⟩
  have extra : (packets a S).card ≤ ∑ q∈packets a S,exponent q := by
    simpa only [sum_const,smul_eq_mul,mul_one] using sum_le_sum ene
  have limit := two_budget hc hp bal
  omega
end SeedPackets

/- Sparse prime exponents improve the packet count to little-o of the square root. -/
namespace SeedPackets
open Nat Finset Filter ArithmeticFunction

private theorem sparse_count (D : ℕ) : ∃ N : ℕ, ∀ n≥N, D*n.primeCounting ≤ n := by
  by_cases hz : D=0
  · simp [hz]
  have dp : (0:ℝ)<D := by exact_mod_cast Nat.pos_of_ne_zero hz
  have estimate := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (ε:=1) (by norm_num))
  have logs := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop
    ((D:ℝ)*(Real.log 4+1)+1)
  apply eventually_atTop.mp
  filter_upwards [estimate,logs] with n he hl
  simp only [Nat.floor_natCast] at he
  change (D:ℝ)*(Real.log 4+1)+1 ≤ Real.log (n:ℝ) at hl
  have pos : 0<Real.log (n:ℝ) := by
    have h4 := Real.log_nonneg (by norm_num : (1:ℝ)≤4)
    linarith [mul_nonneg dp.le (show 0≤Real.log 4+1 by linarith)]
  have scaled := mul_le_mul_of_nonneg_left ((le_div_iff₀ pos).mp he) dp.le
  have upper := mul_le_mul_of_nonneg_right (show (D:ℝ)*(Real.log 4+1)≤Real.log (n:ℝ) by linarith)
    (Nat.cast_nonneg (α:=ℝ) n)
  have h : ((D:ℝ)*n.primeCounting)*Real.log (n:ℝ) ≤ (n:ℝ)*Real.log (n:ℝ) := by
    calc
      _ ≤ (D:ℝ)*((Real.log 4+1)*n) := by simpa only [mul_assoc] using scaled
      _ ≤ _ := by simpa only [mul_assoc,mul_left_comm,mul_comm] using upper
  exact_mod_cast (le_of_mul_le_mul_right h pos)

theorem sparse_prime_sum (L : ℕ) : ∃ C : ℕ, ∀ s : Finset ℕ, (∀ p∈s,p.Prime) →
    L*s.card^2 ≤ (∑ p∈s,p)+C := by
  by_cases zero : L=0
  · simp [zero]
  obtain ⟨N,hn⟩ := sparse_count (4*L)
  refine ⟨L*N^2,?_⟩
  intro s prime
  by_cases small : s.card≤N
  · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small 2)).trans (by omega)
  let x := 2*L*s.card
  have mult : 1≤2*L := by omega
  have nx : N ≤ x := by
    have h := Nat.mul_le_mul_right s.card mult
    dsimp only [x]
    omega
  let low := s.filter (fun p => p≤x)
  let high := s.filter (fun p => ¬p≤x)
  have lo : low.card ≤ x.primeCounting := by
    rw [←primesLE_card_eq_primeCounting]
    apply card_le_card
    intro p h
    exact mem_primesLE.mpr ⟨(mem_filter.mp h).2,prime p (mem_filter.mp h).1⟩
  have density := hn x nx
  have lhalf : 2*low.card ≤ s.card := by
    refine Nat.le_of_mul_le_mul_right (c:=2*L) ?_ (by omega)
    calc
      _ = 4*L*low.card := by ring
      _ ≤ 4*L*x.primeCounting := Nat.mul_le_mul_left _ lo
      _ ≤ x := density
      _ = _ := Nat.mul_comm _ _
  have total : low.card+high.card=s.card := card_filter_add_card_filter_not ..
  have heavy : s.card ≤ 2*high.card := by omega
  have lower : L*s.card^2 ≤ ∑ p∈s,p := calc
    _ = (L*s.card)*s.card := by ring
    _ ≤ (L*s.card)*(2*high.card) := Nat.mul_le_mul_left _ heavy
    _ = ∑ _p∈high,x := by simp [x]; ring
    _ ≤ ∑ p∈high,p := sum_le_sum (fun p h => by have := (mem_filter.mp h).2; omega)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  omega

theorem sparse_quadratic (L : ℕ) : ∃ C : ℕ, ∀ {a c : ℕ} {S : Finset ℕ},
    0<a → a%4=2 → Odd c → (∀ q∈S,q.Prime ∧ q≠2) →
    (∏ p∈(2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p∈S,(1+p)) = 2*(2^a*c)*(∏ p∈S,p) →
      L*(2*(packets a S).card+1-cardFactors c)^2 ≤ a+1+C := by
  obtain ⟨C,estimate⟩ := sparse_prime_sum L
  refine ⟨C,?_⟩
  intro a c S ha ha4 hc hp bal
  have inj := terminal_injective S
  have h := estimate _ (terminal_prime (fun q qm => (hp q qm).1))
  rw [Finset.card_image_of_injOn inj,sum_image (fun _ h _ k eq => inj h k eq)] at h
  have budget := two_budget hc hp bal
  have sub := sum_le_sum_of_subset_of_nonneg (f:=exponent) (filter_subset (fun q => ordCompl[2] (1+q)=1) S)
    (fun _ _ _ => Nat.zero_le _)
  change (∑ q∈terminals S,exponent q) ≤ _ at sub
  have n := conservation ha ha4 hc hp bal
  have scale := Nat.mul_le_mul_left L (Nat.pow_le_pow_left
    (show 2*(packets a S).card+1-cardFactors c ≤ (terminals S).card by omega) 2)
  omega

/-- For fixed core, the squared packet count divided by the exponent tends uniformly to zero. -/
theorem fixed_core_density (L c : ℕ) (hc : Odd c) : ∃ B : ℕ, ∀ {a : ℕ} {S : Finset ℕ},
    0<a → a%4=2 → (∀ q∈S,q.Prime ∧ q≠2) →
    (∏ p∈(2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p∈S,(1+p)) = 2*(2^a*c)*(∏ p∈S,p) → L*(packets a S).card^2 ≤ a+B := by
  obtain ⟨C,hC⟩ := sparse_quadratic L
  refine ⟨1+C+L*(cardFactors c)^2,?_⟩
  intro a S ha hmod hp bal
  by_cases small : (packets a S).card ≤ cardFactors c
  · have h := Nat.mul_le_mul_left L (Nat.pow_le_pow_left small 2)
    omega
  · have h := hC ha hmod hc hp bal
    have le : (packets a S).card ≤ 2*(packets a S).card+1-cardFactors c := by omega
    have scale := Nat.mul_le_mul_left L (Nat.pow_le_pow_left le 2)
    omega
end SeedPackets

/- For each fixed core, a finite set covering the eligible Mersenne primes suffices
for a uniform packet bound. Conservation gives an explicit bound in terms of its size. -/

namespace SeedPackets
open Finset Nat ArithmeticFunction

/-- A configuration satisfying the hypotheses of the opposite-residue packet step. -/
def Eligible (c a : ℕ) (S : Finset ℕ) : Prop :=
  let b := 2^a*c
  let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
  5 ≤ a ∧ a % 4 = 2 ∧ 4 ≤ S.card ∧ S ⊆ Icc 3 u ∧
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧ u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p)

/-- Mersenne primes occurring in at least one eligible configuration with core `c`. -/
def occurringTerminals (c : ℕ) : Set ℕ :=
  {q | ∃ a S, Eligible c a S ∧ q ∈ terminals S}

/-- A finite catalogue for each fixed core yields the exact uniform packet-count statement. -/
theorem finite_catalogue_suffices
    (hfin : ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
      (occurringTerminals c).Finite) :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H1_R2_H1_R1.H2 := by
  classical
  intro c hc hpow
  let catalogue := (hfin c hc hpow).toFinset
  refine ⟨(catalogue.card + cardFactors c - 1)/2, ?_⟩
  intro a S b u ha hmod hcard hsub hp hbal
  have ha0 : 0 < a := by omega
  have primes : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := fun p hm =>
    ⟨(hp p hm).1, fun eq => (hp p hm).2 (eq ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 ha0.ne') c)⟩
  have cfg : Eligible c a S := ⟨ha, hmod, hcard, hsub, hp, hbal⟩
  have covered : terminals S ⊆ catalogue := by
    intro q hq
    exact (hfin c hc hpow).mem_toFinset.mpr ⟨a, S, cfg, hq⟩
  have count := conservation ha0 hmod hc primes hbal
  have size := card_le_card covered
  change (packets a S).card ≤ _
  omega

/-- Failure of the assigned bound would imply infinitely many Mersenne primes. -/
theorem infinite_mersennes_of_unbounded_packets
    (h : ¬ OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H1_R2_H1_R1.H2) :
    Set.Infinite {q : ℕ | q.Prime ∧ ∃ k : ℕ, 1+q=2^k} := by
  intro hf
  apply h
  apply finite_catalogue_suffices
  intro c _ _
  apply hf.subset
  rintro q ⟨a, S, cfg, terminal⟩
  exact ⟨(cfg.2.2.2.2.1 q (mem_filter.mp terminal).1).1, exponent q, (terminal_power terminal).symm⟩

end SeedPackets

/- Two disjoint odd shift trees for the same binary seed. This is a local
example: it checks all the nodes of the two trees, independently of the other
prime divisors of the seed and the full unitary-perfect balance. -/

namespace SeedPackets

private theorem prime_mem_factors {q : ℕ} (hq : q.Prime) (l : List ℕ)
    (hl : ∀ p ∈ l, p.Prime) (hd : q ∣ l.prod) : q ∈ l := by
  induction l with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons p l ih =>
    rcases hq.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (hl p (by simp))).mp h))
    · exact List.mem_cons_of_mem _ (ih (fun r hr => hl r (List.mem_cons_of_mem _ hr)) h)

private theorem prime22721899 : Nat.Prime 22721899 := by
  apply lucas_primality 22721899 2
  · change (2 : ZMod 22721899) ^ 22721898 = 1
    reduce_mod_char
  intro q hq hd
  have membership := prime_mem_factors hq [2, 3, 397, 9539] (by
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> norm_num) hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl | rfl
  · change (2 : ZMod 22721899) ^ 11360949 ≠ 1
    reduce_mod_char; decide
  · change (2 : ZMod 22721899) ^ 7573966 ≠ 1
    reduce_mod_char; decide
  · change (2 : ZMod 22721899) ^ 57234 ≠ 1
    reduce_mod_char; decide
  · change (2 : ZMod 22721899) ^ 2382 ≠ 1
    reduce_mod_char; decide

private theorem prime1094660899 : Nat.Prime 1094660899 := by
  apply lucas_primality 1094660899 2
  · change (2 : ZMod 1094660899) ^ 1094660898 = 1
    reduce_mod_char
  intro q hq hd
  have membership := prime_mem_factors hq [2, 3, 2269, 80407] (by
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> norm_num) hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl | rfl
  · change (2 : ZMod 1094660899) ^ 547330449 ≠ 1
    reduce_mod_char; decide
  · change (2 : ZMod 1094660899) ^ 364886966 ≠ 1
    reduce_mod_char; decide
  · change (2 : ZMod 1094660899) ^ 482442 ≠ 1
    reduce_mod_char; decide
  · change (2 : ZMod 1094660899) ^ 13614 ≠ 1
    reduce_mod_char; decide

private theorem prime8588877823 : Nat.Prime 8588877823 := by
  apply lucas_primality 8588877823 5
  · change (5 : ZMod 8588877823) ^ 8588877822 = 1
    reduce_mod_char
  intro q hq hd
  have membership := prime_mem_factors hq [2, 3, 3, 3, 7, 22721899] (by
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime22721899 | norm_num) hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl | rfl | rfl | rfl
  · change (5 : ZMod 8588877823) ^ 4294438911 ≠ 1
    reduce_mod_char; decide
  · change (5 : ZMod 8588877823) ^ 2862959274 ≠ 1
    reduce_mod_char; decide
  · change (5 : ZMod 8588877823) ^ 2862959274 ≠ 1
    reduce_mod_char; decide
  · change (5 : ZMod 8588877823) ^ 2862959274 ≠ 1
    reduce_mod_char; decide
  · change (5 : ZMod 8588877823) ^ 1226982546 ≠ 1
    reduce_mod_char; decide
  · change (5 : ZMod 8588877823) ^ 378 ≠ 1
    reduce_mod_char; decide

private theorem prime223310823397 : Nat.Prime 223310823397 := by
  apply lucas_primality 223310823397 6
  · change (6 : ZMod 223310823397) ^ 223310823396 = 1
    reduce_mod_char
  intro q hq hd
  have membership := prime_mem_factors hq [2, 2, 3, 17, 1094660899] (by
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> first | exact prime1094660899 | norm_num) hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl | rfl | rfl
  · change (6 : ZMod 223310823397) ^ 111655411698 ≠ 1
    reduce_mod_char; decide
  · change (6 : ZMod 223310823397) ^ 111655411698 ≠ 1
    reduce_mod_char; decide
  · change (6 : ZMod 223310823397) ^ 74436941132 ≠ 1
    reduce_mod_char; decide
  · change (6 : ZMod 223310823397) ^ 13135930788 ≠ 1
    reduce_mod_char; decide
  · change (6 : ZMod 223310823397) ^ 204 ≠ 1
    reduce_mod_char; decide

def packetTreeA : Finset ℕ := {15493, 61, 127, 31}
def packetTreeB : Finset ℕ := {223310823397, 13, 8588877823, 7, 1048447, 8191}
def packetTreeRoots : Finset ℕ := {15493, 223310823397}

private theorem seed_divisibility (q a : ℕ) :
    q ∣ 2 ^ a + 1 ↔ (2 : ZMod q) ^ a + 1 = 0 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rfl

private theorem roots_exact (p : ℕ) (hp : p ∈ packetTreeRoots) :
    p ∣ 2 ^ 48049045500706 + 1 ∧ ¬ p^2 ∣ 2 ^ 48049045500706 + 1 := by
  simp only [packetTreeRoots, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  · constructor
    · rw [seed_divisibility]
      reduce_mod_char
    · rw [seed_divisibility]
      change ¬ (2 : ZMod 240033049) ^ 48049045500706 + 1 = 0
      reduce_mod_char; decide
  · constructor
    · rw [seed_divisibility]
      reduce_mod_char
    · rw [seed_divisibility]
      change ¬ (2 : ZMod 49867723846246122619609) ^ 48049045500706 + 1 = 0
      reduce_mod_char; decide

private theorem inner_nonroot (q : ℕ) (hq : q ∈ packetTreeA ∪ packetTreeB)
    (hr : q ∉ packetTreeRoots) : ¬ q ∣ 2 ^ 48049045500706 + 1 := by
  simp only [packetTreeA, packetTreeB, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl)
  all_goals first | exact (hr (by decide)).elim | rw [seed_divisibility]; reduce_mod_char; decide

/-- Two packets at a common exponent coprime to 15. The product identities
show that every odd factor of a shift is accounted for inside its own tree,
and that every nonroot node is consumed with multiplicity one. -/
theorem closed_components :
    let a : ℕ := 48049045500706
    let S := packetTreeA ∪ packetTreeB
    a % 4 = 2 ∧ a.Coprime 15 ∧ Disjoint packetTreeA packetTreeB ∧
    (∀ q ∈ S, q.Prime ∧ q % 3 = 1) ∧
    packets a S = packetTreeRoots ∧
    (∀ p ∈ packetTreeRoots, p ∣ 2^a+1 ∧ ¬p^2 ∣ 2^a+1) ∧
    (∀ q ∈ S, q ∉ packetTreeRoots → ¬q ∣ 2^a+1) ∧
    15493 * (∏ q ∈ packetTreeA, (1+q)) = 2^14 * (∏ q ∈ packetTreeA, q) ∧
    223310823397 * (∏ q ∈ packetTreeB, (1+q)) = 2^38 * (∏ q ∈ packetTreeB, q) := by
  dsimp only
  refine ⟨by decide, by decide, by decide, ?_, ?_, roots_exact, inner_nonroot, by decide, by decide⟩
  · intro q hq
    simp only [packetTreeA, packetTreeB, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl)
    all_goals constructor
    all_goals first | exact prime223310823397 | exact prime8588877823 | norm_num
  · apply Finset.Subset.antisymm
    · intro q hq
      by_contra hr
      exact inner_nonroot q (Finset.mem_filter.mp hq).1 hr (Finset.mem_filter.mp hq).2.1
    · intro p hp
      have hd := (roots_exact p hp).1
      simp only [packetTreeRoots, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨by decide, hd, by decide, 61, by decide, 127, by decide, by decide⟩
      · exact Finset.mem_filter.mpr ⟨by decide, hd, by decide, 13, by decide, 8588877823, by decide, by decide⟩

end SeedPackets

#print axioms SeedPackets.conservation
#print axioms SeedPackets.quadratic
#print axioms SeedPackets.sparse_quadratic
#print axioms SeedPackets.fixed_core_density
#print axioms SeedPackets.finite_catalogue_suffices
#print axioms SeedPackets.infinite_mersennes_of_unbounded_packets
#print axioms SeedPackets.closed_components
