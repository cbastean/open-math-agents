import Mathlib

/-! Distinct binary seed primes have disjoint successor basins in the unitary balance. -/
namespace UnitarySeedBasins
open Finset

theorem binary_component {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    2^a+1 ∣ ∏ t ∈ (2^a*c).primeFactors, (1+t^(2^a*c).factorization t) := by
  have hdiv : 2 ∣ 2^a*c := dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _
  have hmem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hdiv, mul_ne_zero (by positivity) hc.pos.ne'⟩
  have hfac : (2^a*c).factorization 2 = a := by
    rw [Nat.factorization_mul (by positivity) hc.pos.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (Nat.prime_two.coprime_iff_not_dvd.mp hc.coprime_two_left)]
    simp [Nat.prime_two.factorization_self]
  have := Finset.dvd_prod_of_mem (fun t => 1+t^(2^a*c).factorization t) hmem
  simpa only [hfac, Nat.add_comm 1] using this

theorem square_exclusion {b q : ℕ} {S : Finset ℕ} (h2b : 2 ∣ b)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬p ∣ b) (hq : q ∈ S) :
    ¬q^2 ∣ 2*b*∏ p ∈ S, p := by
  obtain ⟨hpr, hnd⟩ := hp q hq
  have hnot2 : ¬q ∣ 2 := fun h => hnd (h.trans h2b)
  have hrest : ¬q ∣ ∏ p ∈ S.erase q, p := by
    intro h
    obtain ⟨p, hmem, hdiv⟩ := (hpr.prime.dvd_finsetProd_iff id).mp h
    have hne := Finset.mem_erase.mp hmem
    exact hne.1 ((Nat.prime_dvd_prime_iff_eq hpr (hp p hne.2).1).mp hdiv).symm
  intro hs
  have hsplit : 2*b*(∏ p ∈ S, p) = q*(2*b*∏ p ∈ S.erase q, p) := by
    rw [← Finset.mul_prod_erase S (fun p => p) hq]
    ring
  rw [hsplit, pow_two, mul_dvd_mul_iff_left hpr.ne_zero] at hs
  rcases hpr.dvd_mul.mp hs with hf | hg
  · exact (hpr.dvd_mul.mp hf).elim hnot2 hnd
  · exact hrest hg

theorem root_and_parent_rules {b u : ℕ} {S : Finset ℕ} (h2b : 2 ∣ b)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬p ∣ b)
    (hbal : u*(∏ p ∈ S, (1+p)) = 2*b*(∏ p ∈ S, p)) {q : ℕ} (hq : q ∈ S) :
    (q ∣ u → ∀ p ∈ S, ¬q ∣ p+1) ∧
    (∀ p ∈ S, ∀ t ∈ S, q ∣ p+1 → q ∣ t+1 → p=t) := by
  have hsq := square_exclusion h2b hp hq
  rw [← hbal, pow_two] at hsq
  constructor
  · intro hu p hpm hdp
    apply hsq
    exact Nat.mul_dvd_mul hu ((by simpa [Nat.add_comm] using hdp : q ∣ 1+p).trans
      (Finset.dvd_prod_of_mem (fun p => 1+p) hpm))
  · intro p hpm t htm hdp hdt
    by_contra hne
    apply hsq
    apply dvd_mul_of_dvd_right
    rw [← Finset.mul_prod_erase S (fun p => 1+p) hpm]
    apply Nat.mul_dvd_mul (by simpa [Nat.add_comm] using hdp)
    exact (by simpa [Nat.add_comm] using hdt : q ∣ 1+t).trans
      (Finset.dvd_prod_of_mem (fun p => 1+p) (Finset.mem_erase.mpr ⟨Ne.symm hne, htm⟩))

theorem roots_with_common_descendant {α : Type*} {R : α → α → Prop}
    (hu : ∀ {x y z : α}, R x z → R y z → x=y) {x y z : α}
    (hx : ∀ t, ¬R t x) (hy : ∀ t, ¬R t y)
    (px : Relation.ReflTransGen R x z) (py : Relation.ReflTransGen R y z) : x=y := by
  induction px with
  | refl =>
    rcases py.cases_tail with h | ⟨t, _, h⟩
    · exact h
    · exact (hx t h).elim
  | @tail t v _ h ih =>
    rcases py.cases_tail with hvy | ⟨w, hw, h'⟩
    · subst v
      exact (hy t h).elim
    · have htw := hu h h'
      subst w
      exact ih hw

theorem distinct_seed_basins {a c : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬p ∣ 2^a*c)
    (hbal : (∏ t ∈ (2^a*c).primeFactors, (1+t^(2^a*c).factorization t)) *
      (∏ t ∈ S, (1+t)) = 2*(2^a*c)*(∏ t ∈ S, t))
    {p r : ℕ} (hpS : p ∈ S) (hrS : r ∈ S) (hseed : p*r ∣ 2^a+1) (hne : p≠r) :
    Disjoint {v | Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ y ∣ x+1) p v}
      {v | Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ y ∣ x+1) r v} := by
  let u := ∏ t ∈ (2^a*c).primeFactors, (1+t^(2^a*c).factorization t)
  have hseedU : p*r ∣ u := hseed.trans (binary_component ha hc)
  have h2b : 2 ∣ 2^a*c := dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _
  have rules := fun q (hq : q ∈ S) => root_and_parent_rules h2b hp hbal hq
  have rootP := (rules p hpS).1 ((dvd_mul_right p r).trans hseedU)
  have rootR := (rules r hrS).1 ((dvd_mul_left r p).trans hseedU)
  apply Set.disjoint_left.mpr
  intro v hv hw
  apply hne
  apply roots_with_common_descendant (R := fun x y => x ∈ S ∧ y ∈ S ∧ y ∣ x+1) _ _ _ hv hw
  · intro x y z hx hy
    exact (rules z hx.2.1).2 x hx.1 y hy.1 hx.2.2 hy.2.2
  · intro t h
    exact rootP t h.1 h.2.2
  · intro t h
    exact rootR t h.1 h.2.2

/-- Each supported odd prime reaches a terminal supported prime by a descending path. -/
theorem terminal_reachable {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    {s : ℕ} (hs : s ∈ S) :
    ∃ t ∈ S, Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ y ∣ x+1) s t ∧
      ∀ q ∈ S, ¬q ∣ t+1 := by
  classical
  let E := fun x y : ℕ => x ∈ S ∧ y ∈ S ∧ y ∣ x+1
  have hex : ∃ t ∈ S, Relation.ReflTransGen E s t := ⟨s, hs, .refl⟩
  let t := Nat.find hex
  obtain ⟨ht, path⟩ := Nat.find_spec hex
  refine ⟨t, ht, path, ?_⟩
  intro q hq hdiv
  have hqle := Nat.le_of_dvd (Nat.succ_pos t) hdiv
  obtain ⟨k,hk⟩ := (hp q hq).1.odd_of_ne_two (hp q hq).2
  obtain ⟨j,hj⟩ := (hp t ht).1.odd_of_ne_two (hp t ht).2
  have hneq : q ≠ t := by
    rintro rfl
    exact (hp t ht).1.not_dvd_one (Nat.dvd_add_self_left.mp hdiv)
  have hlt : q < t := by omega
  exact Nat.find_min hex hlt ⟨hq, path.tail ⟨ht,hq,hdiv⟩⟩

/-- Terminal successor odd parts, jointly and with all multiplicities, are paid for by c. -/
theorem terminal_allocation {a c u : ℕ} {S L : Finset ℕ}
    (hp : ∀ p ∈ S, p.Prime) (hLS : L ⊆ S)
    (terminal : ∀ p ∈ L, ∀ q ∈ S, ¬q ∣ p+1)
    (hbal : u*(∏ t ∈ S, (1+t)) = 2*(2^a*c)*(∏ t ∈ S, t)) :
    (∏ p ∈ L, ordCompl[2] (1+p)) ∣ c := by
  let M := ∏ p ∈ L, ordCompl[2] (1+p)
  have hm : M ∣ ∏ p ∈ S, (1+p) :=
    (Finset.prod_dvd_prod_of_dvd _ _ (fun p _ => Nat.ordCompl_dvd (1+p) 2)).trans
      (Finset.prod_dvd_prod_of_subset L S _ hLS)
  have hmr : M ∣ 2*(2^a*c)*(∏ t ∈ S, t) := hbal ▸ dvd_mul_of_dvd_right hm _
  have hco : M.Coprime (∏ t ∈ S, t) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p hpL
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    apply Nat.Coprime.symm
    apply (hp q hq).coprime_iff_not_dvd.mpr
    intro h
    exact terminal p hpL q hq (by simpa [Nat.add_comm] using h.trans (Nat.ordCompl_dvd (1+p) 2))
  have hcore := hco.dvd_of_dvd_mul_right hmr
  have htwo : M.Coprime 2 := Nat.coprime_prod_left_iff.mpr
    fun p _ => (Nat.coprime_ordCompl Nat.prime_two (n := 1+p) (by omega)).symm
  exact (htwo.pow_right a).dvd_of_dvd_mul_left (htwo.dvd_of_dvd_mul_left hcore)

/-- Each non-Mersenne terminal spends a factor of at least three from the fixed odd core. -/
theorem nonmersenne_terminal_budget {a c u : ℕ} {S L : Finset ℕ} (hc : 0<c)
    (hp : ∀ p ∈ S, p.Prime) (hLS : L ⊆ S)
    (terminal : ∀ p ∈ L, ∀ q ∈ S, ¬q ∣ p+1)
    (nonmersenne : ∀ p ∈ L, ∀ e : ℕ, 1+p ≠ 2^e)
    (hbal : u*(∏ t ∈ S, (1+t)) = 2*(2^a*c)*(∏ t ∈ S, t)) :
    3^L.card ≤ c := by
  have hdvd := terminal_allocation hp hLS terminal hbal
  refine le_trans ?_ (Nat.le_of_dvd hc hdvd)
  rw [← Finset.prod_const]
  apply Finset.prod_le_prod'
  intro p hpm
  have hpos := Nat.ordCompl_pos 2 (n := 1+p) (by omega)
  have hnd := Nat.not_dvd_ordCompl Nat.prime_two (n := 1+p) (by omega)
  have hne : ordCompl[2] (1+p) ≠ 1 := by
    intro h
    have hd := Nat.ordProj_mul_ordCompl_eq_self (1+p) 2
    rw [h, mul_one] at hd
    exact nonmersenne p hpm _ hd.symm
  omega

theorem pair_terminal_allocation {a c : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬p ∣ 2^a*c)
    (hbal : (∏ t ∈ (2^a*c).primeFactors, (1+t^(2^a*c).factorization t)) *
      (∏ t ∈ S, (1+t)) = 2*(2^a*c)*(∏ t ∈ S, t))
    {p r : ℕ} (hpS : p ∈ S) (hrS : r ∈ S) (hseed : p*r ∣ 2^a+1) (hne : p≠r) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧
      Relation.ReflTransGen (fun v w => v ∈ S ∧ w ∈ S ∧ w ∣ v+1) p x ∧
      Relation.ReflTransGen (fun v w => v ∈ S ∧ w ∈ S ∧ w ∣ v+1) r y ∧
      (∀ q ∈ S, ¬q ∣ x+1) ∧ (∀ q ∈ S, ¬q ∣ y+1) ∧
      ordCompl[2] (1+x) * ordCompl[2] (1+y) ∣ c := by
  have h2b : 2 ∣ 2^a*c := dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _
  have hodd (t) (ht : t ∈ S) : t.Prime ∧ t ≠ 2 := by
    refine ⟨(hp t ht).1, ?_⟩
    rintro rfl
    exact (hp 2 ht).2 h2b
  obtain ⟨x,hx,px,tx⟩ := terminal_reachable hodd hpS
  obtain ⟨y,hy,ry,ty⟩ := terminal_reachable hodd hrS
  have hd := distinct_seed_basins ha hc hp hbal hpS hrS hseed hne
  have hxy : x ≠ y := by
    rintro rfl
    exact Set.disjoint_left.mp hd px ry
  refine ⟨x,hx,y,hy,hxy,px,ry,tx,ty,?_⟩
  have hsub : ({x,y} : Finset ℕ) ⊆ S := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hx
    · exact hy
  have ht : ∀ z ∈ ({x,y} : Finset ℕ), ∀ q ∈ S, ¬q ∣ z+1 := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact tx
    · exact ty
  simpa [hxy] using terminal_allocation (fun t ht => (hp t ht).1) hsub ht hbal

end UnitarySeedBasins
