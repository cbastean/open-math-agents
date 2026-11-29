import FrontierChecker
import PrimeFilter

/-! A once-checked mask of impossible exponents for an odd part of a successor. -/
namespace ShapeRows

def eligible (y : ℕ) : Prop := y.Prime ∧ 3<y ∧ y ∉ PrimeFilter.locked

def rejected (y witness : ℕ) : Bool :=
  y ≤ 3 || PrimeFilter.locked.contains y ||
    (1 < witness && witness < y && y % witness == 0)

theorem rejected_sound {y f : ℕ} (h : rejected y f = true) : ¬ eligible y := by
  rintro ⟨hp,gt,hl⟩
  simp only [rejected,Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem,
    Bool.and_eq_true,beq_iff_eq] at h
  rcases h with (h|h)|⟨⟨hf,hlt⟩,hm⟩
  · omega
  · exact hl h
  · rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hm) with t|t <;> omega

structure Row where
  key : ℕ
  bits : ℕ
  sound : ∀ k, k<64 → bits.testBit k = true → ¬ eligible (2^k*key-1)

def checked (key mask witnesses : ℕ) : Bool :=
  (List.range 64).all fun k => !(mask.testBit k) ||
    rejected (2^k*key-1) ((witnesses >>> (32*k)) % (2^32))

def row (key mask witnesses : ℕ) (h : checked key mask witnesses = true) : Row :=
  ⟨key,mask,by
    intro k hk hm
    have w := List.all_eq_true.mp h k (List.mem_range.mpr hk)
    exact rejected_sound (by simpa only [hm,Bool.not_true,Bool.false_or] using w)⟩

def window (lookup : ℕ → Row) (low bound d : ℕ) : List ℕ :=
  let ks := FrontierChecker.powers low bound d
  let v := lookup d
  if v.key == d then
    ks.filter (fun k => !(k<64 && v.bits.testBit k))
  else
    ks.filter (fun k => PrimeFilter.passes (2^k*d-1))

theorem mem_window {lookup : ℕ → Row} {low bound d k y : ℕ}
    (hd : 0<d) (hk : 1≤k) (hlo : low<y) (hhi : y≤bound)
    (hs : y+1=2^k*d) (he : eligible y) : k ∈ window lookup low bound d := by
  have hm := FrontierChecker.power_complete hd hk hlo hhi hs
  have hval : 2^k*d-1=y := by omega
  unfold window
  dsimp only
  split
  · rename_i h
    have hd' := eq_of_beq h
    refine List.mem_filter.mpr ⟨hm,?_⟩
    by_cases h64 : k<64
    · have nbit : (lookup d).bits.testBit k ≠ true := by
        intro bit
        have no := (lookup d).sound k h64 bit
        rw [hd',hval] at no
        exact no he
      simp [nbit]
    · simp [h64]
  · refine List.mem_filter.mpr ⟨hm,?_⟩
    rw [hval]
    exact PrimeFilter.passes_of_prime he.1 he.2.1 he.2.2

end ShapeRows
