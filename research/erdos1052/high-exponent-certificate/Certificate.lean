import Checkpoints.Batch20

/-! The root checkpoint excludes every admissible prime support. -/

namespace OMA.FermatSupport46.Support

theorem support_impossible {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hX : ∀ p ∈ x0, p ∈ P) (hY : ∀ p ∈ y0, p ∉ P) : False := by
  refine Cert.d164 C ⟨hX, by decide +kernel, hY, ?_⟩
  intro p hp hp3
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end OMA.FermatSupport46.Support
