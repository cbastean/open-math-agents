import Checkpoints.Batch01

/-! Support-search checkpoints 16 through 23. -/

namespace OMA.FermatSupport46.Support.Cert

private abbrev ClosedAt (holes : List (List ℕ × List ℕ × ℕ)) (x : List ℕ) (n : ℕ) : Prop :=
  searchAhead holes 78 x y0 n (opens x) (succProd x) x.prod (cands x n) = true

def s16 : List ℕ := [98047, 9343, 8191, 733, 383, 367, 73, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs16 : List (List ℕ × List ℕ × ℕ) := [(s15, y0, 15294673)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c16 : ClosedAt hs16 s16 98048 := by
  decide +kernel
theorem d16 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s16 y0 98048 → False := by
  refine chunk_soundAhead C hs16 ?_ 78 s16 y0 98048 (by decide) c16
  intro X Y N h
  simp only [hs16, List.mem_cons, List.not_mem_nil, or_false] at h
  cases h; exact d15 C

def s17 : List ℕ := [9343, 8191, 733, 383, 367, 73, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs17 : List (List ℕ × List ℕ × ℕ) := [(s16, y0, 98048)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c17 : ClosedAt hs17 s17 71552 := by
  decide +kernel
theorem d17 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s17 y0 71552 → False := by
  refine chunk_soundAhead C hs17 ?_ 78 s17 y0 71552 (by decide) c17
  intro X Y N h
  simp only [hs17, List.mem_cons, List.not_mem_nil, or_false] at h
  cases h; exact d16 C

def s18 : List ℕ := [131071, 50221, 25111, 16381, 8191, 733, 383, 367, 73, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs18 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c18 : ClosedAt hs18 s18 13631384 := by
  decide +kernel
theorem d18 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s18 y0 13631384 → False := by
  refine chunk_soundAhead C hs18 ?_ 78 s18 y0 13631384 (by decide) c18
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s19 : List ℕ := [16381, 8191, 733, 383, 367, 73, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs19 : List (List ℕ × List ℕ × ℕ) := [(s18, y0, 13631384)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c19 : ClosedAt hs19 s19 16382 := by
  decide +kernel
theorem d19 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s19 y0 16382 → False := by
  refine chunk_soundAhead C hs19 ?_ 78 s19 y0 16382 (by decide) c19
  intro X Y N h
  simp only [hs19, List.mem_cons, List.not_mem_nil, or_false] at h
  cases h; exact d18 C

def s20 : List ℕ := [16381, 12241, 8191, 6121, 5503, 3061, 1531, 383, 367, 73, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs20 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c20 : ClosedAt hs20 s20 81843 := by
  decide +kernel
theorem d20 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s20 y0 81843 → False := by
  refine chunk_soundAhead C hs20 ?_ 78 s20 y0 81843 (by decide) c20
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s21 : List ℕ := [24481, 12241, 8191, 6121, 5503, 3061, 1531, 383, 367, 73, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs21 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c21 : ClosedAt hs21 s21 24482 := by
  decide +kernel
theorem d21 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s21 y0 24482 → False := by
  refine chunk_soundAhead C hs21 ?_ 78 s21 y0 24482 (by decide) c21
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s22 : List ℕ := [9343, 6121, 5503, 3061, 1531, 383, 367, 73, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs22 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c22 : ClosedAt hs22 s22 9344 := by
  decide +kernel
theorem d22 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s22 y0 9344 → False := by
  refine chunk_soundAhead C hs22 ?_ 78 s22 y0 9344 (by decide) c22
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s23 : List ℕ := [6121, 5503, 3061, 1531, 383, 367, 73, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs23 : List (List ℕ × List ℕ × ℕ) := [(s20, y0, 81843), (s21, y0, 24482), (s22, y0, 9344)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c23 : ClosedAt hs23 s23 6122 := by
  decide +kernel
theorem d23 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s23 y0 6122 → False := by
  refine chunk_soundAhead C hs23 ?_ 78 s23 y0 6122 (by decide) c23
  intro X Y N h
  simp only [hs23, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · cases h; exact d20 C
  · cases h; exact d21 C
  · cases h; exact d22 C

end OMA.FermatSupport46.Support.Cert
