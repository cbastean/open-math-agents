import Checkpoints.Batch02

/-! Support-search checkpoints 24 through 31. -/

namespace OMA.FermatSupport46.Support.Cert

private abbrev ClosedAt (holes : List (List ℕ × List ℕ × ℕ)) (x : List ℕ) (n : ℕ) : Prop :=
  searchAhead holes 78 x y0 n (opens x) (succProd x) x.prod (cands x n) = true

def s24 : List ℕ := [12553, 12241, 8191, 6277, 6121, 3061, 1531, 383, 367, 73, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs24 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c24 : ClosedAt hs24 s24 76335 := by
  decide +kernel
theorem d24 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s24 y0 76335 → False := by
  refine chunk_soundAhead C hs24 ?_ 78 s24 y0 76335 (by decide) c24
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s25 : List ℕ := [8191, 6277, 6121, 3061, 1531, 383, 367, 73, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs25 : List (List ℕ × List ℕ × ℕ) := [(s24, y0, 76335)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c25 : ClosedAt hs25 s25 8192 := by
  decide +kernel
theorem d25 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s25 y0 8192 → False := by
  refine chunk_soundAhead C hs25 ?_ 78 s25 y0 8192 (by decide) c25
  intro X Y N h
  simp only [hs25, List.mem_cons, List.not_mem_nil, or_false] at h
  cases h; exact d24 C

def s26 : List ℕ := [8191, 7591, 6121, 3061, 1531, 383, 367, 73, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs26 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c26 : ClosedAt hs26 s26 8192 := by
  decide +kernel
theorem d26 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s26 y0 8192 → False := by
  refine chunk_soundAhead C hs26 ?_ 78 s26 y0 8192 (by decide) c26
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s27 : List ℕ := [6267367, 4194271, 783421, 524287, 391711, 131071, 16381, 12241, 11743, 9343, 8191, 6121, 3061, 1531, 383, 367, 73, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs27 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c27 : ClosedAt hs27 s27 6267368 := by
  decide +kernel
theorem d27 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s27 y0 6267368 → False := by
  refine chunk_soundAhead C hs27 ?_ 78 s27 y0 6267368 (by decide) c27
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s28 : List ℕ := [9343, 8191, 6121, 3061, 1531, 383, 367, 73, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs28 : List (List ℕ × List ℕ × ℕ) := [(s27, y0, 6267368)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c28 : ClosedAt hs28 s28 9344 := by
  decide +kernel
theorem d28 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s28 y0 9344 → False := by
  refine chunk_soundAhead C hs28 ?_ 78 s28 y0 9344 (by decide) c28
  intro X Y N h
  simp only [hs28, List.mem_cons, List.not_mem_nil, or_false] at h
  cases h; exact d27 C

def s29 : List ℕ := [1531, 383, 367, 73, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs29 : List (List ℕ × List ℕ × ℕ) := [(s23, y0, 6122), (s25, y0, 8192), (s26, y0, 8192), (s28, y0, 9344)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c29 : ClosedAt hs29 s29 1664 := by
  decide +kernel
theorem d29 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s29 y0 1664 → False := by
  refine chunk_soundAhead C hs29 ?_ 78 s29 y0 1664 (by decide) c29
  intro X Y N h
  simp only [hs29, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · cases h; exact d23 C
  · cases h; exact d25 C
  · cases h; exact d26 C
  · cases h; exact d28 C

def s30 : List ℕ := [383, 367, 73, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs30 : List (List ℕ × List ℕ × ℕ) := [(s29, y0, 1664)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c30 : ClosedAt hs30 s30 734 := by
  decide +kernel
theorem d30 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s30 y0 734 → False := by
  refine chunk_soundAhead C hs30 ?_ 78 s30 y0 734 (by decide) c30
  intro X Y N h
  simp only [hs30, List.mem_cons, List.not_mem_nil, or_false] at h
  cases h; exact d29 C

def s31 : List ℕ := [383, 367, 73, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs31 : List (List ℕ × List ℕ × ℕ) := [(s17, y0, 71552), (s19, y0, 16382), (s30, y0, 734)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c31 : ClosedAt hs31 s31 384 := by
  decide +kernel
theorem d31 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s31 y0 384 → False := by
  refine chunk_soundAhead C hs31 ?_ 78 s31 y0 384 (by decide) c31
  intro X Y N h
  simp only [hs31, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · cases h; exact d17 C
  · cases h; exact d19 C
  · cases h; exact d30 C

end OMA.FermatSupport46.Support.Cert
