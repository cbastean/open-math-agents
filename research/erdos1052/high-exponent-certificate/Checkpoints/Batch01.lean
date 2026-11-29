import Checkpoints.Batch00

/-! Support-search checkpoints 8 through 15. -/

namespace OMA.FermatSupport46.Support.Cert

private abbrev ClosedAt (holes : List (List ℕ × List ℕ × ℕ)) (x : List ℕ) (n : ℕ) : Prop :=
  searchAhead holes 78 x y0 n (opens x) (succProd x) x.prod (cands x n) = true

def s8 : List ℕ := [37, 17, 5, 7, 11, 13, 19, 31, 61]
private def hs8 : List (List ℕ × List ℕ × ℕ) := [(s5, y0, 7072), (s7, y0, 542)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c8 : ClosedAt hs8 s8 44 := by
  decide +kernel
theorem d8 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s8 y0 44 → False := by
  refine chunk_soundAhead C hs8 ?_ 78 s8 y0 44 (by decide) c8
  intro X Y N h
  simp only [hs8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · cases h; exact d5 C
  · cases h; exact d7 C

def s9 : List ℕ := [34303, 16381, 13183, 8191, 127, 103, 67, 43, 17, 5, 7, 11, 13, 19, 31, 61]
private def hs9 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c9 : ClosedAt hs9 s9 106905 := by
  decide +kernel
theorem d9 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s9 y0 106905 → False := by
  refine chunk_soundAhead C hs9 ?_ 78 s9 y0 106905 (by decide) c9
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s10 : List ℕ := [127, 103, 67, 43, 17, 5, 7, 11, 13, 19, 31, 61]
private def hs10 : List (List ℕ × List ℕ × ℕ) := [(s9, y0, 106905)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c10 : ClosedAt hs10 s10 3362 := by
  decide +kernel
theorem d10 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s10 y0 3362 → False := by
  refine chunk_soundAhead C hs10 ?_ 78 s10 y0 3362 (by decide) c10
  intro X Y N h
  simp only [hs10, List.mem_cons, List.not_mem_nil, or_false] at h
  cases h; exact d9 C

def s11 : List ℕ := [103, 67, 43, 17, 5, 7, 11, 13, 19, 31, 61]
private def hs11 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c11 : ClosedAt hs11 s11 128 := by
  decide +kernel
theorem d11 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s11 y0 128 → False := by
  refine chunk_soundAhead C hs11 ?_ 78 s11 y0 128 (by decide) c11
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s12 : List ℕ := [191, 73, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs12 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c12 : ClosedAt hs12 s12 581 := by
  decide +kernel
theorem d12 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s12 y0 581 → False := by
  refine chunk_soundAhead C hs12 ?_ 78 s12 y0 581 (by decide) c12
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s13 : List ℕ := [8191, 367, 257, 73, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs13 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c13 : ClosedAt hs13 s13 8192 := by
  decide +kernel
theorem d13 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s13 y0 8192 → False := by
  refine chunk_soundAhead C hs13 ?_ 78 s13 y0 8192 (by decide) c13
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s14 : List ℕ := [257, 73, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs14 : List (List ℕ × List ℕ × ℕ) := [(s13, y0, 8192)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c14 : ClosedAt hs14 s14 327 := by
  decide +kernel
theorem d14 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s14 y0 327 → False := by
  refine chunk_soundAhead C hs14 ?_ 78 s14 y0 327 (by decide) c14
  intro X Y N h
  simp only [hs14, List.mem_cons, List.not_mem_nil, or_false] at h
  cases h; exact d13 C

def s15 : List ℕ := [4194271, 2096893, 1048447, 524287, 131071, 98047, 9343, 8191, 733, 383, 367, 73, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs15 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c15 : ClosedAt hs15 s15 15294673 := by
  decide +kernel
theorem d15 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s15 y0 15294673 → False := by
  refine chunk_soundAhead C hs15 ?_ 78 s15 y0 15294673 (by decide) c15
  exact fun _ _ _ h => absurd h List.not_mem_nil

end OMA.FermatSupport46.Support.Cert
