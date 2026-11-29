import Ahead

/-! Support-search checkpoints 0 through 7. -/

namespace OMA.FermatSupport46.Support.Cert

private abbrev ClosedAt (holes : List (List ℕ × List ℕ × ℕ)) (x : List ℕ) (n : ℕ) : Prop :=
  searchAhead holes 78 x y0 n (opens x) (succProd x) x.prod (cands x n) = true

def s0 : List ℕ := [541, 271, 43, 37, 17, 5, 7, 11, 13, 19, 31, 61]
private def hs0 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c0 : ClosedAt hs0 s0 3848 := by
  decide +kernel
theorem d0 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s0 y0 3848 → False := by
  refine chunk_soundAhead C hs0 ?_ 78 s0 y0 3848 (by decide) c0
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s1 : List ℕ := [33554167, 4194271, 1048573, 524287, 262111, 210943, 131071, 8191, 541, 271, 103, 73, 37, 17, 5, 7, 11, 13, 19, 31, 61]
private def hs1 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c1 : ClosedAt hs1 s1 612366632 := by
  decide +kernel
theorem d1 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s1 y0 612366632 → False := by
  refine chunk_soundAhead C hs1 ?_ 78 s1 y0 612366632 (by decide) c1
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s2 : List ℕ := [4431871, 1048573, 524287, 262111, 210943, 131071, 8191, 541, 271, 103, 73, 37, 17, 5, 7, 11, 13, 19, 31, 61]
private def hs2 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c2 : ClosedAt hs2 s2 30797678 := by
  decide +kernel
theorem d2 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s2 y0 30797678 → False := by
  refine chunk_soundAhead C hs2 ?_ 78 s2 y0 30797678 (by decide) c2
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s3 : List ℕ := [131071, 8191, 541, 271, 103, 73, 37, 17, 5, 7, 11, 13, 19, 31, 61]
private def hs3 : List (List ℕ × List ℕ × ℕ) := [(s1, y0, 612366632), (s2, y0, 30797678)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c3 : ClosedAt hs3 s3 149504 := by
  decide +kernel
theorem d3 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s3 y0 149504 → False := by
  refine chunk_soundAhead C hs3 ?_ 78 s3 y0 149504 (by decide) c3
  intro X Y N h
  simp only [hs3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · cases h; exact d1 C
  · cases h; exact d2 C

def s4 : List ℕ := [8191, 541, 271, 103, 73, 37, 17, 5, 7, 11, 13, 19, 31, 61]
private def hs4 : List (List ℕ × List ℕ × ℕ) := [(s3, y0, 149504)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c4 : ClosedAt hs4 s4 69248 := by
  decide +kernel
theorem d4 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s4 y0 69248 → False := by
  refine chunk_soundAhead C hs4 ?_ 78 s4 y0 69248 (by decide) c4
  intro X Y N h
  simp only [hs4, List.mem_cons, List.not_mem_nil, or_false] at h
  cases h; exact d3 C

def s5 : List ℕ := [541, 271, 103, 73, 37, 17, 5, 7, 11, 13, 19, 31, 61]
private def hs5 : List (List ℕ × List ℕ × ℕ) := [(s4, y0, 69248)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c5 : ClosedAt hs5 s5 7072 := by
  decide +kernel
theorem d5 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s5 y0 7072 → False := by
  refine chunk_soundAhead C hs5 ?_ 78 s5 y0 7072 (by decide) c5
  intro X Y N h
  simp only [hs5, List.mem_cons, List.not_mem_nil, or_false] at h
  cases h; exact d4 C

def s6 : List ℕ := [69247, 18541, 8191, 571, 541, 271, 127, 73, 37, 17, 5, 7, 11, 13, 19, 31, 61]
private def hs6 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c6 : ClosedAt hs6 s6 69248 := by
  decide +kernel
theorem d6 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s6 y0 69248 → False := by
  refine chunk_soundAhead C hs6 ?_ 78 s6 y0 69248 (by decide) c6
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s7 : List ℕ := [541, 271, 127, 73, 37, 17, 5, 7, 11, 13, 19, 31, 61]
private def hs7 : List (List ℕ × List ℕ × ℕ) := [(s6, y0, 69248)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c7 : ClosedAt hs7 s7 542 := by
  decide +kernel
theorem d7 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s7 y0 542 → False := by
  refine chunk_soundAhead C hs7 ?_ 78 s7 y0 542 (by decide) c7
  intro X Y N h
  simp only [hs7, List.mem_cons, List.not_mem_nil, or_false] at h
  cases h; exact d6 C

end OMA.FermatSupport46.Support.Cert
