import Ahead

/-! Checked search with compact per-checkpoint hints. -/

namespace OMA.FermatSupport46.Support

/-- At a selected location, a compact hint requests one, two, or four forward windows. -/
def scriptLow (which : ℕ) (X Y O : List ℕ) (S Pi N : ℕ) : Bool :=
  lowOkA O S Pi N || (Nat.blt 0 which && lookaheadLow X Y O S Pi N (if which == 3 then 4 else which))

theorem scriptLow_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N which : ℕ}
    (h : St P X Y N) (hc : scriptLow which X Y (opens X) (succProd X) X.prod N = true) : False := by
  rw [scriptLow, Bool.or_eq_true] at hc
  rcases hc with z | z
  · exact low_kill C h z
  · rw [Bool.and_eq_true] at z
    exact lookaheadLow_sound C h _ z.2

/-- The branch header stores a short or long offset to the exclusion branch. -/
private def scriptHeader (prog : ℕ) : ℕ :=
  let p := prog >>> 3
  if p%2 == 0 then 4 else if p%4 == 1 then 12 else 16

private def scriptOffset (prog : ℕ) : ℕ :=
  let p := prog >>> 3
  if p%2 == 0 then 3 else if p%4 == 1 then (p >>> 2)%128 else (p >>> 2)%2048

def searchScript (holes : List (List ℕ × List ℕ × ℕ)) :
    ℕ → ℕ → List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _, _, _ => false
  | f + 1, prog, X, Y, N, O, S, Pi, l =>
    upOkA Pi S || scriptLow (if prog%8 ≤ 3 then prog%8 else 0) X Y O S Pi N || holes.any (fun h => h.1 == X && h.2.1 == Y && h.2.2 == N) ||
      if Nat.blt N (jumpFloor S Pi) then
        searchScript holes f (prog >>> 3) X Y (jumpFloor S Pi) O S Pi (candsA O S (jumpFloor S Pi))
      else
        match firstPrime X Y l with
        | none => searchScript holes f (prog >>> 3) X Y (2 * N - 1) O S Pi (candsA O S (2 * N - 1))
        | some y =>
          scriptLow (prog%8-3) X Y O S Pi y || (searchScript holes f (prog >>> scriptHeader prog) (y :: X) Y (y + 1) (opensCons y X O) ((y + 1) * S) (y * Pi)
              (candsA (opensCons y X O) ((y + 1) * S) (y + 1)) &&
            searchScript holes f (prog >>> (scriptHeader prog + scriptOffset prog)) X Y (y + 1) O S Pi (candsA O S (y + 1)))

theorem soundScript {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) :
    ∀ (f prog : ℕ) (X Y : List ℕ) (N : ℕ) (O : List ℕ) (S Pi : ℕ) (l : List ℕ),
      O = opens X → S = succProd X → Pi = X.prod → 1 ≤ N →
      (∀ v ∈ cands X N, dead X Y v = false → v ∈ l) → (∀ v ∈ l, v ∈ cands X N) →
      searchScript holes f prog X Y N O S Pi l = true → St P X Y N → False
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => by simp [searchScript] at h
  | f + 1, prog, X, Y, N, O, S, Pi, l, hO, hS, hPi, hN1, hI, hII, h, hs => by
    subst hO hS hPi
    unfold searchScript at h
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with ((h | h) | h) | h
    · exact up_kill C hs h
    · exact scriptLow_sound C hs h
    · rw [List.any_eq_true] at h
      obtain ⟨⟨hx, hy, hn⟩, hmem, heq⟩ := h
      rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq] at heq
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
      exact hh _ _ _ hmem hs
    · split at h
      · rename_i hjump
        have hlt : N < jumpFloor (succProd X) X.prod := Nat.blt_eq.mp hjump
        exact soundScript C holes hh f _ X Y _ _ _ _ _ rfl rfl rfl (by omega)
          (fun _ hv _ => hv) (fun _ hv => hv) h (jump_sound C hs)
      · split at h
        · rename_i hnone
          have hall := firstPrime_none hnone
          refine soundScript C holes hh f _ X Y (2 * N - 1) _ _ _ _ rfl rfl rfl (by omega) (fun v hv _ => hv)
            (fun v hv => hv) h (extend C hs (by omega) fun v hv hd => ?_)
          rw [hall v (hI v hv hd)] at hd
          exact absurd hd (by simp)
        · rename_i y hsome
          obtain ⟨hymem, hyd, hymin⟩ := firstPrime_some hsome
          have hylt : y + 1 < 2 * N := by
            have hyc := hII y hymem
            unfold cands candsA at hyc
            have := (List.mem_filter.mp hyc).2
            rwa [Nat.blt_eq] at this
          have hyd' := hyd
          unfold dead at hyd'
          rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hyd'
          have hyX : y ∉ X := fun hm => by
            rw [(memB_iff y X).mpr hm] at hyd'
            exact absurd hyd'.1.2 (by simp)
          have hs' : St P X Y y := extend C hs (by omega) fun v hv hd => hymin v (hI v hv hd) hd
          rw [Bool.or_eq_true] at h
          rcases h with h | h
          · exact scriptLow_sound C hs' h
          rw [Bool.and_eq_true] at h
          by_cases hy : y ∈ P
          · have hl : candsA (opensCons y X (opens X)) ((y + 1) * succProd X) (y + 1) = cands (y :: X) (y + 1) := by
              unfold cands
              rw [opens_cons]
              rfl
            exact soundScript C holes hh f _ (y :: X) Y (y + 1) _ _ _ _ (opens_cons y X).symm rfl rfl (by omega)
              (fun v hv _ => hl ▸ hv) (fun v hv => hl ▸ hv) h.1
              (advance_one (incl hs' hy hyX) (fun _ => by simp))
          · exact soundScript C holes hh f _ X Y (y + 1) _ _ _ _ rfl rfl rfl (by omega)
              (fun _ hv _ => hv) (fun _ hv => hv) h.2
              (advance_one hs' (fun ht => (hy ht).elim))

/-- One evaluation of the searchScript, started at a state with the candidates of its window. -/
theorem chunk_soundScript {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) (f prog : ℕ) (X Y : List ℕ) (N : ℕ) (hN : 1 ≤ N)
    (h : searchScript holes f prog X Y N (opens X) (succProd X) X.prod (cands X N) = true) : St P X Y N → False :=
  soundScript C holes hh f prog X Y N _ _ _ _ rfl rfl rfl hN (fun _ hv _ => hv) (fun _ hv => hv) h


end OMA.FermatSupport46.Support
