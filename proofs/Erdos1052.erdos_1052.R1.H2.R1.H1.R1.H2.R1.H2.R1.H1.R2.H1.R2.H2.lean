import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H1_R2

/-!
# The 73 and 127 branch of Erdős 1052

With 5 the only repeated odd prime and its exponent four, enumerate the remaining
simple primes in increasing windows. The prescribed primes and the shifts of
the repeated factor force twelve primes. Their exact abundancy excludes every
additional prime below 2561. The verified search starting from that window
exhausts the remaining cases.

The window verifier and its soundness argument are from @catyeo18, reduction
#77788, building on @aroth01's estimates. The starting bound, search checkpoints
for this branch and application to H2 are supplied here by @cbastean.
-/

/- The window verifier and soundness argument from catyeo18's PR 77788,
building on aroth01's estimates. Its calculation and proofs are unchanged.
This copy exposes the verified branch interface for the exponent-four case. -/
namespace OddSupport.ParentReplay

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime five_dvd_two_pow_add_one
  prime_dvd_prime_pow)

-- Section 1. Computable kernel functions.

private def PRIM : ℕ := 307444891294245705
private def C_NUM : ℕ := 11547661790142179312242
private def C_DEN : ℕ := 23058430092136939520000

private def powMod (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => Nat.mod 1 v
  | Nat.succ f, b, e => Nat.mod (Nat.mul (Nat.pow (powMod v f b (Nat.div e 256)) 256) (Nat.pow b (Nat.mod e 256))) v

private def cheapDead (c3 : Bool) (v : ℕ) : Bool :=
  or (and c3 (not (Nat.beq (Nat.mod v 3) 1)))
    (and (Nat.blt 47 v) (not (Nat.beq (Nat.gcd v PRIM) 1)))

private def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => or (Nat.beq v x) (memB v t)

private def stepP (N cw pc pw : ℕ) : ℕ :=
  cond (Nat.ble (Nat.mul (Nat.div pw pc) cw) (Nat.mul 2 N)) (Nat.div pw pc) (Nat.div (Nat.div pw pc) 2)

private def emitLeaf (N : ℕ) (c3 : Bool) (w pw : ℕ) (acc : List ℕ) : List ℕ :=
  let p := Nat.mul pw w
  cond (and (Nat.blt N p) (Nat.blt p (Nat.mul 2 N)))
    (let v := Nat.sub p 1
     cond (cheapDead c3 v) acc (v :: acc))
    acc

private def genInc (N : ℕ) (c3 : Bool) : List (ℕ × ℕ) → ℕ → ℕ → List ℕ → List ℕ
  | [], w, pw, acc => emitLeaf N c3 w pw acc
  | e :: t, w, pw, acc =>
    let cw := Nat.mul e.1 w
    cond (Nat.ble cw N)
      (genInc N c3 t cw (stepP N cw e.2 pw) (genInc N c3 t w pw acc))
      (emitLeaf N c3 w pw acc)

def genZ (N : ℕ) (c3 : Bool) (OQ : List (ℕ × ℕ)) (S : ℕ) : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _, acc => acc
  | Nat.succ k, w, pw, acc =>
    cond (and (Nat.ble w N) (not (Nat.beq (Nat.mod (Nat.mul w S) 625) 0)))
      (let w5 := Nat.mul 5 w
       genZ N c3 OQ S k w5 (stepP N w5 4 pw) (genInc N c3 OQ w pw acc))
      acc

private def insertLe (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: t => cond (Nat.beq x y) (y :: t) (cond (Nat.ble x y) (x :: y :: t) (y :: insertLe x t))

def isort : List ℕ → List ℕ
  | [] => []
  | x :: t => insertLe x (isort t)

private def isBad (v : ℕ) : Bool := Nat.beq v 5

def isClosed (y : ℕ) : Bool := Nat.beq y 313

private def deadFast (fu : ℕ) (c3 : Bool) (F : List ℕ) (v : ℕ) : Bool :=
  or (and c3 (not (Nat.beq (Nat.mod v 3) 1)))
    (or (isBad v) (or (memB v F)
      (and (Nat.blt 3 v) (not (Nat.beq (powMod v fu 3 (Nat.sub v 1)) 1)))))

private def firstLive (fu : ℕ) (c3 : Bool) (F : List ℕ) : List ℕ → Option (ℕ × List ℕ)
  | [] => none
  | v :: r => cond (deadFast fu c3 F v) (firstLive fu c3 F r) (some (v, r))

private def keepO (y1 : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | e :: t => cond (Nat.beq (Nat.mod y1 e.1) 0) (keepO y1 t) (e :: keepO y1 t)

private def snocO (e : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [e]
  | a :: t => a :: snocO e t

private def consO (y PN : ℕ) (OQ : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  cond (isClosed y) OQ (snocO (y, cond (Nat.ble (Nat.mul 2 PN) y) (Nat.mul 2 PN) PN) OQ)

private def keepR (y D S2 : ℕ) : List ℕ → List ℕ
  | [] => []
  | v :: t =>
    cond (and (not (Nat.beq v y)) (and (Nat.beq (Nat.gcd (Nat.succ v) D) 1)
        (not (Nat.beq (Nat.mod (Nat.mul (Nat.succ v) S2) 625) 0))))
      (v :: keepR y D S2 t) (keepR y D S2 t)

private def keepGe (N : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: t => cond (Nat.ble N x) (x :: keepGe N t) (keepGe N t)

private def upOkA (Pi S : ℕ) : Bool := Nat.ble (Nat.mul 1250 Pi) (Nat.mul 626 S)

private def ledgerGo (S : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | Nat.succ k, r =>
    cond (Nat.beq (Nat.mod (Nat.mul (Nat.pow 5 (Nat.succ r)) S) 625) 0) r (ledgerGo S k (Nat.succ r))

private def ledgerLeftA (S : ℕ) : ℕ := ledgerGo S 3 0

private def nextMers (N : ℕ) : ℕ :=
  cond (Nat.ble N 3) 3
    (cond (Nat.ble N 7) 7
      (cond (Nat.ble N 31) 31
        (cond (Nat.ble N 127) 127
          (cond (Nat.ble N 8191) 8191
            (cond (Nat.ble N 131071) 131071
              (cond (Nat.ble N 524287) 524287
                (cond (Nat.ble N 2147483647) 2147483647
                  (cond (Nat.ble N 2305843009213693951) 2305843009213693951 N))))))))

private def align3 (step q1 : ℕ) : ℕ :=
  cond (Nat.beq (Nat.mod q1 3) 2) q1
    (cond (Nat.beq (Nat.mod (Nat.add q1 step) 3) 2) (Nat.add q1 step)
      (Nat.add q1 (Nat.mul 2 step)))

private def minChildFast (N c : ℕ) (c3 : Bool) : ℕ :=
  let s2 := Nat.mul 2 c
  let q0 := Nat.mul (Nat.div (Nat.add N s2) s2) s2
  cond c3 (Nat.sub (align3 s2 q0) 1) (Nat.sub q0 1)

private def openRatioFast (N : ℕ) (c3 : Bool) : List (ℕ × ℕ) → ℕ → ℕ → ℕ × ℕ
  | [], num, den => (num, den)
  | e :: t, num, den =>
    let q := minChildFast N e.1 c3
    openRatioFast N c3 t (Nat.mul num (Nat.succ q)) (Nat.mul den (Nat.sub q 1))

private def lowOkFast (OQ : List (ℕ × ℕ)) (S Pi N : ℕ) (c3 : Bool) : Bool :=
  cond (Nat.ble 5 N)
    (let r := ledgerLeftA S
     let M := nextMers N
     let p := openRatioFast N c3 OQ 1 1
     Nat.blt
       (Nat.mul (Nat.mul C_NUM S) (Nat.mul p.1 (Nat.mul (Nat.pow (Nat.succ N) r) (Nat.succ M))))
       (Nat.mul (Nat.mul C_DEN Pi) (Nat.mul p.2 (Nat.mul (Nat.pow (Nat.sub N 1) r) (Nat.sub M 3)))))
    false

private def advN (N : ℕ) : ℕ := Nat.sub (Nat.mul 2 N) 1
private def advP (PN N' : ℕ) : ℕ := cond (Nat.ble (Nat.mul 2 PN) N') (Nat.mul 2 PN) PN
private def advFu (fu N' : ℕ) : ℕ := cond (Nat.ble (Nat.mul 2 N') (Nat.pow 256 fu)) fu (Nat.succ fu)

private def eqL : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: s, b :: t => and (Nat.beq a b) (eqL s t)
  | _, _ => false

private def eqP : List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | [], [] => true
  | a :: s, b :: t => and (Nat.beq a.1 b.1) (and (Nat.beq a.2 b.2) (eqP s t))
  | _, _ => false

private def eqBool : Bool → Bool → Bool
  | true, true => true
  | false, false => true
  | _, _ => false

private def isHole : List (ℕ × ℕ × ℕ × ℕ × ℕ × Bool × List ℕ × List (ℕ × ℕ)) →
    ℕ → ℕ → ℕ → ℕ → ℕ → Bool → List ℕ → List (ℕ × ℕ) → Bool
  | [], _, _, _, _, _, _, _, _ => false
  | h :: t, Pi, N, S, PN, fu, c3, F, OQ =>
    or (and (Nat.beq h.1 Pi) (and (Nat.beq h.2.1 N) (and (Nat.beq h.2.2.1 S) (and (Nat.beq h.2.2.2.1 PN)
        (and (Nat.beq h.2.2.2.2.1 fu) (and (eqBool h.2.2.2.2.2.1 c3)
          (and (eqL h.2.2.2.2.2.2.1 F) (eqP h.2.2.2.2.2.2.2 OQ))))))))
      (isHole t Pi N S PN fu c3 F OQ)

def search (holes : List (ℕ × ℕ × ℕ × ℕ × ℕ × Bool × List ℕ × List (ℕ × ℕ))) :
    ℕ → ℕ → ℕ → ℕ → ℕ → Bool → Bool → List ℕ → List (ℕ × ℕ) → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _, _, _, _, _, _ => false
  | Nat.succ f, winN, lowN, PN, fu, c3, chkUp, F, OQ, S, Pi, l =>
    or (and chkUp (upOkA Pi S)) (or (lowOkFast OQ S Pi lowN c3)
      (match firstLive fu c3 F l with
      | none =>
        let N' := advN winN
        let PN' := advP PN N'
        let fu' := advFu fu N'
        let F' := keepGe N' F
        or (isHole holes Pi N' S PN' fu' c3 F' OQ)
          (search holes f N' N' PN' fu' c3 false F' OQ S Pi
            (isort (genZ N' c3 OQ S 4 1 (Nat.mul 2 PN') [])))
      | some (y, r) =>
        let low' := Nat.succ y
        let c3' := or c3 (Nat.beq (Nat.mod low' 3) 0)
        let c3e := or c3 (Nat.beq y 3)
        and (search holes f winN low' PN fu c3' true F (consO y PN (keepO low' OQ))
              (Nat.mul low' S) (Nat.mul y Pi)
              (keepR y (Nat.gcd low' Pi) (Nat.mul low' S) r))
            (search holes f winN low' PN fu c3e false F OQ S Pi r)))

-- Section 2. Unfolding equations.

private theorem powMod_zero (v b e : ℕ) : powMod v 0 b e = 1 % v := rfl
private theorem powMod_succ (v f b e : ℕ) :
    powMod v (f + 1) b e = (powMod v f b (e / 256)) ^ 256 * b ^ (e % 256) % v := rfl
private theorem cheapDead_eq (c3 : Bool) (v : ℕ) : cheapDead c3 v =
    ((c3 && !(Nat.beq (v % 3) 1)) || (Nat.blt 47 v && !(Nat.beq (Nat.gcd v PRIM) 1))) := rfl
private theorem memB_cons (v x : ℕ) (t : List ℕ) : memB v (x :: t) = (Nat.beq v x || memB v t) := rfl
private theorem stepP_eq (N cw pc pw : ℕ) :
    stepP N cw pc pw = cond (Nat.ble (pw / pc * cw) (2 * N)) (pw / pc) (pw / pc / 2) := rfl
private theorem emitLeaf_eq (N : ℕ) (c3 : Bool) (w pw : ℕ) (acc : List ℕ) : emitLeaf N c3 w pw acc =
    cond (Nat.blt N (pw * w) && Nat.blt (pw * w) (2 * N))
      (cond (cheapDead c3 (pw * w - 1)) acc ((pw * w - 1) :: acc)) acc := rfl
private theorem genInc_nil (N : ℕ) (c3 : Bool) (w pw : ℕ) (acc : List ℕ) :
    genInc N c3 [] w pw acc = emitLeaf N c3 w pw acc := rfl
private theorem genInc_cons (N : ℕ) (c3 : Bool) (e : ℕ × ℕ) (t : List (ℕ × ℕ)) (w pw : ℕ) (acc : List ℕ) :
    genInc N c3 (e :: t) w pw acc =
      cond (Nat.ble (e.1 * w) N) (genInc N c3 t (e.1 * w) (stepP N (e.1 * w) e.2 pw) (genInc N c3 t w pw acc))
        (emitLeaf N c3 w pw acc) := rfl
private theorem genZ_zero (N : ℕ) (c3 : Bool) (OQ : List (ℕ × ℕ)) (S w pw : ℕ) (acc : List ℕ) :
    genZ N c3 OQ S 0 w pw acc = acc := rfl
private theorem genZ_succ (N : ℕ) (c3 : Bool) (OQ : List (ℕ × ℕ)) (S k w pw : ℕ) (acc : List ℕ) :
    genZ N c3 OQ S (k + 1) w pw acc =
      cond (Nat.ble w N && !(Nat.beq (w * S % 625) 0))
        (genZ N c3 OQ S k (5 * w) (stepP N (5 * w) 4 pw) (genInc N c3 OQ w pw acc)) acc := rfl
private theorem insertLe_nil (x : ℕ) : insertLe x [] = [x] := rfl
private theorem insertLe_cons (x y : ℕ) (t : List ℕ) :
    insertLe x (y :: t) = cond (Nat.beq x y) (y :: t) (cond (Nat.ble x y) (x :: y :: t) (y :: insertLe x t)) := rfl
private theorem isort_nil : isort [] = [] := rfl
private theorem isort_cons (x : ℕ) (t : List ℕ) : isort (x :: t) = insertLe x (isort t) := rfl
private theorem deadFast_eq (fu : ℕ) (c3 : Bool) (F : List ℕ) (v : ℕ) :
    deadFast fu c3 F v = ((c3 && !(Nat.beq (v % 3) 1)) || (isBad v || (memB v F ||
      (Nat.blt 3 v && !(Nat.beq (powMod v fu 3 (v - 1)) 1))))) := rfl
private theorem firstLive_cons (fu : ℕ) (c3 : Bool) (F : List ℕ) (v : ℕ) (r : List ℕ) :
    firstLive fu c3 F (v :: r) = cond (deadFast fu c3 F v) (firstLive fu c3 F r) (some (v, r)) := rfl
private theorem keepO_cons (y1 : ℕ) (e : ℕ × ℕ) (t : List (ℕ × ℕ)) :
    keepO y1 (e :: t) = cond (Nat.beq (y1 % e.1) 0) (keepO y1 t) (e :: keepO y1 t) := rfl
private theorem snocO_nil (e : ℕ × ℕ) : snocO e [] = [e] := rfl
private theorem snocO_cons (e a : ℕ × ℕ) (t : List (ℕ × ℕ)) : snocO e (a :: t) = a :: snocO e t := rfl
private theorem consO_eq (y PN : ℕ) (OQ : List (ℕ × ℕ)) :
    consO y PN OQ = cond (isClosed y) OQ (snocO (y, cond (Nat.ble (2 * PN) y) (2 * PN) PN) OQ) := rfl
private theorem keepR_cons (y D S2 v : ℕ) (t : List ℕ) : keepR y D S2 (v :: t) =
    cond (!(Nat.beq v y) && (Nat.beq (Nat.gcd (v + 1) D) 1 && !(Nat.beq ((v + 1) * S2 % 625) 0)))
      (v :: keepR y D S2 t) (keepR y D S2 t) := rfl
private theorem keepGe_cons (N x : ℕ) (t : List ℕ) :
    keepGe N (x :: t) = cond (Nat.ble N x) (x :: keepGe N t) (keepGe N t) := rfl
private theorem upOkA_eq (Pi S : ℕ) : upOkA Pi S = Nat.ble (1250 * Pi) (626 * S) := rfl
private theorem ledgerGo_succ (S k r : ℕ) : ledgerGo S (k + 1) r =
    cond (Nat.beq (5 ^ (r + 1) * S % 625) 0) r (ledgerGo S k (r + 1)) := rfl
private theorem advN_eq (N : ℕ) : advN N = 2 * N - 1 := rfl
private theorem advP_eq (PN N' : ℕ) : advP PN N' = cond (Nat.ble (2 * PN) N') (2 * PN) PN := rfl
private theorem advFu_eq (fu N' : ℕ) : advFu fu N' = cond (Nat.ble (2 * N') (256 ^ fu)) fu (fu + 1) := rfl
private theorem align3_eq (step q1 : ℕ) : align3 step q1 =
    cond (Nat.beq (q1 % 3) 2) q1
      (cond (Nat.beq ((q1 + step) % 3) 2) (q1 + step) (q1 + 2 * step)) := rfl
private theorem minChildFast_eq (N c : ℕ) (c3 : Bool) : minChildFast N c c3 =
    cond c3
      (align3 (2 * c) ((N + 2 * c) / (2 * c) * (2 * c)) - 1)
      ((N + 2 * c) / (2 * c) * (2 * c) - 1) := rfl
private theorem openRatioFast_nil (N : ℕ) (c3 : Bool) (num den : ℕ) :
    openRatioFast N c3 [] num den = (num, den) := rfl
private theorem openRatioFast_cons (N : ℕ) (c3 : Bool) (e : ℕ × ℕ) (t : List (ℕ × ℕ)) (num den : ℕ) :
    openRatioFast N c3 (e :: t) num den =
      openRatioFast N c3 t (num * (minChildFast N e.1 c3 + 1)) (den * (minChildFast N e.1 c3 - 1)) := rfl
private theorem lowOkFast_eq (OQ : List (ℕ × ℕ)) (S Pi N : ℕ) (c3 : Bool) : lowOkFast OQ S Pi N c3 =
    cond (Nat.ble 5 N)
      (let r := ledgerLeftA S
       let M := nextMers N
       let p := openRatioFast N c3 OQ 1 1
       Nat.blt (C_NUM * S * (p.1 * ((N + 1) ^ r * (M + 1))))
         (C_DEN * Pi * (p.2 * ((N - 1) ^ r * (M - 3)))))
      false := rfl

private theorem beq_false_iff {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  constructor
  · intro h he; rw [he, Nat.beq_refl] at h; exact absurd h (by simp)
  · intro h; cases hb : Nat.beq a b
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) h

private theorem ble_false {a b : ℕ} : Nat.ble a b = false ↔ b < a := by
  constructor
  · intro h; by_contra hlt; rw [Nat.ble_eq_true_of_le (not_lt.mp hlt)] at h; exact absurd h (by simp)
  · intro h; cases hb : Nat.ble a b
    · rfl
    · exact absurd (Nat.le_of_ble_eq_true hb) (not_le.mpr h)

private theorem blt_false {a b : ℕ} : Nat.blt a b = false ↔ b ≤ a := by
  constructor
  · intro h; by_contra hlt
    have h2 : Nat.blt a b = true := by rw [Nat.blt_eq]; exact not_le.mp hlt
    rw [h2] at h; exact absurd h (by simp)
  · intro h; cases hb : Nat.blt a b
    · rfl
    · rw [Nat.blt_eq] at hb; exact absurd hb (not_lt.mpr h)

-- Section 3. The setting.

def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => !(isClosed c) && X.all (fun x => (x + 1) % c != 0))

structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  hz : 5 ∉ P
  E : (2 ^ m + 1) * 626 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 625 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc313 : ∀ p ∈ P, ¬ 313 ∣ p + 1
  led : ¬ 5 ^ 4 ∣ ∏ p ∈ P, (p + 1)
  hm : 64 ≤ m

structure Base (P : Finset ℕ) (X : List ℕ) (N PN fu : ℕ) (c3 : Bool) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) : Prop where
  xP : ∀ x ∈ X, x ∈ P
  nd : X.Nodup
  hS : S = succProd X
  hPi : Pi = X.prod
  oq : ∀ e ∈ OQ, e.1 ∈ X ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2
  oqs : (OQ.map Prod.fst).Pairwise (· < ·)
  op : ∀ c ∈ opens X, ∃ e ∈ OQ, e.1 = c
  fX : ∀ x ∈ F, x ∈ X
  pn : ∃ k, PN = 2 ^ k
  pn1 : PN ≤ N
  pn2 : N < 2 * PN
  hfu : 2 * N ≤ 256 ^ fu
  hc3 : c3 = true → ∀ q ∈ P, q ∉ X → q ≠ 3 ∧ ¬ 3 ∣ q + 1

structure Inv (P : Finset ℕ) (X : List ℕ) (N PN fu : ℕ) (c3 : Bool) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) : Prop where
  base : Base P X N PN fu c3 F OQ S Pi
  cl : ∀ p ∈ P, p < N → p ∈ X
  fge : ∀ x ∈ X, N ≤ x → x ∈ F
  oqlt : ∀ e ∈ OQ, e.1 < N

private structure Win (P : Finset ℕ) (X : List ℕ) (winN lowN PN fu : ℕ) (c3 : Bool) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ)
    (l : List ℕ) : Prop where
  base : Base P X winN PN fu c3 F OQ S Pi
  cov : ∀ p ∈ P, p + 1 < 2 * winN → p ∈ X ∨ p ∈ l
  xb : ∀ x ∈ X, x ∈ F ∨ x + 1 < 2 * winN
  lX : ∀ v ∈ l, v ∈ X → v ∈ F
  lb : ∀ v ∈ l, lowN ≤ v ∧ v + 1 < 2 * winN
  cl : ∀ p ∈ P, p < lowN → p ∈ X
  srt : l.Pairwise (· < ·)
  hlow : winN ≤ lowN
  hlow2 : lowN ≤ 2 * winN - 1
  oqlt : ∀ e ∈ OQ, e.1 < lowN

-- Section 4. Elementary lemmas.

private theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 256 ^ f → powMod v f b e = b ^ e % v
  | 0, b, e, h => by have he : e = 0 := by rw [pow_zero] at h; omega
                     rw [he, pow_zero, powMod_zero]
  | f + 1, b, e, h => by
    have hlt : e / 256 < 256 ^ f := by rw [pow_succ] at h; omega
    rw [powMod_succ, powMod_eq v f b (e / 256) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 256, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

private theorem prim_coprime {p : ℕ} (hp : p.Prime) (h47 : 47 < p) : Nat.gcd p PRIM = 1 := by
  have hP : PRIM = ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ).prod := by decide
  have hsm : ∀ a ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ), 0 < a ∧ a ≤ 47 := by decide
  refine (Nat.Prime.coprime_iff_not_dvd hp).mpr fun hd => ?_
  rw [hP] at hd
  obtain ⟨a, ha, hpa⟩ := (Prime.dvd_prod_iff (Nat.Prime.prime hp)).mp hd
  have h1 := Nat.le_of_dvd (hsm a ha).1 hpa
  have h2 := (hsm a ha).2
  omega

private theorem not_fermat {p fu : ℕ} (hp : p.Prime) (hfu : p - 1 < 256 ^ fu) :
    (Nat.blt 3 p && !(Nat.beq (powMod p fu 3 (p - 1)) 1)) = false := by
  rw [Bool.and_eq_false_iff]
  by_cases h3 : 3 < p
  · right
    have hcop : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three hp).mpr (by omega)
    have h := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hp] at h
    have h1 : 3 ^ (p - 1) % p = 1 := by
      have h2 : 3 ^ (p - 1) % p = 1 % p := h
      rw [Nat.mod_eq_of_lt (by omega : 1 < p)] at h2
      exact h2
    rw [powMod_eq p fu 3 (p - 1) hfu, h1]
    rfl
  · left; rw [blt_false]; omega

private theorem not_cheapDead {p : ℕ} {c3 : Bool} (hp : p.Prime)
    (hc3 : c3 = true → p ≠ 3 ∧ ¬ 3 ∣ p + 1) : cheapDead c3 p = false := by
  rw [cheapDead_eq, Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.and_eq_false_iff]
  refine ⟨?_, ?_⟩
  · cases c3
    · left; rfl
    · right
      obtain ⟨hp3, h3np⟩ := hc3 rfl
      have hp0 : p % 3 ≠ 0 := fun h0 =>
        hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
      have hp2 : (p + 1) % 3 ≠ 0 := fun h0 => h3np (Nat.dvd_of_mod_eq_zero h0)
      have h1 : p % 3 = 1 := by omega
      rw [h1]; rfl
  · by_cases h47 : 47 < p
    · right; rw [prim_coprime hp h47]; rfl
    · left; rw [blt_false]; omega

private theorem memB_iff (v : ℕ) : ∀ l : List ℕ, memB v l = true ↔ v ∈ l
  | [] => by simp [memB]
  | x :: t => by
    rw [memB_cons, Bool.or_eq_true, memB_iff v t, List.mem_cons]
    constructor
    · rintro (h | h); exact Or.inl (Nat.eq_of_beq_eq_true h); exact Or.inr h
    · rintro (h | h); exact Or.inl (h ▸ Nat.beq_refl v); exact Or.inr h

private theorem mem_insertLe (x : ℕ) : ∀ (l : List ℕ) (v : ℕ), v ∈ insertLe x l ↔ v = x ∨ v ∈ l
  | [], v => by simp [insertLe_nil]
  | y :: t, v => by
    rw [insertLe_cons]
    cases heq : Nat.beq x y
    · rw [cond_false]
      cases hle : Nat.ble x y
      · rw [cond_false, List.mem_cons, mem_insertLe x t v, List.mem_cons]; tauto
      · rw [cond_true, List.mem_cons, List.mem_cons]
    · have hxy : x = y := Nat.eq_of_beq_eq_true heq
      rw [cond_true, hxy, List.mem_cons]; tauto

private theorem mem_isort : ∀ (l : List ℕ) (v : ℕ), v ∈ isort l ↔ v ∈ l
  | [], v => by simp [isort_nil]
  | x :: t, v => by rw [isort_cons, mem_insertLe, mem_isort t v, List.mem_cons]

private theorem sorted_insertLe (x : ℕ) : ∀ (l : List ℕ), l.Pairwise (· < ·) → (insertLe x l).Pairwise (· < ·)
  | [], _ => by simp [insertLe_nil]
  | y :: t, hp => by
    rw [insertLe_cons]
    cases heq : Nat.beq x y
    · have hne : x ≠ y := beq_false_iff.mp heq
      rw [cond_false]
      cases hle : Nat.ble x y
      · have hyx : y < x := ble_false.mp hle
        rw [cond_false, List.pairwise_cons]; rw [List.pairwise_cons] at hp
        refine ⟨fun z hz => ?_, sorted_insertLe x t hp.2⟩
        rcases (mem_insertLe x t z).mp hz with rfl | hzt
        · exact hyx
        · exact hp.1 z hzt
      · have hxy : x < y := by have := Nat.le_of_ble_eq_true hle; omega
        rw [cond_true, List.pairwise_cons]; rw [List.pairwise_cons] at hp
        refine ⟨fun z hz => ?_, List.pairwise_cons.mpr hp⟩
        rcases List.mem_cons.mp hz with rfl | hzt
        · exact hxy
        · exact lt_trans hxy (hp.1 z hzt)
    · rw [cond_true]; exact hp

private theorem sorted_isort : ∀ (l : List ℕ), (isort l).Pairwise (· < ·)
  | [] => by simp [isort_nil]
  | x :: t => sorted_insertLe x (isort t) (sorted_isort t)

private theorem firstLive_none (fu : ℕ) (c3 : Bool) (F : List ℕ) :
    ∀ l : List ℕ, firstLive fu c3 F l = none → ∀ v ∈ l, deadFast fu c3 F v = true
  | [], _, v, hv => absurd hv List.not_mem_nil
  | u :: r, h, v, hv => by
    rw [firstLive_cons] at h
    cases hd : deadFast fu c3 F u
    · rw [hd, cond_false] at h; exact absurd h (by simp)
    · rw [hd, cond_true] at h
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hd
      · exact firstLive_none fu c3 F r h v hv

private theorem firstLive_some (fu : ℕ) (c3 : Bool) (F : List ℕ) : ∀ (l : List ℕ) (y : ℕ) (r : List ℕ),
    firstLive fu c3 F l = some (y, r) →
    ∃ pre : List ℕ, l = pre ++ y :: r ∧ (∀ v ∈ pre, deadFast fu c3 F v = true) ∧ deadFast fu c3 F y = false
  | [], y, r, h => by
    have h0 : firstLive fu c3 F [] = none := rfl
    rw [h0] at h; exact absurd h (by simp)
  | u :: t, y, r, h => by
    rw [firstLive_cons] at h
    cases hd : deadFast fu c3 F u
    · rw [hd, cond_false, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], rfl, fun v hv => absurd hv List.not_mem_nil, hd⟩
    · rw [hd, cond_true] at h
      obtain ⟨pre, hl, hpre, hy⟩ := firstLive_some fu c3 F t y r h
      refine ⟨u :: pre, by rw [hl]; rfl, fun v hv => ?_, hy⟩
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hd
      · exact hpre v hv

private theorem mem_keepO (y1 : ℕ) : ∀ (t : List (ℕ × ℕ)) (e : ℕ × ℕ), e ∈ keepO y1 t ↔ e ∈ t ∧ ¬ e.1 ∣ y1
  | [], e => by have h0 : keepO y1 [] = [] := rfl; rw [h0]; simp
  | a :: t, e => by
    rw [keepO_cons]
    cases hd : Nat.beq (y1 % a.1) 0
    · have hna : ¬ a.1 ∣ y1 := fun hdv => beq_false_iff.mp hd (Nat.mod_eq_zero_of_dvd hdv)
      rw [cond_false, List.mem_cons, List.mem_cons, mem_keepO y1 t e]
      constructor
      · rintro (rfl | h); exact ⟨Or.inl rfl, hna⟩; exact ⟨Or.inr h.1, h.2⟩
      · rintro ⟨rfl | h, h2⟩; exact Or.inl rfl; exact Or.inr ⟨h, h2⟩
    · have ha : a.1 ∣ y1 := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hd)
      rw [cond_true, List.mem_cons, mem_keepO y1 t e]
      constructor
      · rintro ⟨h, h2⟩; exact ⟨Or.inr h, h2⟩
      · rintro ⟨rfl | h, h2⟩; exact absurd ha h2; exact ⟨h, h2⟩

private theorem sorted_keepO (y1 : ℕ) : ∀ (t : List (ℕ × ℕ)),
    (t.map Prod.fst).Pairwise (· < ·) → ((keepO y1 t).map Prod.fst).Pairwise (· < ·)
  | [], _ => by have h0 : keepO y1 [] = [] := rfl; rw [h0]; simp
  | a :: t, hp => by
    rw [List.map_cons, List.pairwise_cons] at hp
    rw [keepO_cons]
    cases Nat.beq (y1 % a.1) 0
    · rw [cond_false, List.map_cons, List.pairwise_cons]
      refine ⟨fun z hz => ?_, sorted_keepO y1 t hp.2⟩
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hz
      exact hp.1 e.1 (List.mem_map.mpr ⟨e, ((mem_keepO y1 t e).mp he).1, rfl⟩)
    · rw [cond_true]; exact sorted_keepO y1 t hp.2

private theorem mem_snocO (e : ℕ × ℕ) : ∀ (t : List (ℕ × ℕ)) (x : ℕ × ℕ), x ∈ snocO e t ↔ x ∈ t ∨ x = e
  | [], x => by simp [snocO_nil]
  | a :: t, x => by rw [snocO_cons, List.mem_cons, List.mem_cons, mem_snocO e t x]; tauto

private theorem sorted_snocO (e : ℕ × ℕ) : ∀ (t : List (ℕ × ℕ)),
    (t.map Prod.fst).Pairwise (· < ·) → (∀ x ∈ t, x.1 < e.1) →
    ((snocO e t).map Prod.fst).Pairwise (· < ·)
  | [], _, _ => by simp [snocO_nil]
  | a :: t, hp, hlt => by
    rw [List.map_cons, List.pairwise_cons] at hp
    rw [snocO_cons, List.map_cons, List.pairwise_cons]
    refine ⟨fun z hz => ?_, sorted_snocO e t hp.2 (fun x hx => hlt x (List.mem_cons_of_mem _ hx))⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    rcases (mem_snocO e t x).mp hx with hxt | rfl
    · exact hp.1 x.1 (List.mem_map.mpr ⟨x, hxt, rfl⟩)
    · exact hlt a List.mem_cons_self

private theorem mem_keepR (y D S2 : ℕ) : ∀ (t : List ℕ) (v : ℕ), v ∈ keepR y D S2 t ↔
    v ∈ t ∧ v ≠ y ∧ Nat.gcd (v + 1) D = 1 ∧ ¬ 625 ∣ (v + 1) * S2
  | [], v => by have h0 : keepR y D S2 [] = [] := rfl; rw [h0]; simp
  | a :: t, v => by
    rw [keepR_cons]
    cases hd : (!(Nat.beq a y) && (Nat.beq (Nat.gcd (a + 1) D) 1 && !(Nat.beq ((a + 1) * S2 % 625) 0)))
    · have hna : ¬ (a ≠ y ∧ Nat.gcd (a + 1) D = 1 ∧ ¬ 625 ∣ (a + 1) * S2) := by
        rintro ⟨h1, h2, h3⟩
        have hb : (!(Nat.beq a y) && (Nat.beq (Nat.gcd (a + 1) D) 1 &&
            !(Nat.beq ((a + 1) * S2 % 625) 0))) = true := by
          rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', beq_false_iff, beq_false_iff]
          exact ⟨h1, by rw [h2]; rfl, fun h0 => h3 (Nat.dvd_of_mod_eq_zero h0)⟩
        rw [hb] at hd; exact absurd hd (by simp)
      rw [cond_false, List.mem_cons, mem_keepR y D S2 t v]
      constructor
      · rintro ⟨h, h2⟩; exact ⟨Or.inr h, h2⟩
      · rintro ⟨rfl | h, h2⟩; exact absurd h2 hna; exact ⟨h, h2⟩
    · rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', beq_false_iff, beq_false_iff] at hd
      have ha : a ≠ y ∧ Nat.gcd (a + 1) D = 1 ∧ ¬ 625 ∣ (a + 1) * S2 :=
        ⟨hd.1, Nat.eq_of_beq_eq_true hd.2.1, fun h0 => hd.2.2 (Nat.mod_eq_zero_of_dvd h0)⟩
      rw [cond_true, List.mem_cons, List.mem_cons, mem_keepR y D S2 t v]
      constructor
      · rintro (rfl | h); exact ⟨Or.inl rfl, ha⟩; exact ⟨Or.inr h.1, h.2⟩
      · rintro ⟨rfl | h, h2⟩; exact Or.inl rfl; exact Or.inr ⟨h, h2⟩

private theorem sorted_keepR (y D S2 : ℕ) : ∀ (t : List ℕ), t.Pairwise (· < ·) → (keepR y D S2 t).Pairwise (· < ·)
  | [], _ => by have h0 : keepR y D S2 [] = [] := rfl; rw [h0]; simp
  | a :: t, hp => by
    rw [List.pairwise_cons] at hp
    rw [keepR_cons]
    cases (!(Nat.beq a y) && (Nat.beq (Nat.gcd (a + 1) D) 1 && !(Nat.beq ((a + 1) * S2 % 625) 0)))
    · rw [cond_false]; exact sorted_keepR y D S2 t hp.2
    · rw [cond_true, List.pairwise_cons]
      exact ⟨fun z hz => hp.1 z ((mem_keepR y D S2 t z).mp hz).1, sorted_keepR y D S2 t hp.2⟩

private theorem mem_keepGe (N : ℕ) : ∀ (t : List ℕ) (x : ℕ), x ∈ keepGe N t ↔ x ∈ t ∧ N ≤ x
  | [], x => by have h0 : keepGe N [] = [] := rfl; rw [h0]; simp
  | a :: t, x => by
    rw [keepGe_cons]
    cases hd : Nat.ble N a
    · have hna : ¬ N ≤ a := not_le.mpr (ble_false.mp hd)
      rw [cond_false, List.mem_cons, mem_keepGe N t x]
      constructor
      · rintro ⟨h, h2⟩; exact ⟨Or.inr h, h2⟩
      · rintro ⟨rfl | h, h2⟩; exact absurd h2 hna; exact ⟨h, h2⟩
    · have ha : N ≤ a := Nat.le_of_ble_eq_true hd
      rw [cond_true, List.mem_cons, List.mem_cons, mem_keepGe N t x]
      constructor
      · rintro (rfl | h); exact ⟨Or.inl rfl, ha⟩; exact ⟨Or.inr h.1, h.2⟩
      · rintro ⟨rfl | h, h2⟩; exact Or.inl rfl; exact Or.inr ⟨h, h2⟩

private theorem eqL_eq : ∀ (s t : List ℕ), eqL s t = true → s = t
  | [], [], _ => rfl
  | [], b :: t, h => by have h0 : eqL [] (b :: t) = false := rfl; rw [h0] at h; exact absurd h (by simp)
  | a :: s, [], h => by have h0 : eqL (a :: s) [] = false := rfl; rw [h0] at h; exact absurd h (by simp)
  | a :: s, b :: t, h => by
    have h0 : eqL (a :: s) (b :: t) = (Nat.beq a b && eqL s t) := rfl
    rw [h0, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, eqL_eq s t h.2]

private theorem eqP_eq : ∀ (s t : List (ℕ × ℕ)), eqP s t = true → s = t
  | [], [], _ => rfl
  | [], b :: t, h => by have h0 : eqP [] (b :: t) = false := rfl; rw [h0] at h; exact absurd h (by simp)
  | a :: s, [], h => by have h0 : eqP (a :: s) [] = false := rfl; rw [h0] at h; exact absurd h (by simp)
  | (a1, a2) :: s, (b1, b2) :: t, h => by
    have h0 : eqP ((a1, a2) :: s) ((b1, b2) :: t) = (Nat.beq a1 b1 && (Nat.beq a2 b2 && eqP s t)) := rfl
    rw [h0, Bool.and_eq_true, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2.1, eqP_eq s t h.2.2]

private theorem eqBool_eq : ∀ (a b : Bool), eqBool a b = true → a = b
  | true, true, _ => rfl
  | false, false, _ => rfl
  | true, false, h => by cases h
  | false, true, h => by cases h

private theorem isHole_mem : ∀ (hs : List (ℕ × ℕ × ℕ × ℕ × ℕ × Bool × List ℕ × List (ℕ × ℕ)))
    (Pi N S PN fu : ℕ) (c3 : Bool) (F : List ℕ) (OQ : List (ℕ × ℕ)),
    isHole hs Pi N S PN fu c3 F OQ = true → (Pi, N, S, PN, fu, c3, F, OQ) ∈ hs
  | [], Pi, N, S, PN, fu, c3, F, OQ, h => by
    have h0 : isHole [] Pi N S PN fu c3 F OQ = false := rfl
    rw [h0] at h; exact absurd h (by simp)
  | (a1, a2, a3, a4, a5, a6, a7, a8) :: t, Pi, N, S, PN, fu, c3, F, OQ, h => by
    have h0 : isHole ((a1, a2, a3, a4, a5, a6, a7, a8) :: t) Pi N S PN fu c3 F OQ =
        ((Nat.beq a1 Pi && (Nat.beq a2 N && (Nat.beq a3 S && (Nat.beq a4 PN && (Nat.beq a5 fu &&
          (eqBool a6 c3 && (eqL a7 F && eqP a8 OQ))))))) || isHole t Pi N S PN fu c3 F OQ) := rfl
    rw [h0, Bool.or_eq_true] at h
    rcases h with h | h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
      rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3,
        Nat.eq_of_beq_eq_true h4, Nat.eq_of_beq_eq_true h5, eqBool_eq _ _ h6, eqL_eq _ _ h7, eqP_eq _ _ h8]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (isHole_mem t _ _ _ _ _ _ _ _ h)

private theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]; exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢; exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

private theorem isClosed_false {c : ℕ} : isClosed c = false ↔ c ≠ 313 := by
  unfold isClosed; exact beq_false_iff

private theorem mem_opens_iff {X : List ℕ} {c : ℕ} :
    c ∈ opens X ↔ c ∈ X ∧ isClosed c = false ∧ ∀ x ∈ X, ¬ c ∣ x + 1 := by
  unfold opens
  rw [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun x hx hd => ?_⟩
    have h4 := h3 x hx; rw [bne_iff_ne] at h4; exact h4 (Nat.mod_eq_zero_of_dvd hd)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun x hx => ?_⟩
    rw [bne_iff_ne]; exact fun h0 => h3 x hx (Nat.dvd_of_mod_eq_zero h0)

private theorem succProd_cons (y : ℕ) (X : List ℕ) : succProd (y :: X) = (y + 1) * succProd X := by
  unfold succProd; rw [List.map_cons, List.prod_cons]

private theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

private theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

private theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

private theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 625 ∣ 5 ^ a * s) :
    625 ∣ 5 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 5 hab) s)

private theorem ledgerGo_spec (S : ℕ) : ∀ (k r c : ℕ), ¬ 625 ∣ 5 ^ c * S → c ≤ r + k → c ≤ ledgerGo S k r
  | 0, r, c, _, hc => by have h0 : ledgerGo S 0 r = r := rfl; rw [h0]; omega
  | k + 1, r, c, h, hc => by
    rw [ledgerGo_succ]
    cases hb : Nat.beq (5 ^ (r + 1) * S % 625) 0
    · rw [cond_false]; exact ledgerGo_spec S k (r + 1) c h (by omega)
    · rw [cond_true]; by_contra hlt
      exact h (pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb)))

private theorem ledger_spec {S c : ℕ} (h : ¬ 625 ∣ 5 ^ c * S) : c ≤ ledgerLeftA S := by
  refine ledgerGo_spec S 3 0 c h ?_
  by_contra hlt
  have h4 : 5 ^ 4 ∣ 5 ^ c := pow_dvd_pow 5 (by omega)
  exact h (Dvd.dvd.mul_right h4 S)

-- Mersenne lower bound up to 2^61 - 1.

private def mersWitness (k : ℕ) : ℕ :=
  match k with
  | 4 => 3 | 6 => 3 | 8 => 3 | 9 => 7 | 10 => 3 | 11 => 23 | 12 => 3
  | 14 => 3 | 15 => 7 | 16 => 3 | 18 => 3 | 20 => 3 | 21 => 7 | 22 => 3
  | 23 => 47 | 24 => 3 | 25 => 31 | 26 => 3 | 27 => 7 | 28 => 3 | 29 => 233
  | 30 => 3 | 32 => 3 | 33 => 7 | 34 => 3 | 35 => 31 | 36 => 3 | 37 => 223
  | 38 => 3 | 39 => 7 | 40 => 3 | 41 => 13367 | 42 => 3 | 43 => 431 | 44 => 3
  | 45 => 7 | 46 => 3 | 47 => 2351 | 48 => 3 | 49 => 127 | 50 => 3 | 51 => 7
  | 52 => 3 | 53 => 6361 | 54 => 3 | 55 => 31 | 56 => 3 | 57 => 7 | 58 => 3
  | 59 => 179951 | 60 => 3
  | _ => 1

private theorem mers_exp_valid (k : ℕ) (hk : k < 61) (hp : (2 ^ k - 1).Prime) :
    k = 2 ∨ k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 13 ∨ k = 17 ∨ k = 19 ∨ k = 31 := by
  have hchk : ∀ i : Fin 61,
      (i.1 = 2 ∨ i.1 = 3 ∨ i.1 = 5 ∨ i.1 = 7 ∨ i.1 = 13 ∨ i.1 = 17 ∨ i.1 = 19 ∨ i.1 = 31) ∨
      i.1 ≤ 1 ∨ (1 < mersWitness i.1 ∧ mersWitness i.1 < 2 ^ i.1 - 1 ∧ (2 ^ i.1 - 1) % mersWitness i.1 = 0) := by
    decide +kernel
  rcases hchk ⟨k, hk⟩ with h | h | ⟨h1, h2, h3⟩
  · exact h
  · have : 2 ^ k - 1 ≤ 1 := by interval_cases k <;> norm_num
    exact absurd hp.two_le (by omega)
  · dsimp only at h1 h2 h3
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h3) with he | he
    · exact absurd he (by omega)
    · exact absurd he (by omega)

private theorem nextMers_ge (N : ℕ) : N ≤ nextMers N := by
  unfold nextMers
  cases h1 : Nat.ble N 3
  · rw [cond_false]; cases h2 : Nat.ble N 7
    · rw [cond_false]; cases h3 : Nat.ble N 31
      · rw [cond_false]; cases h4 : Nat.ble N 127
        · rw [cond_false]; cases h5 : Nat.ble N 8191
          · rw [cond_false]; cases h6 : Nat.ble N 131071
            · rw [cond_false]; cases h7 : Nat.ble N 524287
              · rw [cond_false]; cases h8 : Nat.ble N 2147483647
                · rw [cond_false]; cases h9 : Nat.ble N 2305843009213693951
                  · rw [cond_false]
                  · rw [cond_true]; exact Nat.le_of_ble_eq_true h9
                · rw [cond_true]; exact Nat.le_of_ble_eq_true h8
              · rw [cond_true]; exact Nat.le_of_ble_eq_true h7
            · rw [cond_true]; exact Nat.le_of_ble_eq_true h6
          · rw [cond_true]; exact Nat.le_of_ble_eq_true h5
        · rw [cond_true]; exact Nat.le_of_ble_eq_true h4
      · rw [cond_true]; exact Nat.le_of_ble_eq_true h3
    · rw [cond_true]; exact Nat.le_of_ble_eq_true h2
  · rw [cond_true]; exact Nat.le_of_ble_eq_true h1

private theorem nextMers_le_of_mem {N q : ℕ} (hqN : N ≤ q)
    (hq : q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 ∨ q = 8191 ∨ q = 131071 ∨ q = 524287 ∨ q = 2147483647 ∨ 2305843009213693951 ≤ q) :
    nextMers N ≤ q := by
  unfold nextMers
  cases h1 : Nat.ble N 3
  · have := ble_false.mp h1; rw [cond_false]; cases h2 : Nat.ble N 7
    · have := ble_false.mp h2; rw [cond_false]; cases h3 : Nat.ble N 31
      · have := ble_false.mp h3; rw [cond_false]; cases h4 : Nat.ble N 127
        · have := ble_false.mp h4; rw [cond_false]; cases h5 : Nat.ble N 8191
          · have := ble_false.mp h5; rw [cond_false]; cases h6 : Nat.ble N 131071
            · have := ble_false.mp h6; rw [cond_false]; cases h7 : Nat.ble N 524287
              · have := ble_false.mp h7; rw [cond_false]; cases h8 : Nat.ble N 2147483647
                · have := ble_false.mp h8; rw [cond_false]; cases h9 : Nat.ble N 2305843009213693951
                  · rw [cond_false]; exact hqN
                  · rw [cond_true]; omega
                · rw [cond_true]; omega
              · rw [cond_true]; omega
            · rw [cond_true]; omega
          · rw [cond_true]; omega
        · rw [cond_true]; omega
      · rw [cond_true]; omega
    · rw [cond_true]; omega
  · rw [cond_true]; omega

private theorem mersenne_ge_nextMers {q N k : ℕ} (hq : q.Prime) (hqN : N ≤ q) (hk : q + 1 = 2 ^ k) :
    nextMers N ≤ q := by
  refine nextMers_le_of_mem hqN ?_
  by_cases h61 : 61 ≤ k
  · right; right; right; right; right; right; right; right
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) h61
    norm_num at this; omega
  · have hqeq : q = 2 ^ k - 1 := by omega
    rw [hqeq] at hq
    rcases mers_exp_valid k (by omega) hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hqeq <;> omega

-- Per-open-prime minChildFast lower bound.

private theorem align3_ge (step q1 : ℕ) : q1 ≤ align3 step q1 := by
  rw [align3_eq]
  cases Nat.beq (q1 % 3) 2
  · rw [cond_false]
    cases Nat.beq ((q1 + step) % 3) 2
    · rw [cond_false]; omega
    · rw [cond_true]; omega
  · rw [cond_true]

private theorem minChildFast_ge {N c : ℕ} {c3 : Bool} (hc : 0 < c) : N ≤ minChildFast N c c3 := by
  rw [minChildFast_eq]
  have hs2 : 0 < 2 * c := by omega
  have hq0 : N + 1 ≤ (N + 2 * c) / (2 * c) * (2 * c) := by
    have hdm := Nat.div_add_mod (N + 2 * c) (2 * c)
    have hlt := Nat.mod_lt (N + 2 * c) hs2
    rw [mul_comm] at hdm; omega
  cases c3
  · rw [cond_false]; omega
  · rw [cond_true]
    have h1 := align3_ge (2 * c) ((N + 2 * c) / (2 * c) * (2 * c))
    omega

private theorem align3_le {step q0 T : ℕ} (hstep : step % 3 ≠ 0) (hd : step ∣ T) (hd0 : step ∣ q0)
    (hle : q0 ≤ T) (hT3 : T % 3 = 2) : align3 step q0 ≤ T := by
  obtain ⟨a, rfl⟩ := hd0
  obtain ⟨b, rfl⟩ := hd
  have hs : 0 < step := by omega
  have hab : a ≤ b := Nat.le_of_mul_le_mul_left hle hs
  rw [align3_eq]
  cases h0 : Nat.beq (step * a % 3) 2
  · rw [cond_false]
    have h0' : step * a % 3 ≠ 2 := beq_false_iff.mp h0
    cases h1 : Nat.beq ((step * a + step) % 3) 2
    · rw [cond_false]
      have h1' : (step * a + step) % 3 ≠ 2 := beq_false_iff.mp h1
      have hba : a + 2 ≤ b := by
        by_contra hlt
        have : b = a ∨ b = a + 1 := by omega
        rcases this with rfl | rfl
        · exact h0' hT3
        · rw [mul_add, mul_one] at hT3; exact h1' hT3
      have hle2 := Nat.mul_le_mul_left step hba
      linarith
    · rw [cond_true]
      have hba : a + 1 ≤ b := by
        by_contra hlt
        have : b = a := by omega
        subst this; exact h0' hT3
      have hle1 := Nat.mul_le_mul_left step hba
      linarith
  · rw [cond_true]; exact hle

private theorem minChildFast_le {N c q : ℕ} {c3 : Bool} (hc : c.Prime) (hc2 : c ≠ 2)
    (hq : q.Prime) (hq2 : q ≠ 2) (hNq : N ≤ q) (hcd : c ∣ q + 1)
    (hc3q : c3 = true → q ≠ 3 ∧ ¬ 3 ∣ q + 1) :
    minChildFast N c c3 ≤ q := by
  have h2q : 2 ∣ q + 1 := by
    rcases hq.eq_two_or_odd with h | h
    · exact absurd h hq2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr hc2.symm
  have hs2d : 2 * c ∣ q + 1 := hcop.mul_dvd_of_dvd_of_dvd h2q hcd
  have hs2pos : 0 < 2 * c := by have := hc.pos; omega
  have hq0le : (N + 2 * c) / (2 * c) * (2 * c) ≤ q + 1 := by
    obtain ⟨m, hm⟩ := hs2d
    have hlt : (N + 2 * c) / (2 * c) ≤ m := by
      rw [Nat.div_le_iff_le_mul_add_pred hs2pos]; omega
    calc (N + 2 * c) / (2 * c) * (2 * c) ≤ m * (2 * c) := Nat.mul_le_mul_right _ hlt
      _ = q + 1 := by rw [hm, mul_comm]
  rw [minChildFast_eq]
  cases c3
  · rw [cond_false]; omega
  · rw [cond_true]
    obtain ⟨hq3, h3nq⟩ := hc3q rfl
    have hc3ne : c ≠ 3 := fun h => h3nq (h ▸ hcd)
    have hs2m3 : (2 * c) % 3 ≠ 0 := by
      intro h0
      have h3d : 3 ∣ 2 * c := Nat.dvd_of_mod_eq_zero h0
      rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3d with h32 | h3c
      · omega
      · exact hc3ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hc).mp h3c).symm
    have hq3m : (q + 1) % 3 = 2 := by
      have hqmod : q % 3 ≠ 0 := fun h0 =>
        hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (Nat.dvd_of_mod_eq_zero h0)).symm
      have hqmod2 : (q + 1) % 3 ≠ 0 := fun h0 => h3nq (Nat.dvd_of_mod_eq_zero h0)
      omega
    have hal := align3_le hs2m3 hs2d (dvd_mul_left (2 * c) _) hq0le hq3m
    omega

private theorem openRatioFast_eq (N : ℕ) (c3 : Bool) : ∀ (L : List (ℕ × ℕ)) (num den : ℕ),
    (openRatioFast N c3 L num den).1 = num * (L.map (fun e => minChildFast N e.1 c3 + 1)).prod ∧
    (openRatioFast N c3 L num den).2 = den * (L.map (fun e => minChildFast N e.1 c3 - 1)).prod
  | [], num, den => by simp [openRatioFast_nil]
  | e :: t, num, den => by
    rw [openRatioFast_cons]
    obtain ⟨h1, h2⟩ := openRatioFast_eq N c3 t (num * (minChildFast N e.1 c3 + 1)) (den * (minChildFast N e.1 c3 - 1))
    simp only [List.map_cons, List.prod_cons]
    exact ⟨by rw [h1]; ring, by rw [h2]; ring⟩

-- Section 5. The candidates.

private theorem pow_unique {N w a i : ℕ} (h1 : N < 2 ^ a * w) (h2 : 2 ^ a * w ≤ 2 * N)
    (h3 : N < 2 ^ i * w) (h4 : 2 ^ i * w < 2 * N) : 2 ^ a * w = 2 ^ i * w := by
  rcases Nat.lt_trichotomy a i with h | h | h
  · have h5 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt h))
    have e : 2 ^ (a + 1) * w = 2 * (2 ^ a * w) := by rw [pow_succ]; ring
    rw [Nat.succ_eq_add_one, e] at h5; omega
  · rw [h]
  · have h5 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt h))
    have e : 2 ^ (i + 1) * w = 2 * (2 ^ i * w) := by rw [pow_succ]; ring
    rw [Nat.succ_eq_add_one, e] at h5; omega

private theorem stepP_inv {N c pc w pw k : ℕ} (hpw : ∃ a, pw = 2 ^ a) (h1 : N < pw * w) (h2 : pw * w ≤ 2 * N)
    (hk : pc = 2 ^ k) (hk1 : pc ≤ c) (hk2 : c < 2 * pc) (hcw : c * w ≤ N) :
    (∃ a', stepP N (c * w) pc pw = 2 ^ a') ∧ N < stepP N (c * w) pc pw * (c * w) ∧
      stepP N (c * w) pc pw * (c * w) ≤ 2 * N := by
  obtain ⟨a, rfl⟩ := hpw
  subst hk
  have hka : k < a := by
    by_contra hge
    have h3 : 2 ^ a ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge)
    have h4 : 2 ^ a * w ≤ c * w := Nat.mul_le_mul_right w (h3.trans hk1)
    omega
  obtain ⟨b, rfl⟩ : ∃ b, a = k + (b + 1) := ⟨a - k - 1, by omega⟩
  have hdiv : 2 ^ (k + (b + 1)) / 2 ^ k = 2 ^ (b + 1) := by
    rw [pow_add]; exact Nat.mul_div_cancel_left _ (by positivity)
  have hlow : 2 ^ (k + (b + 1)) * w ≤ 2 ^ (b + 1) * (c * w) := by
    have e : 2 ^ (k + (b + 1)) * w = 2 ^ (b + 1) * (2 ^ k * w) := by rw [pow_add]; ring
    rw [e]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right w hk1)
  rw [stepP_eq, hdiv]
  cases hg : Nat.ble (2 ^ (b + 1) * (c * w)) (2 * N)
  · have hgt : 2 * N < 2 ^ (b + 1) * (c * w) := ble_false.mp hg
    have hhalf : 2 ^ (b + 1) / 2 = 2 ^ b := by rw [pow_succ]; exact Nat.mul_div_cancel _ (by norm_num)
    rw [cond_false, hhalf]
    refine ⟨⟨b, rfl⟩, ?_, ?_⟩
    · have e : 2 ^ (b + 1) * (c * w) = 2 * (2 ^ b * (c * w)) := by rw [pow_succ]; ring
      rw [e] at hgt; omega
    · have h5 : 2 ^ b * (c * w) ≤ 2 ^ b * (2 * 2 ^ k * w) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right w (Nat.le_of_lt hk2))
      have e : 2 ^ b * (2 * 2 ^ k * w) = 2 ^ (k + (b + 1)) * w := by rw [pow_add, pow_succ]; ring
      rw [e] at h5; exact h5.trans h2
  · rw [cond_true]; exact ⟨⟨b + 1, rfl⟩, lt_of_lt_of_le h1 hlow, Nat.le_of_ble_eq_true hg⟩

private theorem acc_sub_emitLeaf (N : ℕ) (c3 : Bool) (w pw : ℕ) (acc : List ℕ) (v : ℕ) (h : v ∈ acc) :
    v ∈ emitLeaf N c3 w pw acc := by
  rw [emitLeaf_eq]
  cases (Nat.blt N (pw * w) && Nat.blt (pw * w) (2 * N))
  · rw [cond_false]; exact h
  · rw [cond_true]
    cases cheapDead c3 (pw * w - 1)
    · rw [cond_false]; exact List.mem_cons_of_mem _ h
    · rw [cond_true]; exact h

private theorem emitLeaf_bounds (N : ℕ) (c3 : Bool) (w pw : ℕ) (acc : List ℕ) (v : ℕ)
    (h : v ∈ emitLeaf N c3 w pw acc) : v ∈ acc ∨ (N ≤ v ∧ v + 1 < 2 * N) := by
  rw [emitLeaf_eq] at h
  cases hb : (Nat.blt N (pw * w) && Nat.blt (pw * w) (2 * N))
  · rw [hb, cond_false] at h; exact Or.inl h
  · rw [hb, cond_true] at h
    rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at hb
    cases hd : cheapDead c3 (pw * w - 1)
    · rw [hd, cond_false] at h
      rcases List.mem_cons.mp h with rfl | h
      · right; omega
      · exact Or.inl h
    · rw [hd, cond_true] at h; exact Or.inl h

private theorem acc_sub_genInc (N : ℕ) (c3 : Bool) : ∀ (t : List (ℕ × ℕ)) (w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ acc → v ∈ genInc N c3 t w pw acc
  | [], w, pw, acc, v, h => by rw [genInc_nil]; exact acc_sub_emitLeaf N c3 w pw acc v h
  | e :: t, w, pw, acc, v, h => by
    rw [genInc_cons]
    cases Nat.ble (e.1 * w) N
    · rw [cond_false]; exact acc_sub_emitLeaf N c3 w pw acc v h
    · rw [cond_true]; exact acc_sub_genInc N c3 t _ _ _ v (acc_sub_genInc N c3 t w pw acc v h)

private theorem genInc_bounds (N : ℕ) (c3 : Bool) : ∀ (t : List (ℕ × ℕ)) (w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ genInc N c3 t w pw acc → v ∈ acc ∨ (N ≤ v ∧ v + 1 < 2 * N)
  | [], w, pw, acc, v, h => by rw [genInc_nil] at h; exact emitLeaf_bounds N c3 w pw acc v h
  | e :: t, w, pw, acc, v, h => by
    rw [genInc_cons] at h
    cases hb : Nat.ble (e.1 * w) N
    · rw [hb, cond_false] at h; exact emitLeaf_bounds N c3 w pw acc v h
    · rw [hb, cond_true] at h
      rcases genInc_bounds N c3 t _ _ _ v h with h | h
      · exact genInc_bounds N c3 t w pw acc v h
      · exact Or.inr h

private theorem mem_emitLeaf (N : ℕ) (c3 : Bool) (w pw : ℕ) (acc : List ℕ) {a T i : ℕ}
    (ha : pw = 2 ^ a) (h1 : N < pw * w) (h2 : pw * w ≤ 2 * N)
    (hT : T = 2 ^ i * w) (hNT : N < T) (hT2 : T < 2 * N) (hcd : cheapDead c3 (T - 1) = false) :
    T - 1 ∈ emitLeaf N c3 w pw acc := by
  have hEq : pw * w = T := by
    rw [ha, hT]; rw [ha] at h1 h2; rw [hT] at hNT hT2; exact pow_unique h1 h2 hNT hT2
  have hg : (Nat.blt N T && Nat.blt T (2 * N)) = true := by
    rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq]; exact ⟨hNT, hT2⟩
  rw [emitLeaf_eq, hEq, hg, cond_true, hcd, cond_false]
  exact List.mem_cons_self

private theorem mem_genInc (N : ℕ) (c3 : Bool) : ∀ (t : List (ℕ × ℕ)),
    (∀ e ∈ t, e.1.Prime ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2) →
    (t.map Prod.fst).Pairwise (· < ·) →
    ∀ (w pw : ℕ) (acc : List ℕ), (∃ a, pw = 2 ^ a) → N < pw * w → pw * w ≤ 2 * N →
    ∀ d : ℕ, d ∣ (t.map Prod.fst).prod → d * w ≤ N →
    ∀ (T i : ℕ), T = 2 ^ i * (d * w) → N < T → T < 2 * N →
    cheapDead c3 (T - 1) = false → T - 1 ∈ genInc N c3 t w pw acc
  | [], _, _, w, pw, acc, ⟨a, ha⟩, h1, h2, d, hd, _, T, i, hT, hNT, hT2, hcd => by
    rw [List.map_nil, List.prod_nil, Nat.dvd_one] at hd; subst hd; rw [one_mul] at hT
    rw [genInc_nil]
    exact mem_emitLeaf N c3 w pw acc ha h1 h2 hT hNT hT2 hcd
  | e :: t, hl, hsrt, w, pw, acc, hpw, h1, h2, d, hd, hle, T, i, hT, hNT, hT2, hcd => by
    have he := hl e List.mem_cons_self
    have ht : ∀ x ∈ t, x.1.Prime ∧ ∃ k, x.2 = 2 ^ k ∧ x.2 ≤ x.1 ∧ x.1 < 2 * x.2 :=
      fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.map_cons, List.pairwise_cons] at hsrt
    rw [genInc_cons]
    cases hg : Nat.ble (e.1 * w) N
    · rw [cond_false]
      have hgt : N < e.1 * w := ble_false.mp hg
      have hd1 : d = 1 := by
        by_contra hne
        have hd0 : d ≠ 0 := by rintro rfl; rw [zero_mul, mul_zero] at hT; omega
        obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
        have hqp : q ∣ ((e :: t).map Prod.fst).prod := hqd.trans hd
        obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff (Nat.Prime.prime hq)).mp hqp
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        have hyP := (hl y hy).1
        have hqe : q = y.1 := (Nat.prime_dvd_prime_iff_eq hq hyP).mp hqx
        subst hqe
        have hey : e.1 ≤ y.1 := by
          rcases List.mem_cons.mp hy with rfl | hyt
          · exact le_rfl
          · exact le_of_lt (hsrt.1 y.1 (List.mem_map.mpr ⟨y, hyt, rfl⟩))
        have hqd_le : y.1 ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hqd
        have := Nat.mul_le_mul_right w (hey.trans hqd_le)
        omega
      subst hd1; rw [one_mul] at hT
      obtain ⟨a, ha⟩ := hpw
      exact mem_emitLeaf N c3 w pw acc ha h1 h2 hT hNT hT2 hcd
    · rw [cond_true]
      have hcw_le : e.1 * w ≤ N := Nat.le_of_ble_eq_true hg
      rw [List.map_cons, List.prod_cons] at hd
      by_cases hcd' : e.1 ∣ d
      · obtain ⟨d', rfl⟩ := hcd'
        have hd' : d' ∣ (t.map Prod.fst).prod := Nat.dvd_of_mul_dvd_mul_left he.1.pos hd
        obtain ⟨k, hk, hk1, hk2⟩ := he.2
        obtain ⟨hpw', h1', h2'⟩ := stepP_inv hpw h1 h2 hk hk1 hk2 hcw_le
        refine mem_genInc N c3 t ht hsrt.2 (e.1 * w) (stepP N (e.1 * w) e.2 pw) _ hpw' h1' h2' d' hd' ?_ T i ?_ hNT hT2 hcd
        · have e2 : d' * (e.1 * w) = e.1 * d' * w := by ring
          rw [e2]; exact hle
        · rw [hT]; ring
      · have hcop : Nat.Coprime d e.1 := ((Nat.Prime.coprime_iff_not_dvd he.1).mpr hcd').symm
        rw [mul_comm] at hd
        have hd' : d ∣ (t.map Prod.fst).prod := Nat.Coprime.dvd_of_dvd_mul_right hcop hd
        have ih := mem_genInc N c3 t ht hsrt.2 w pw acc hpw h1 h2 d hd' hle T i hT hNT hT2 hcd
        exact acc_sub_genInc N c3 t _ _ _ _ ih

private theorem acc_sub_genZ (N : ℕ) (c3 : Bool) (OQ : List (ℕ × ℕ)) (S : ℕ) : ∀ (k w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ acc → v ∈ genZ N c3 OQ S k w pw acc
  | 0, _, _, _, _, h => h
  | k + 1, w, pw, acc, v, h => by
    rw [genZ_succ]
    cases (Nat.ble w N && !(Nat.beq (w * S % 625) 0))
    · rw [cond_false]; exact h
    · rw [cond_true]; exact acc_sub_genZ N c3 OQ S k _ _ _ v (acc_sub_genInc N c3 OQ w pw acc v h)

private theorem genZ_bounds (N : ℕ) (c3 : Bool) (OQ : List (ℕ × ℕ)) (S : ℕ) : ∀ (k w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ genZ N c3 OQ S k w pw acc → v ∈ acc ∨ (N ≤ v ∧ v + 1 < 2 * N)
  | 0, _, _, _, _, h => Or.inl h
  | k + 1, w, pw, acc, v, h => by
    rw [genZ_succ] at h
    cases hb : (Nat.ble w N && !(Nat.beq (w * S % 625) 0))
    · rw [hb, cond_false] at h; exact Or.inl h
    · rw [hb, cond_true] at h
      rcases genZ_bounds N c3 OQ S k _ _ _ v h with h | h
      · exact genInc_bounds N c3 OQ w pw acc v h
      · exact Or.inr h

private theorem mem_genZ (N : ℕ) (c3 : Bool) (OQ : List (ℕ × ℕ)) (S : ℕ)
    (hOQ : ∀ e ∈ OQ, e.1.Prime ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2)
    (hOQs : (OQ.map Prod.fst).Pairwise (· < ·)) :
    ∀ (k w pw : ℕ) (acc : List ℕ), (∃ a, pw = 2 ^ a) → N < pw * w → pw * w ≤ 2 * N →
    ∀ (j d : ℕ), j < k → d ∣ (OQ.map Prod.fst).prod → 5 ^ j * w * d ≤ N →
    ¬ 625 ∣ 5 ^ j * w * S →
    ∀ (T i : ℕ), T = 2 ^ i * (5 ^ j * w * d) → N < T → T < 2 * N →
    cheapDead c3 (T - 1) = false → T - 1 ∈ genZ N c3 OQ S k w pw acc
  | 0, _, _, _, _, _, _, _, _, hj, _, _, _, _, _, _, _, _, _ => absurd hj (Nat.not_lt_zero _)
  | k + 1, w, pw, acc, hpw, h1, h2, j, d, hj, hd, hle, hled, T, i, hT, hNT, hT2, hcd => by
    have hd0 : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · rw [h0, mul_zero, mul_zero] at hT; omega
      · exact h0
    have hw0 : 0 < w := by
      rcases Nat.eq_zero_or_pos w with h0 | h0
      · rw [h0, mul_zero, zero_mul, mul_zero] at hT; omega
      · exact h0
    have hzj : 0 < 5 ^ j := by positivity
    have hwN : w ≤ N := by
      have h3 : w ≤ 5 ^ j * w := Nat.le_mul_of_pos_left w hzj
      exact (h3.trans (Nat.le_mul_of_pos_right _ hd0)).trans hle
    have hguard : (Nat.ble w N && !(Nat.beq (w * S % 625) 0)) = true := by
      rw [Bool.and_eq_true, Bool.not_eq_true', beq_false_iff]
      refine ⟨Nat.ble_eq_true_of_le hwN, fun h0 => hled ?_⟩
      have e : 5 ^ j * w * S = 5 ^ j * (w * S) := by ring
      rw [e]; exact Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero h0) _
    rw [genZ_succ, hguard, cond_true]
    rcases j with _ | j
    · rw [pow_zero, one_mul] at hle hT
      have hm := mem_genInc N c3 OQ hOQ hOQs w pw acc hpw h1 h2 d hd (by rw [mul_comm]; exact hle) T i
        (by rw [hT]; ring) hNT hT2 hcd
      exact acc_sub_genZ N c3 OQ S k _ _ _ _ hm
    · have h5w : 5 * w ≤ N := by
        have h3 : 5 * w ≤ 5 ^ (j + 1) * w :=
          Nat.mul_le_mul_right w (by rw [pow_succ]; exact Nat.le_mul_of_pos_left 5 (by positivity))
        exact (h3.trans (Nat.le_mul_of_pos_right _ hd0)).trans hle
      obtain ⟨hpw', h1', h2'⟩ := stepP_inv hpw h1 h2 (c := 5) (pc := 4) (k := 2) (by norm_num) (by norm_num) (by norm_num) h5w
      refine mem_genZ N c3 OQ S hOQ hOQs k (5 * w) (stepP N (5 * w) 4 pw) _ hpw' h1' h2' j d (by omega) hd ?_ ?_ T i ?_ hNT hT2 hcd
      · have e : 5 ^ j * (5 * w) * d = 5 ^ (j + 1) * w * d := by rw [pow_succ]; ring
        rw [e]; exact hle
      · have e : 5 ^ j * (5 * w) * S = 5 ^ (j + 1) * w * S := by rw [pow_succ]; ring
        rw [e]; exact hled
      · rw [hT, pow_succ]; ring

private theorem cand_mem {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {c3 : Bool}
    {F : List ℕ} {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (b : Base P X N PN fu c3 F OQ S Pi)
    (hcl : ∀ p ∈ P, p < N → p ∈ X) {p : ℕ} (hp : p ∈ P) (hpN : ¬ p < N) (hp2 : p + 1 < 2 * N)
    (hpX : p ∉ X) : p ∈ genZ N c3 OQ S 4 1 (2 * PN) [] := by
  have hpp := (C.hP p hp).1
  have hp2' := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2'
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by rintro rfl; rw [mul_zero] at hiu; omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 5 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 5 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 5 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ OQ.map Prod.fst := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2' hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    have hop : c ∈ opens X := mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr (fun e => C.hc313 p hp (e ▸ hcp)),
      fun x hx hcx => hpX ((C.s3 c hc hc2 hcz p hp x (b.xP x hx) hcp hcx) ▸ hx)⟩
    obtain ⟨e, he, hec⟩ := b.op c hop
    exact List.mem_map.mpr ⟨e, he, hec⟩
  have hdD : d ∣ (OQ.map Prod.fst).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hjdvd : 5 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 4 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 5 (by omega : 4 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hpw : p + 1 = 2 ^ i * (5 ^ j * 1 * d) := by rw [hiu, hjd]; ring
  have hwN : 5 ^ j * 1 * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (5 ^ j * 1 * d) ≤ 2 ^ i * (5 ^ j * 1 * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hled : ¬ 625 ∣ 5 ^ j * 1 * S := fun h2 => by
    rw [mul_one, b.hS] at h2
    have h3 : 5 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd b.xP b.nd (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  obtain ⟨kp, hkp⟩ := b.pn
  have hOQ : ∀ e ∈ OQ, e.1.Prime ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2 := fun e he =>
    ⟨(C.hP e.1 (b.xP e.1 (b.oq e he).1)).1, (b.oq e he).2⟩
  have hcd : cheapDead c3 ((p + 1) - 1) = false := by
    rw [Nat.add_sub_cancel]
    exact not_cheapDead hpp (fun hc3t => b.hc3 hc3t p hp hpX)
  have hm := mem_genZ N c3 OQ S hOQ b.oqs 4 1 (2 * PN) [] ⟨kp + 1, by rw [hkp, pow_succ]; ring⟩
    (by have := b.pn2; omega) (by have := b.pn1; omega) j d hjL hdD hwN hled (p + 1) i hpw (by omega) hp2 hcd
  simpa only [Nat.add_sub_cancel] using hm

private theorem live_of_mem {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {c3 : Bool}
    {F : List ℕ} {OQ : List (ℕ × ℕ)} {S Pi p : ℕ} (b : Base P X N PN fu c3 F OQ S Pi)
    (hp : p ∈ P) (hp2 : p + 1 < 2 * N) (hd : deadFast fu c3 F p = true) : p ∈ X := by
  by_contra hpX
  rw [deadFast_eq, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at hd
  rcases hd with hc3 | hb | hm | hc
  · rw [Bool.and_eq_true, Bool.not_eq_true', beq_false_iff] at hc3
    obtain ⟨hp3, h3np⟩ := b.hc3 hc3.1 p hp hpX
    have hpp := (C.hP p hp).1
    have hp0 : p % 3 ≠ 0 := fun h0 =>
      hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    have hp2' : (p + 1) % 3 ≠ 0 := fun h0 => h3np (Nat.dvd_of_mod_eq_zero h0)
    omega
  · exact C.hz ((Nat.eq_of_beq_eq_true hb) ▸ hp)
  · exact hpX (b.fX p ((memB_iff p F).mp hm))
  · have hfu := b.hfu
    have hnf := not_fermat (fu := fu) (C.hP p hp).1 (by omega)
    rw [hnf] at hc; exact absurd hc (by simp)

-- Section 6. The two contradictions.

private theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {c3 : Bool}
    {F : List ℕ} {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (b : Base P X N PN fu c3 F OQ S Pi)
    (hchk : upOkA Pi S = true) : False := by
  have hXP := b.xP
  have hXn := b.nd
  rw [upOkA_eq, b.hPi, b.hS, Nat.ble_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha; exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 625 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 626 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 625 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (1250 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (626 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (626 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 626 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

private theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 626 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 625 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h; exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]; field_simp; rw [pow_succ] at hcast; linarith

private theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast; field_simp

private theorem list_div_prod (f : ℕ → ℕ) : ∀ (l : List ℕ), (∀ x ∈ l, 2 ≤ f x) →
    (l.map (fun x => ((f x : ℚ) + 1) / ((f x : ℚ) - 1))).prod =
      ((l.map (fun x => f x + 1)).prod : ℚ) / ((l.map (fun x => f x - 1)).prod : ℚ)
  | [], _ => by simp
  | a :: t, h => by
    have ha : 2 ≤ f a := h a List.mem_cons_self
    have hsub : ((f a - 1 : ℕ) : ℚ) = (f a : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have ha0 : (0 : ℚ) < (f a : ℚ) - 1 := by
      have : (2 : ℚ) ≤ f a := by exact_mod_cast ha
      linarith
    have ht := list_div_prod f t (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have ht0 : (0 : ℚ) < ((t.map (fun x => f x - 1)).prod : ℚ) := by
      exact_mod_cast List.prod_pos fun y hy => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        have := h x (List.mem_cons_of_mem _ hx); omega
    rw [List.map_cons, List.prod_cons, ht, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    push_cast; rw [hsub]; field_simp

private theorem final_ineq {S Pi N M r A B : ℕ} (hN : 5 ≤ N) (hM : 5 ≤ M) (hPi : 0 < Pi) (hB : 0 < B)
    (h : C_NUM * S * (A * ((N + 1) ^ r * (M + 1))) <
      C_DEN * Pi * (B * ((N - 1) ^ r * (M - 3)))) :
    (1 + 1 / (2 : ℚ) ^ 64) * (626 / 625) * ((S : ℚ) / Pi) * (((A : ℚ) / B) *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ r * (((M : ℚ) + 1) / ((M : ℚ) - 3))) < 2 := by
  have hcn : C_NUM = (2 ^ 64 + 1) * 626 := by decide
  have hcd : C_DEN = 1250 * 2 ^ 64 := by decide
  rw [hcn, hcd] at h
  have hN1 : ((N - 1 : ℕ) : ℚ) = (N : ℚ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hM3 : ((M - 3 : ℕ) : ℚ) = (M : ℚ) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  rw [hN1, hM3] at hq
  have hN5q : (5 : ℚ) ≤ N := by exact_mod_cast hN
  have hM5q : (5 : ℚ) ≤ M := by exact_mod_cast hM
  have hNpos : (0 : ℚ) < (N : ℚ) - 1 := by linarith
  have hMpos : (0 : ℚ) < (M : ℚ) - 3 := by linarith
  have hPipos : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hBpos : (0 : ℚ) < B := by exact_mod_cast hB
  have hden : (0 : ℚ) < (2 : ℚ) ^ 64 * 625 * Pi * ((N : ℚ) - 1) ^ r * ((M : ℚ) - 3) * B := by positivity
  have e : (1 + 1 / (2 : ℚ) ^ 64) * (626 / 625) * ((S : ℚ) / Pi) * (((A : ℚ) / B) *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ r * (((M : ℚ) + 1) / ((M : ℚ) - 3))) =
      (((2 : ℚ) ^ 64 + 1) * 626 * S * (A * (((N : ℚ) + 1) ^ r * ((M : ℚ) + 1)))) /
        ((2 : ℚ) ^ 64 * 625 * Pi * ((N : ℚ) - 1) ^ r * ((M : ℚ) - 3) * B) := by
    rw [div_pow]; field_simp
  rw [e, div_lt_iff₀ hden]
  linarith

private theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {winN lowN PN fu : ℕ} {c3 : Bool}
    {F : List ℕ} {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (b : Base P X winN PN fu c3 F OQ S Pi)
    (hcl : ∀ p ∈ P, p < lowN → p ∈ X) (hchk : lowOkFast OQ S Pi lowN c3 = true) : False := by
  have hXP := b.xP
  have hXn := b.nd
  rw [lowOkFast_eq] at hchk
  cases hN5b : Nat.ble 5 lowN
  · rw [hN5b, cond_false] at hchk; exact absurd hchk (by simp)
  rw [hN5b, cond_true] at hchk
  have hN5 : 5 ≤ lowN := Nat.le_of_ble_eq_true hN5b
  dsimp only at hchk
  rw [Nat.blt_eq] at hchk
  let r := ledgerLeftA S
  let M := nextMers lowN
  obtain ⟨hnum, hden⟩ := openRatioFast_eq lowN c3 OQ 1 1
  rw [one_mul] at hnum hden
  change C_NUM * S * ((openRatioFast lowN c3 OQ 1 1).1 * ((lowN + 1) ^ r * (M + 1))) <
    C_DEN * Pi * ((openRatioFast lowN c3 OQ 1 1).2 * ((lowN - 1) ^ r * (M - 3))) at hchk
  rw [hnum, hden] at hchk
  have hMge : lowN ≤ M := nextMers_ge lowN
  have hM5 : 5 ≤ M := le_trans hN5 hMge
  classical
  obtain ⟨g, hg⟩ := exists_child ({5} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({5} : Finset ℕ) → c ≠ 5 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), lowN ≤ q := fun q hq => by
    by_contra hlt; exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 5 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1; rw [h1] at this; exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq); have := hc.two_le; omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq); exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by rw [← hRdef] at hq; exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by rw [← hRdef] at hq; exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ OQ.map Prod.fst := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX; exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    have hop : g q ∈ opens X := mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr (fun e => C.hc313 q hqP (e ▸ (hg q).1)),
      fun x hx hcx => hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)⟩
    obtain ⟨e, he, hec⟩ := b.op _ hop
    exact List.mem_map.mpr ⟨e, he, hec⟩
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((lowN : ℚ) + 1) / ((lowN : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hBN1 : (1 : ℚ) ≤ ((lowN : ℚ) + 1) / ((lowN : ℚ) - 1) := by
    have : (5 : ℚ) ≤ lowN := by exact_mod_cast hN5
    rw [le_div_iff₀ (by linarith)]; linarith
  let mc := fun c : ℕ => minChildFast lowN c c3
  have hmc_ge : ∀ c ∈ OQ.map Prod.fst, lowN ≤ mc c := fun c hc => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
    exact minChildFast_ge (C.hP e.1 (hXP e.1 (b.oq e he).1)).1.pos
  have hmc_ge2 : ∀ c, 0 < c → 2 ≤ mc c := fun c hc => le_trans (by omega) (minChildFast_ge hc)
  have hprodA_le : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      ∏ q ∈ R.filter (fun q => g q ≠ 1), (((mc (g q) : ℚ) + 1) / ((mc (g q) : ℚ) - 1)) := by
    refine Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1) (fun q hq => ?_)
    obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp hq
    obtain ⟨hc, hc2, -, -, -⟩ := hgp q (hRP q hqR) h1
    have hle := minChildFast_le hc hc2 (C.hP q (hRP q hqR)).1 (C.hP q (hRP q hqR)).2
      (hQN q (hRQ q hqR)) (hg q).1
      (fun hc3t => b.hc3 hc3t q (hRP q hqR) (hQX q (hRQ q hqR)))
    exact B_anti (hmc_ge2 _ hc.pos) hle
  have hprodA_img : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((mc (g q) : ℚ) + 1) / ((mc (g q) : ℚ) - 1)) =
      ∏ c ∈ (R.filter (fun q => g q ≠ 1)).image g, (((mc c : ℚ) + 1) / ((mc c : ℚ) - 1)) := by
    rw [Finset.prod_image]
    intro q hq q' hq' he
    obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
    obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
    obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
    exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hsubA : (R.filter (fun q => g q ≠ 1)).image g ⊆ (OQ.map Prod.fst).toFinset := by
    intro c hc
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp hq
    exact List.mem_toFinset.mpr (hA q hqR h1)
  have hprodA_sub : ∏ c ∈ (R.filter (fun q => g q ≠ 1)).image g, (((mc c : ℚ) + 1) / ((mc c : ℚ) - 1)) ≤
      ∏ c ∈ (OQ.map Prod.fst).toFinset, (((mc c : ℚ) + 1) / ((mc c : ℚ) - 1)) := by
    refine Finset.prod_le_prod_of_subset_of_one_le hsubA (fun c hc => ?_) (fun c hc _ => ?_)
    · have h2 : (2 : ℚ) ≤ mc c := by exact_mod_cast le_trans (by omega) (hmc_ge c (List.mem_toFinset.mp (hsubA hc)))
      exact div_nonneg (by linarith) (by linarith)
    · have h2 : (2 : ℚ) ≤ mc c := by exact_mod_cast le_trans (by omega) (hmc_ge c (List.mem_toFinset.mp hc))
      rw [le_div_iff₀ (by linarith)]; linarith
  have hOQ_pos : ∀ c ∈ OQ.map Prod.fst, 2 ≤ mc c := fun c hc => le_trans (by omega) (hmc_ge c hc)
  have hprodA_list : ∏ c ∈ (OQ.map Prod.fst).toFinset, (((mc c : ℚ) + 1) / ((mc c : ℚ) - 1)) ≤
      ((OQ.map (fun e => mc e.1 + 1)).prod : ℚ) / ((OQ.map (fun e => mc e.1 - 1)).prod : ℚ) := by
    have h1 : ∏ c ∈ (OQ.map Prod.fst).toFinset, (((mc c : ℚ) + 1) / ((mc c : ℚ) - 1)) ≤
        ((OQ.map Prod.fst).map (fun c => ((mc c : ℚ) + 1) / ((mc c : ℚ) - 1))).prod := by
      have : ∀ l : List ℕ, (∀ x ∈ l, 2 ≤ mc x) →
          ∏ c ∈ l.toFinset, (((mc c : ℚ) + 1) / ((mc c : ℚ) - 1)) ≤
            (l.map (fun c => ((mc c : ℚ) + 1) / ((mc c : ℚ) - 1))).prod := by
        intro l hl
        induction l with
        | nil => simp
        | cons a t ih =>
          rw [List.toFinset_cons, List.map_cons, List.prod_cons]
          have ha2 : (2 : ℚ) ≤ mc a := by exact_mod_cast hl a List.mem_cons_self
          have ha1 : (1 : ℚ) ≤ ((mc a : ℚ) + 1) / ((mc a : ℚ) - 1) := by
            rw [le_div_iff₀ (by linarith)]; linarith
          have ht := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
          by_cases h : a ∈ t.toFinset
          · rw [Finset.insert_eq_of_mem h]
            have htn : (0 : ℚ) ≤ (t.map (fun c => ((mc c : ℚ) + 1) / ((mc c : ℚ) - 1))).prod :=
              List.prod_nonneg fun y hy => by
                obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
                have : (2 : ℚ) ≤ mc x := by exact_mod_cast hl x (List.mem_cons_of_mem _ hx)
                exact div_nonneg (by linarith) (by linarith)
            calc _ ≤ (t.map _).prod := ht
              _ = 1 * (t.map _).prod := (one_mul _).symm
              _ ≤ _ := mul_le_mul_of_nonneg_right ha1 htn
          · rw [Finset.prod_insert h]
            exact mul_le_mul_of_nonneg_left ht (by linarith)
      exact this (OQ.map Prod.fst) hOQ_pos
    rw [list_div_prod mc (OQ.map Prod.fst) hOQ_pos, List.map_map, List.map_map] at h1
    exact h1
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      ((OQ.map (fun e => mc e.1 + 1)).prod : ℚ) / ((OQ.map (fun e => mc e.1 - 1)).prod : ℚ) :=
    hprodA_le.trans (hprodA_img.le.trans (hprodA_sub.trans hprodA_list))
  have hledB : ¬ 625 ∣
      5 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 5 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card ≤ r :=
    ledger_spec (b.hS ▸ hledB)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ (((lowN : ℚ) + 1) / ((lowN : ℚ) - 1)) ^ r := by
    have h1 : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1),
        (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        (((lowN : ℚ) + 1) / ((lowN : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
    exact h1.trans (pow_le_pow_right₀ hBN1 hcardB)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 5 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 5 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((M : ℚ) + 1) / ((M : ℚ) - 3) := by
    refine tail_bound _ _ M rfl (by omega)
      (fun q hq => by
        obtain ⟨k, hk⟩ := hpow q hq
        have hqR := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
        exact mersenne_ge_nextMers (C.hP q (hRP q hqR)).1 (hQN q (hRQ q hqR)) hk)
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this; omega
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 5 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hA0 : (0 : ℚ) ≤ ((OQ.map (fun e => mc e.1 + 1)).prod : ℚ) / ((OQ.map (fun e => mc e.1 - 1)).prod : ℚ) := by
    positivity
  have hB0 : (0 : ℚ) ≤ (((lowN : ℚ) + 1) / ((lowN : ℚ) - 1)) ^ r := pow_nonneg (le_trans zero_le_one hBN1) r
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((OQ.map (fun e => mc e.1 + 1)).prod : ℚ) / ((OQ.map (fun e => mc e.1 - 1)).prod : ℚ)) *
        (((lowN : ℚ) + 1) / ((lowN : ℚ) - 1)) ^ r * (((M : ℚ) + 1) / ((M : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (mul_le_mul hprodA hprodB ?_ hA0) hprodC ?_ (mul_nonneg hA0 hB0)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x; rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hDenPos : 0 < (OQ.map (fun e => mc e.1 - 1)).prod :=
    List.prod_pos fun y hy => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
      have := hOQ_pos e.1 (List.mem_map.mpr ⟨e, he, rfl⟩); omega
  have hfin := final_ineq hN5 hM5 (b.hPi ▸ hPipos) hDenPos hchk
  rw [b.hS, b.hPi] at hfin
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 64 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have h1 : (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) ≤ (1 + 1 / (2 : ℚ) ^ 64) * (626 / 625) :=
    mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
  have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
      (succProd X : ℚ) / (X.prod : ℚ) *
        ((((OQ.map (fun e => mc e.1 + 1)).prod : ℚ) / ((OQ.map (fun e => mc e.1 - 1)).prod : ℚ)) *
          (((lowN : ℚ) + 1) / ((lowN : ℚ) - 1)) ^ r * (((M : ℚ) + 1) / ((M : ℚ) - 3))) :=
    mul_le_mul_of_nonneg_left hQle hSq
  have hchain := mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
  rw [hbal] at hchain
  linarith

-- Section 7. The search is sound.

private theorem win_of_inv {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {c3 : Bool}
    {F : List ℕ} {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (hN : 1 ≤ N) (i : Inv P X N PN fu c3 F OQ S Pi) :
    Win P X N N PN fu c3 F OQ S Pi (isort (genZ N c3 OQ S 4 1 (2 * PN) [])) := by
  have hbnd : ∀ v ∈ isort (genZ N c3 OQ S 4 1 (2 * PN) []), N ≤ v ∧ v + 1 < 2 * N := fun v hv => by
    rcases genZ_bounds N c3 OQ S _ _ _ _ v ((mem_isort _ v).mp hv) with h | h
    · exact absurd h List.not_mem_nil
    · exact h
  refine ⟨i.base, fun p hp hp2 => ?_, fun x hx => ?_, fun v hv hvX => i.fge v hvX (hbnd v hv).1,
    hbnd, i.cl, sorted_isort _, le_rfl, by omega, i.oqlt⟩
  · by_cases hpN : p < N
    · exact Or.inl (i.cl p hp hpN)
    · by_cases hpX : p ∈ X
      · exact Or.inl hpX
      · exact Or.inr ((mem_isort _ p).mpr (cand_mem C i.base i.cl hp hpN hp2 hpX))
  · by_cases hxN : N ≤ x
    · exact Or.inl (i.fge x hx hxN)
    · right; omega

private theorem adv_inv {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {winN lowN PN fu : ℕ} {c3 : Bool}
    {F : List ℕ} {OQ : List (ℕ × ℕ)} {S Pi : ℕ} {l : List ℕ} (hN : 1 ≤ winN)
    (w : Win P X winN lowN PN fu c3 F OQ S Pi l) (hall : ∀ v ∈ l, deadFast fu c3 F v = true) :
    Inv P X (advN winN) (advP PN (advN winN)) (advFu fu (advN winN)) c3 (keepGe (advN winN) F) OQ S Pi := by
  have b := w.base
  obtain ⟨kp, hkp⟩ := b.pn
  have hp1 := b.pn1
  have hp2 := b.pn2
  have hf := b.hfu
  rw [advN_eq]
  refine ⟨⟨b.xP, b.nd, b.hS, b.hPi, b.oq, b.oqs, b.op, fun x hx => b.fX x ((mem_keepGe _ F x).mp hx).1,
    ?_, ?_, ?_, ?_, b.hc3⟩, fun p hp hpN => ?_, fun x hx hxN => ?_,
    fun e he => lt_of_lt_of_le (w.oqlt e he) w.hlow2⟩
  · rw [advP_eq]
    cases Nat.ble (2 * PN) (2 * winN - 1)
    · rw [cond_false]; exact ⟨kp, hkp⟩
    · rw [cond_true]; exact ⟨kp + 1, by rw [hkp, pow_succ]; ring⟩
  · rw [advP_eq]
    cases hb : Nat.ble (2 * PN) (2 * winN - 1)
    · rw [cond_false]; omega
    · rw [cond_true]; exact Nat.le_of_ble_eq_true hb
  · rw [advP_eq]
    cases hb : Nat.ble (2 * PN) (2 * winN - 1)
    · rw [cond_false]; exact ble_false.mp hb
    · rw [cond_true]; omega
  · rw [advFu_eq]
    cases hb : Nat.ble (2 * (2 * winN - 1)) (256 ^ fu)
    · rw [cond_false, pow_succ]; omega
    · rw [cond_true]; exact Nat.le_of_ble_eq_true hb
  · rcases w.cov p hp (by omega) with h | h
    · exact h
    · exact live_of_mem C b hp (by omega) (hall p h)
  · rcases w.xb x hx with h | h
    · exact (mem_keepGe _ F x).mpr ⟨h, hxN⟩
    · omega

private theorem incl_win {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {winN lowN PN fu : ℕ} {c3 : Bool}
    {F : List ℕ} {OQ : List (ℕ × ℕ)} {S Pi : ℕ} {pre r : List ℕ} {y : ℕ}
    (w : Win P X winN lowN PN fu c3 F OQ S Pi (pre ++ y :: r))
    (hpre : ∀ v ∈ pre, deadFast fu c3 F v = true) (hy : deadFast fu c3 F y = false) (hyP : y ∈ P) :
    Win P (y :: X) winN (y + 1) PN fu (c3 || Nat.beq ((y + 1) % 3) 0) F
      (consO y PN (keepO (y + 1) OQ)) ((y + 1) * S) (y * Pi)
      (keepR y (Nat.gcd (y + 1) Pi) ((y + 1) * S) r) := by
  have b := w.base
  have hyl : y ∈ pre ++ y :: r := List.mem_append.mpr (Or.inr List.mem_cons_self)
  have hrl : ∀ v ∈ r, v ∈ pre ++ y :: r := fun v hv => List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hv))
  obtain ⟨hyN, hy2⟩ := w.lb y hyl
  have hyX : y ∉ X := fun hm => by
    have hF := w.lX y hyl hm
    rw [deadFast_eq, (memB_iff y F).mpr hF, Bool.true_or, Bool.or_true, Bool.or_true] at hy
    exact absurd hy (by simp)
  have hsr : (y :: r).Pairwise (· < ·) := (List.pairwise_append.mp w.srt).2.1
  rw [List.pairwise_cons] at hsr
  have hXP' : ∀ x ∈ y :: X, x ∈ P := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hyP
    · exact b.xP x hx
  have hnd' : (y :: X).Nodup := List.nodup_cons.mpr ⟨hyX, b.nd⟩
  have hS' : (y + 1) * S = succProd (y :: X) := by rw [succProd_cons, b.hS]
  obtain ⟨kp, hkp⟩ := b.pn
  have hp1 := b.pn1
  have hp2 := b.pn2
  have hlow_y : winN ≤ y := le_trans w.hlow hyN
  refine ⟨⟨hXP', hnd', hS', by rw [List.prod_cons, b.hPi], fun e he => ?_, ?_, fun c hc => ?_,
    fun x hx => List.mem_cons_of_mem _ (b.fX x hx), b.pn, b.pn1, b.pn2, b.hfu, ?_⟩,
    fun p hp hpb => ?_, fun x hx => ?_, fun v hv hvX => ?_, fun v hv => ?_, fun p hp hpv => ?_,
    sorted_keepR _ _ _ r hsr.2, by omega, by omega, fun e he => ?_⟩
  · rw [consO_eq] at he
    cases hcl : isClosed y
    · rw [hcl, cond_false] at he
      rcases (mem_snocO _ _ e).mp he with he | rfl
      · have h1 := ((mem_keepO _ OQ e).mp he).1
        exact ⟨List.mem_cons_of_mem _ (b.oq e h1).1, (b.oq e h1).2⟩
      · refine ⟨List.mem_cons_self, ?_⟩
        cases hb : Nat.ble (2 * PN) y
        · rw [cond_false]; exact ⟨kp, hkp, by omega, by have := ble_false.mp hb; omega⟩
        · rw [cond_true]; have := Nat.le_of_ble_eq_true hb
          exact ⟨kp + 1, by rw [hkp, pow_succ]; ring, this, by omega⟩
    · rw [hcl, cond_true] at he
      have h1 := ((mem_keepO _ OQ e).mp he).1
      exact ⟨List.mem_cons_of_mem _ (b.oq e h1).1, (b.oq e h1).2⟩
  · rw [consO_eq]
    cases isClosed y
    · rw [cond_false]
      exact sorted_snocO _ _ (sorted_keepO (y + 1) OQ b.oqs)
        (fun x hx => lt_of_lt_of_le (w.oqlt x ((mem_keepO _ OQ x).mp hx).1) hyN)
    · rw [cond_true]; exact sorted_keepO (y + 1) OQ b.oqs
  · obtain ⟨hcm, hcc, hcd⟩ := mem_opens_iff.mp hc
    rw [consO_eq]
    rcases List.mem_cons.mp hcm with rfl | hcX
    · rw [hcc, cond_false]
      exact ⟨_, (mem_snocO _ _ _).mpr (Or.inr rfl), rfl⟩
    · have hop : c ∈ opens X :=
        mem_opens_iff.mpr ⟨hcX, hcc, fun x hx => hcd x (List.mem_cons_of_mem _ hx)⟩
      obtain ⟨e, he, hec⟩ := b.op c hop
      have hk : e ∈ keepO (y + 1) OQ :=
        (mem_keepO _ OQ e).mpr ⟨he, by rw [hec]; exact hcd y List.mem_cons_self⟩
      cases isClosed y
      · rw [cond_false]; exact ⟨e, (mem_snocO _ _ e).mpr (Or.inl hk), hec⟩
      · rw [cond_true]; exact ⟨e, hk, hec⟩
  · intro hc3' q hq hqX'
    have hqX : q ∉ X := fun h => hqX' (List.mem_cons_of_mem _ h)
    have hqy : q ≠ y := fun h => hqX' (h ▸ List.mem_cons_self)
    rw [Bool.or_eq_true] at hc3'
    rcases hc3' with hc3t | h3y
    · exact b.hc3 hc3t q hq hqX
    · have h3dy : 3 ∣ y + 1 := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h3y)
      have h3P : 3 ∈ P := C.s1 3 Nat.prime_three (by decide) (by decide) y hyP h3dy
      have h3y' : 3 < y := by
        have := two_mul_le Nat.prime_three (by decide) (C.hP y hyP).1 (C.hP y hyP).2 h3dy; omega
      have h3X : 3 ∈ X := by
        rcases w.cov 3 h3P (by omega) with h | h
        · exact h
        · rcases List.mem_append.mp h with h | h
          · exact live_of_mem C b h3P (by omega) (hpre 3 h)
          · rcases List.mem_cons.mp h with he | h
            · omega
            · have := hsr.1 3 h; omega
      refine ⟨fun hq3 => hqX (hq3 ▸ h3X), fun h3q =>
        hqy (C.s3 3 Nat.prime_three (by decide) (by decide) q hq y hyP h3q h3dy)⟩
  · rcases w.cov p hp hpb with h | h
    · exact Or.inl (List.mem_cons_of_mem _ h)
    · rcases List.mem_append.mp h with h | h
      · exact Or.inl (List.mem_cons_of_mem _ (live_of_mem C b hp hpb (hpre p h)))
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inl List.mem_cons_self
        · by_cases hpy : p = y
          · exact Or.inl (hpy ▸ List.mem_cons_self)
          · by_cases hpX : p ∈ X
            · exact Or.inl (List.mem_cons_of_mem _ hpX)
            · right
              refine (mem_keepR _ _ _ r p).mpr ⟨h, hpy, ?_, fun hd => ?_⟩
              · by_contra hg
                obtain ⟨c, hc, hcg⟩ := Nat.exists_prime_and_dvd hg
                have hcp : c ∣ p + 1 := hcg.trans (Nat.gcd_dvd_left _ _)
                have hcy : c ∣ y + 1 := (hcg.trans (Nat.gcd_dvd_right _ _)).trans (Nat.gcd_dvd_left _ _)
                have hcPi : c ∣ X.prod := by
                  rw [← b.hPi]
                  exact (hcg.trans (Nat.gcd_dvd_right _ _)).trans (Nat.gcd_dvd_right _ _)
                obtain ⟨x, hx, hcx⟩ := (Prime.dvd_prod_iff (Nat.Prime.prime hc)).mp hcPi
                have hxP := b.xP x hx
                have hcx' : c = x := (Nat.prime_dvd_prime_iff_eq hc (C.hP x hxP).1).mp hcx
                have hcP : c ∈ P := hcx' ▸ hxP
                exact hpy (C.s3 c hc (C.hP c hcP).2 (fun hz => C.hz (hz ▸ hcP)) p hp y hyP hcp hcy)
              · have h4 := prod_mul_dvd hXP' hnd' (T := {p}) (Finset.singleton_subset_iff.mpr hp)
                  (fun q hq => by
                    rw [Finset.mem_singleton.mp hq]
                    exact fun hm => (List.mem_cons.mp hm).elim hpy hpX)
                rw [Finset.prod_singleton, ← hS'] at h4
                exact C.led (hd.trans h4)
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inr hy2
    · exact w.xb x hx
  · obtain ⟨hvr, hvy, -, -⟩ := (mem_keepR _ _ _ r v).mp hv
    rcases List.mem_cons.mp hvX with h | h
    · exact absurd h hvy
    · exact w.lX v (hrl v hvr) h
  · have hvr := ((mem_keepR _ _ _ r v).mp hv).1
    exact ⟨hsr.1 v hvr, (w.lb v (hrl v hvr)).2⟩
  · rcases w.cov p hp (by omega) with h | h
    · exact List.mem_cons_of_mem _ h
    · rcases List.mem_append.mp h with h | h
      · exact List.mem_cons_of_mem _ (live_of_mem C b hp (by omega) (hpre p h))
      · rcases List.mem_cons.mp h with rfl | h
        · exact List.mem_cons_self
        · have := hsr.1 p h; omega
  · rw [consO_eq] at he
    cases hcl : isClosed y
    · rw [hcl, cond_false] at he
      rcases (mem_snocO _ _ e).mp he with he | rfl
      · exact lt_of_lt_of_le (w.oqlt e ((mem_keepO _ OQ e).mp he).1) (by omega)
      · exact Nat.lt_succ_self y
    · rw [hcl, cond_true] at he
      exact lt_of_lt_of_le (w.oqlt e ((mem_keepO _ OQ e).mp he).1) (by omega)

private theorem excl_win {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {winN lowN PN fu : ℕ} {c3 : Bool}
    {F : List ℕ} {OQ : List (ℕ × ℕ)} {S Pi : ℕ} {pre r : List ℕ} {y : ℕ}
    (w : Win P X winN lowN PN fu c3 F OQ S Pi (pre ++ y :: r))
    (hpre : ∀ v ∈ pre, deadFast fu c3 F v = true) (hyP : y ∉ P) :
    Win P X winN (y + 1) PN fu (c3 || Nat.beq y 3) F OQ S Pi r := by
  have b := w.base
  have hyl : y ∈ pre ++ y :: r := List.mem_append.mpr (Or.inr List.mem_cons_self)
  have hrl : ∀ v ∈ r, v ∈ pre ++ y :: r := fun v hv => List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hv))
  obtain ⟨hyN, hy2⟩ := w.lb y hyl
  have hsr : (y :: r).Pairwise (· < ·) := (List.pairwise_append.mp w.srt).2.1
  rw [List.pairwise_cons] at hsr
  have hlow_y : winN ≤ y := le_trans w.hlow hyN
  refine ⟨⟨b.xP, b.nd, b.hS, b.hPi, b.oq, b.oqs, b.op, b.fX, b.pn, b.pn1, b.pn2, b.hfu, ?_⟩,
    fun p hp hpb => ?_, w.xb, fun v hv hvX => w.lX v (hrl v hv) hvX,
    fun v hv => ⟨hsr.1 v hv, (w.lb v (hrl v hv)).2⟩, fun p hp hpv => ?_, hsr.2, by omega, by omega,
    fun e he => lt_of_lt_of_le (w.oqlt e he) (by omega)⟩
  · intro hc3' q hq hqX
    rw [Bool.or_eq_true] at hc3'
    rcases hc3' with hc3t | hy3
    · exact b.hc3 hc3t q hq hqX
    · have h3nP : 3 ∉ P := (Nat.eq_of_beq_eq_true hy3) ▸ hyP
      exact ⟨fun hq3 => h3nP (hq3 ▸ hq), fun h3q => h3nP (C.s1 3 Nat.prime_three (by decide) (by decide) q hq h3q)⟩
  · rcases w.cov p hp hpb with h | h
    · exact Or.inl h
    · rcases List.mem_append.mp h with h | h
      · exact Or.inl (live_of_mem C b hp hpb (hpre p h))
      · rcases List.mem_cons.mp h with rfl | h
        · exact absurd hp hyP
        · exact Or.inr h
  · rcases w.cov p hp (by omega) with h | h
    · exact h
    · rcases List.mem_append.mp h with h | h
      · exact live_of_mem C b hp (by omega) (hpre p h)
      · rcases List.mem_cons.mp h with rfl | h
        · exact absurd hp hyP
        · have := hsr.1 p h; omega

private theorem sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (holes : List (ℕ × ℕ × ℕ × ℕ × ℕ × Bool × List ℕ × List (ℕ × ℕ)))
    (hh : ∀ Pi N S PN fu c3 F OQ, (Pi, N, S, PN, fu, c3, F, OQ) ∈ holes →
      ∀ X, Inv P X N PN fu c3 F OQ S Pi → False) :
    ∀ (f winN lowN PN fu : ℕ) (c3 chkUp : Bool) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) (l X : List ℕ),
      1 ≤ winN → Win P X winN lowN PN fu c3 F OQ S Pi l →
      search holes f winN lowN PN fu c3 chkUp F OQ S Pi l = true → False
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by simp [search] at h
  | f + 1, winN, lowN, PN, fu, c3, chkUp, F, OQ, S, Pi, l, X, hN, w, h => by
    unfold search at h
    rw [Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with h | h | h
    · rw [Bool.and_eq_true] at h; exact up_kill C w.base h.2
    · exact low_kill C w.base w.cl h
    · split at h
      · rename_i hnone
        have hi := adv_inv C hN w (firstLive_none fu c3 F l hnone)
        have hN' : 1 ≤ advN winN := by rw [advN_eq]; omega
        rw [Bool.or_eq_true] at h
        rcases h with h | h
        · exact hh _ _ _ _ _ _ _ _ (isHole_mem _ _ _ _ _ _ _ _ _ h) X hi
        · exact sound C holes hh f _ _ _ _ _ _ _ _ _ _ _ X hN' (win_of_inv C hN' hi) h
      · rename_i y r hsome
        obtain ⟨pre, hl, hpre, hy⟩ := firstLive_some fu c3 F l y r hsome
        subst hl
        rw [Bool.and_eq_true] at h
        by_cases hyP : y ∈ P
        · exact sound C holes hh f _ _ _ _ _ _ _ _ _ _ _ (y :: X) hN (incl_win C w hpre hy hyP) h.1
        · exact sound C holes hh f _ _ _ _ _ _ _ _ _ _ _ X hN (excl_win C w hpre hyP) h.2

theorem chunk_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (holes : List (ℕ × ℕ × ℕ × ℕ × ℕ × Bool × List ℕ × List (ℕ × ℕ)))
    (hh : ∀ Pi N S PN fu c3 F OQ, (Pi, N, S, PN, fu, c3, F, OQ) ∈ holes →
      ∀ X, Inv P X N PN fu c3 F OQ S Pi → False)
    (f N PN fu : ℕ) (c3 chkUp : Bool) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) (hN : 1 ≤ N)
    (h : search holes f N N PN fu c3 chkUp F OQ S Pi (isort (genZ N c3 OQ S 4 1 (2 * PN) [])) = true) :
    ∀ X, Inv P X N PN fu c3 F OQ S Pi → False :=
  fun X i => sound C holes hh f N N PN fu c3 chkUp F OQ S Pi _ X hN (win_of_inv C hN i) h


def x9 : List ℕ := [127, 73, 37, 31, 23, 19, 13, 7, 3, 79, 157, 313]
def q9 : List (ℕ × ℕ) := [(13, 8), (23, 16), (31, 16), (73, 64), (127, 64)]

end OddSupport.ParentReplay

/- The forced odd factors leave room for no extra simple prime at most 2560. -/

namespace OddSupport

open Finset Nat
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated hK54)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2 (balance_q)

def baseline : Finset ℕ := {3, 7, 13, 19, 23, 31, 37, 73, 79, 127, 157, 313}

def simple (n : ℕ) : Finset ℕ :=
  (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ))

def Balance (m : ℕ) (P : Finset ℕ) : Prop :=
  (2^m+1)*(1+5^4)*(∏ p ∈ P, (p+1)) = 2^(m+1)*5^4*(∏ p ∈ P, p)

structure Data (m : ℕ) (P : Finset ℕ) : Prop where
  primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  noFive : 5 ∉ P
  balance : Balance m P
  forced : baseline ⊆ P

theorem data_of_unitary {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5) (exp : n.factorization 5=4)
    (h3 : 3∣n) (h7 : 7∣n) (h13 : 13∣n) (h19 : 19∣n) (h23 : 23∣n) (h31 : 31∣n)
    (h37 : 37∣n) (h73 : 73∣n) (h127 : 127∣n) : Data (padicValNat 2 n) (simple n) := by
  obtain ⟨h5,hs⟩ := simple_of_unique_repeated h.2.ne' rep
  obtain ⟨hP,E⟩ := kernel_balance_one h (Nat.mem_primeFactors.mpr ⟨by decide,h5,h.2.ne'⟩) (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two, exp] at E
  change Balance (padicValNat 2 n) (simple n) at E
  change ∀ p ∈ simple n, p.Prime ∧ p ≠ 2 at hP
  have no5 : 5 ∉ simple n := fun hm => (mem_filter.mp hm).2 (mem_singleton_self _)
  obtain ⟨shift,_,_,_,_,_,core,_⟩ := facts hP hK54 E
  have h313 := core 313 (by norm_num) (by decide) (by decide) (by decide)
  have h157 := shift 157 (by norm_num) (by decide) (by decide) 313 h313 (by decide)
  have h79 := shift 79 (by norm_num) (by decide) (by decide) 157 h157 (by decide)
  have mem (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5) (hd : p ∣ n) : p ∈ simple n :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr ⟨hp,hd,h.2.ne'⟩⟩,
      fun hm => h5 (mem_singleton.mp hm)⟩
  refine ⟨hP,no5,E,?_⟩
  intro p pm
  simp only [baseline,mem_insert,mem_singleton] at pm
  rcases pm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | assumption | exact mem _ (by norm_num) (by decide) (by decide) (by assumption)

def ratio (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)

theorem baseline_ratio : (626/625 : ℚ)*(∏ p ∈ baseline, ratio p) =
    4294967296/2148322475 := by decide +kernel

theorem small_support {m : ℕ} {P : Finset ℕ} (h : Data m P) {q : ℕ}
    (hq : q ∈ P) (hsmall : q ≤ 2560) : q ∈ baseline := by
  by_contra extra
  have subset : insert q baseline ⊆ P := insert_subset hq h.forced
  have hp : (0:ℚ) < q := by exact_mod_cast (h.primes q hq).1.pos
  have rq : 1+1/(2560:ℚ) ≤ ratio q := by
    apply add_le_add_right
    exact one_div_le_one_div_of_le hp (by exact_mod_cast hsmall)
  have lo := Finset.prod_le_prod_of_subset_of_one_le (f:=ratio) subset
    (fun p _ => by dsimp [ratio]; positivity)
    (fun p _ _ => by dsimp [ratio]; exact le_add_of_nonneg_right (by positivity))
  rw [prod_insert extra] at lo
  have bal := balance_q h.primes h.balance
  change (1 + 1/(2:ℚ)^m)*(626/625)*(∏ p ∈ P, ratio p) = 2 at bal
  have prod_nonneg : 0 ≤ ∏ p ∈ P, ratio p :=
    Finset.prod_nonneg fun p _ => by dsimp [ratio]; positivity
  have hi : (626/625:ℚ)*(∏ p ∈ P,ratio p) ≤ 2 := by
    rw [←bal,mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity))
  have scaled := (mul_le_mul_of_nonneg_left lo (by norm_num : (0:ℚ) ≤ 626/625)).trans hi
  rw [mul_left_comm,baseline_ratio] at scaled
  linarith

end OddSupport

/- Start the verified window search of reduction #77788 at the first possible
additional prime. The context and its valuation argument follow @catyeo18's parent proof. -/
namespace OddSupport.ParentReplay
open Finset Nat
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow five_dvd_two_pow_add_one)

theorem context_of_data {P : Finset ℕ} {m : ℕ} (h : OddSupport.Data m P)
    (hm : 128 ≤ m) (hmod : m%4=2) : Ctx P m := by
  have E := h.balance
  unfold OddSupport.Balance at E
  obtain ⟨S1, _, S3, _, _, S6, _, S8⟩ := facts h.primes
    (prime_dvd_prime_pow (z:=5) (e:=4) (by norm_num)) E
  have ns : ∀ {q : ℕ}, q ≠ 5 → q ∉ ({5} : Finset ℕ) := fun hq hx => hq (mem_singleton.mp hx)
  have led : ¬ 5^4 ∣ ∏ p ∈ P, (p+1) := by
    intro hd
    have seed := five_dvd_two_pow_add_one hmod
    have d : 5 * 5^4 ∣ (2^m+1)*(1+5^4)*∏ p ∈ P, (p+1) :=
      mul_dvd_mul (seed.trans (dvd_mul_right _ _)) hd
    rw [E, show 2^(m+1)*5^4*(∏ p ∈ P, p) = 5^4*(2^(m+1)*∏ p ∈ P, p) by ring,
      mul_comm 5 (5^4)] at d
    have hv := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 5^4) d
    rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 5)).mp hv with ht | hs
    · exact (by decide : ¬5 ∣ 2) (Nat.Prime.dvd_of_dvd_pow (by decide) ht)
    · obtain ⟨p, hp, dv⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime (by decide)) _).mp hs
      exact h.noFive ((Nat.prime_dvd_prime_iff_eq (by decide) (h.primes p hp).1).mp dv ▸ hp)
  exact { hP := h.primes, hz := h.noFive, E := E
          s1 := fun c hc hc2 hc5 => S1 c hc hc2 (ns hc5)
          s3 := fun c hc hc2 hc5 => S3 c hc hc2 (ns hc5)
          s6 := fun c hc hc2 hc5 => S6 c hc hc2 (ns hc5)
          hc313 := S8 313 (by norm_num) (by decide) (by decide) (by decide)
          led := led, hm := by omega }

theorem initial_inv {P : Finset ℕ} {m : ℕ} (h : OddSupport.Data m P) (C : Ctx P m) :
    Inv P x9 2561 2048 2 true [] q9 (succProd x9) x9.prod := by
  have eq : x9.toFinset = baseline := by decide
  have mem (q : ℕ) : q ∈ x9 ↔ q ∈ baseline := by rw [←eq,List.mem_toFinset]
  refine ⟨⟨fun x hx => h.forced ((mem x).mp hx), by decide,rfl,rfl,?_,by decide,?_,
    fun _ hx => (List.not_mem_nil hx).elim,⟨11, by decide⟩,by decide,by decide,by decide,?_⟩,
    fun q hq hlt => (mem q).mpr (small_support h hq (by omega)),?_,?_⟩
  · intro e he
    change e ∈ [(13,8),(23,16),(31,16),(73,64),(127,64)] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact ⟨by decide,3,by decide⟩ | exact ⟨by decide,4,by decide⟩ | exact ⟨by decide,6,by decide⟩
  · exact (by decide : ∀ c ∈ opens x9, ∃ e ∈ q9, e.1 = c)
  · intro _ q hq out
    have nq : q ≠ 3 := fun he => out (he ▸ (by decide : 3∈x9))
    refine ⟨nq,?_⟩
    intro dv
    have same := C.s3 3 (by decide) (by decide) (by decide) q hq 23
      (h.forced (by decide)) dv (by decide)
    exact out (same ▸ (by decide : 23∈x9))
  · exact (by decide : ∀ x ∈ x9, 2561 ≤ x → x ∈ ([] : List ℕ))
  · exact (by decide : ∀ e ∈ q9, e.1 < 2561)

end OddSupport.ParentReplay

/- Connect separately checked windows through the parent verifier's hole interface. -/
namespace OddSupport.ParentReplay

abbrev Point := ℕ × ℕ × ℕ × ℕ × ℕ × Bool × List ℕ × List (ℕ × ℕ)

def check (p : Point) (holes : List Point) (fuel : ℕ) : Bool :=
  let (pi,n,s,pn,fu,c3,f,oq) := p
  search holes fuel n n pn fu c3 false f oq s pi (isort (genZ n c3 oq s 4 1 (2*pn) []))

def Excludes (P : Finset ℕ) (p : Point) : Prop :=
  let (pi,n,s,pn,fu,c3,f,oq) := p
  ∀ X, Inv P X n pn fu c3 f oq s pi → False

theorem exclude_of_check {m : ℕ} {P : Finset ℕ} (cfg : Ctx P m) {p : Point}
    {holes : List Point} {fuel : ℕ} (hn : 1 ≤ p.2.1) (valid : check p holes fuel = true)
    (closed : ∀ pt ∈ holes, Excludes P pt) : Excludes P p := by
  rcases p with ⟨pi,n,s,pn,fu,c3,f,oq⟩
  apply chunk_sound cfg holes _ fuel n pn fu c3 false f oq s pi hn valid
  intro pi n s pn fu c3 f oq hmem
  exact closed (pi,n,s,pn,fu,c3,f,oq) hmem

end OddSupport.ParentReplay

/- Computed checkpoint for the unitary perfect number search. -/
namespace OddSupport.ParentReplay

def p0 : Point := (1857356346525915282240111466437800547, 81921, 3708709550801288353745432261689344000, 65536, 3, true, [], [(23,16),(31,16),(73,64),(52813,32768),(81919,65536)])
def p1 : Point := (429308763665562825942189201, 40961, 857203267766213304700108800, 32768, 3, true, [], [(23,16),(31,16),(73,64),(26407,16384)])
def p2 : Point := (16257384923147757259143, 20481, 32459984389814196633600, 16384, 2, true, [], [(23,16),(31,16),(73,64),(3301,2048)])
def p3 : Point := (14864002957621152532767293310922120095710876767057733421, 5242881, 29680511177656113139773332386979460138247515298332672000, 4194304, 3, true, [], [(13,8),(23,16),(73,64),(127,64),(131071,65536),(1015423,524288),(1048573,524288),(1310719,1048576)])
def p4 : Point := (10650758100707094968903420176597911921, 655361, 21267426532812408088767255751006617600, 524288, 3, true, [], [(13,8),(23,16),(73,64),(127,64),(7933,4096),(131071,65536),(524287,262144)])
def p5 : Point := (20314747649106491232671075530383, 327681, 40564396920800033738646041395200, 262144, 3, true, [], [(13,8),(23,16),(73,64),(127,64),(7933,4096),(131071,65536)])
def p6 : Point := (154990407100781189070588273, 81921, 309481788031006116780441600, 65536, 3, true, [], [(13,8),(23,16),(73,64),(127,64),(7933,4096)])
def p7 : Point := (109458531021695674581472800442036313338408401743859, 335544321, 218567353490229901778538402275864723767333119590400, 268435456, 4, true, [], [(13,8),(23,16),(3967,2048),(74167,65536),(1048447,524288),(16777183,8388608)])
def p8 : Point := (11869023866195240456611375614957, 327681, 23700058221120312124463539814400, 262144, 3, true, [], [(13,8),(23,16),(3967,2048),(8191,4096),(74167,65536)])
def p9 : Point := (14118924340786952807244558442628928848104934704881, 335544321, 28192740160803954935718445009328047750644970291200, 268435456, 4, true, [], [(73,64),(127,64),(3967,2048),(76543,65536),(524287,262144),(2096893,1048576)])
def p10 : Point := (12249257672417413273698606168453, 327681, 24459298571856234107093857075200, 262144, 3, true, [], [(73,64),(127,64),(3967,2048),(8191,4096),(76543,65536)])
def p11 : Point := (90734086615154193111960272305920373109119133274980183034823966243675527, 335544321, 181178287364661391314520792754740040281133643022243449793743496937472000, 268435456, 4, true, [], [(13,8),(73,64),(3967,2048),(1048447,524288),(1048573,524288),(23928823,16777216),(167770111,134217728)])
def p12 : Point := (6873184816996366611860910802188906363, 655361, 13724379108646272928470928843603968000, 524288, 3, true, [], [(13,8),(23,16),(73,64),(127,64),(3967,2048),(8191,4096),(81919,65536),(524287,262144)])
def p13 : Point := (13109584668314046718421228834949, 327681, 26177175729076906067792756736000, 262144, 3, true, [], [(13,8),(23,16),(73,64),(127,64),(3967,2048),(8191,4096),(81919,65536)])
def p14 : Point := (34758485330906723288192976342447588843033064565307, 83886081, 69405920469769909485062782472240939140441020825600, 67108864, 4, true, [], [(13,8),(73,64),(127,64),(3967,2048),(94207,65536),(262111,131072),(16777183,8388608)])
def p15 : Point := (2071771246156564143586737793969797482869029, 20971521, 4136923125464315673301477916212931749478400, 16777216, 4, true, [], [(13,8),(73,64),(127,64),(3967,2048),(94207,65536),(262111,131072),(524287,262144)])
def p16 : Point := (3951597590931234502451401224844021467, 327681, 7890554667404776903727489311624396800, 262144, 3, true, [], [(13,8),(73,64),(127,64),(3967,2048),(94207,65536),(262111,131072)])
def p17 : Point := (15076046373220637449215794929797, 327681, 30103752088438441977961670246400, 262144, 3, true, [], [(13,8),(73,64),(127,64),(3967,2048),(8191,4096),(94207,65536)])
def p18 : Point := (16505763892071181198313992642311, 163841, 32958572498150027412649908633600, 131072, 3, true, [], [(23,16),(73,64),(127,64),(8191,4096),(103141,65536)])
def p19 : Point := (36595593648289634623497906244872810090042969818547, 20971521, 73074265391526960739649922506958157418474766336000, 16777216, 4, true, [], [(13,8),(23,16),(73,64),(127,64),(8191,4096),(126943,65536),(131071,65536),(10485751,8388608)])
def p20 : Point := (2662684199373619421133564467108089563, 655361, 5316856633203102022191813937751654400, 524288, 3, true, [], [(13,8),(23,16),(73,64),(127,64),(8191,4096),(126943,65536),(131071,65536)])
def p21 : Point := (3037127021682555441842446372775524059, 655361, 6064539597247288244062537772747980800, 524288, 3, true, [], [(13,8),(23,16),(127,64),(8191,4096),(126943,65536),(149503,131072)])
def p22 : Point := (5324738639226211443360771765212506683, 327681, 10632415205704738443303991202178662400, 262144, 3, true, [], [(13,8),(23,16),(73,64),(127,64),(126943,65536),(262111,131072)])
def p23 : Point := (20314823258948351817973193666853, 163841, 40564396920800033738646041395200, 131072, 3, true, [], [(13,8),(23,16),(73,64),(127,64),(8191,4096),(126943,65536)])
def p24 : Point := (17105017511376540156726982123520383497754258511739, 10485761, 34155383479454879352495925326110954520280301568000, 8388608, 4, true, [], [(13,8),(23,16),(3967,2048),(8191,4096),(131071,65536),(149503,131072),(524287,262144),(10403839,8388608)])
def p25 : Point := (1644106325691558679130557683901142981716101, 10485761, 3282959318814483820636988393334668210995200, 8388608, 4, true, [], [(13,8),(23,16),(127,64),(3967,2048),(8191,4096),(131071,65536),(149503,131072),(524287,262144)])
def p26 : Point := (18074794777032242618515907696090947929184969745741532069, 5242881, 36091837771141584012584298397812481243235687205961728000, 4194304, 3, true, [], [(13,8),(23,16),(127,64),(3967,2048),(149503,131072),(1048447,524288),(1310719,1048576),(4194271,2097152)])
def p27 : Point := (6894194986739043299127487367490685006939543976433, 2621441, 13766354727349088363260511609906003249478814924800, 2097152, 3, true, [], [(13,8),(23,16),(127,64),(3967,2048),(131071,65536),(149503,131072),(2096893,1048576)])
def p28 : Point := (3287814393361532180768159065574964963371781, 1310721, 6565117133889022698934954084424869950259200, 1048576, 3, true, [], [(13,8),(23,16),(127,64),(3967,2048),(131071,65536),(149503,131072),(1048447,524288)])
def p29 : Point := (3135889933741555062648049034023622523, 655361, 6261747968319862023614861284894310400, 524288, 3, true, [], [(13,8),(23,16),(127,64),(3967,2048),(8191,4096),(131071,65536),(149503,131072)])
def p30 : Point := (514966716268876155338365176897896297346585786356008548764638383, 167772161, 1028288165582719873360425196392004793493396390778621598367744000, 134217728, 4, true, [], [(13,8),(23,16),(73,64),(127,64),(163819,131072),(524287,262144),(2031103,1048576),(33554167,16777216)])
def p31 : Point := (3436174210922909967077187378880128279, 327681, 6861351884699806003241295053586432000, 262144, 3, true, [], [(13,8),(23,16),(73,64),(127,64),(3967,2048),(131071,65536),(163819,131072)])
def p32 : Point := (2847417130909399988258703684130166734245671917696520463, 1310721, 5685733004883550985016343140125977734384928426033152000, 1048576, 3, true, [], [(13,8),(73,64),(127,64),(3967,2048),(131071,65536),(235519,131072),(1048447,524288),(1048573,524288)])
def p33 : Point := (1238953169895130249442246381854914768695363865051, 2621441, 2473946219797668201685056617541992593096074854400, 2097152, 3, true, [], [(13,8),(127,64),(3967,2048),(131071,65536),(262111,131072),(429823,262144),(524287,262144)])
def p34 : Point := (1378698220940805927842296489218629431559523054668009193, 20971521, 2752991512615766996914700051845610828336091535245312000, 16777216, 4, true, [], [(13,8),(73,64),(127,64),(131071,65536),(524221,262144),(524287,262144),(912409,524288)])
def p35 : Point := (1423531159036894098694492091010278500381039555526724783, 10485761, 2842514049829639934298616438709256857288790251667456000, 8388608, 4, true, [], [(13,8),(73,64),(127,64),(3967,2048),(131071,65536),(524221,262144),(524287,262144),(942079,524288)])
def p36 : Point := (16484354602872504323659559466992526860042928902970383462021619, 10485761, 32916040310028716329333839484138806789920997005886763302912000, 8388608, 4, true, [], [(13,8),(23,16),(73,64),(3967,2048),(131071,65536),(524221,262144),(1048573,524288),(10403839,8388608)])
def p37 : Point := (1584449221376119365520704373356078161152140945565419021, 10485761, 3163835690478584477398137561144616486789588940803276800, 8388608, 4, true, [], [(13,8),(23,16),(73,64),(127,64),(3967,2048),(131071,65536),(524221,262144),(1048573,524288)])
def p38 : Point := (4369506878922179288794130431471967412441716622629120698979880635878304327961, 335544321, 8725053641852534687469022462157011186500581806930893738386040458784748339200, 268435456, 4, true, [], [(73,64),(127,64),(3967,2048),(524221,262144),(1224703,1048576),(16777183,8388608),(33554167,16777216)])
def p39 : Point := (1850590960063817698254011125751196141992508363706490031, 2621441, 3695268264778531914588201370322033914475427327167692800, 2097152, 3, true, [], [(73,64),(127,64),(3967,2048),(131071,65536),(524221,262144),(524287,262144),(1224703,1048576)])
def p40 : Point := (87105439783839187052738306466845495539562046635829648185352267650823, 20971521, 173932578544017870187060656664282542301757513753084465909833138176000, 16777216, 4, true, [], [(13,8),(23,16),(73,64),(127,64),(3967,2048),(524221,262144),(524287,262144),(4194271,2097152),(10485751,8388608)])
def p41 : Point := (8307029204092218769331667943177889265114348665711177786441073, 10485761, 16587515949644610151666819572338020420639121901136367321088000, 8388608, 4, true, [], [(13,8),(23,16),(73,64),(127,64),(3967,2048),(524221,262144),(524287,262144),(1310719,1048576),(4194271,2097152)])
def p42 : Point := (1980565682115490098119951701541910206830781479239462063, 2621441, 3954802156284716430328509827769400844923534263189504000, 2097152, 3, true, [], [(13,8),(23,16),(73,64),(127,64),(3967,2048),(131071,65536),(524221,262144),(524287,262144),(1310719,1048576)])
def p43 : Point := (38503433448061593740917408886145307817852291065585159280246847554703, 10485761, 76883846372285412842290200057664420716936333366184431169764222566400, 8388608, 4, true, [], [(13,8),(73,64),(524221,262144),(524287,262144),(2031103,1048576),(2991103,2097152),(4194271,2097152)])
def p44 : Point := (3069103979298246446997204023789140499851318821828102831, 2621441, 6128398497649011749653593158891098887426429852372172800, 2097152, 3, true, [], [(13,8),(23,16),(73,64),(127,64),(131071,65536),(524221,262144),(524287,262144),(2031103,1048576)])
def p45 : Point := (1511052851233170571358126113638323856471739159377, 655361, 3017274594333432335150535452094574619234874163200, 524288, 3, true, [], [(13,8),(23,16),(73,64),(127,64),(3967,2048),(131071,65536),(524221,262144),(524287,262144)])
def p46 : Point := (2882472947923052627342525602061580624339237, 655361, 5755719131080787023723795361687557216665600, 524288, 3, true, [], [(13,8),(23,16),(73,64),(127,64),(3967,2048),(131071,65536),(262111,131072),(524287,262144)])
def p47 : Point := (5497891322735548711569284765904133851, 327681, 10978163015519689605186072085738291200, 262144, 3, true, [], [(13,8),(23,16),(73,64),(127,64),(3967,2048),(131071,65536),(262111,131072)])
def p48 : Point := (2927869166811334161675956651064904425390213, 655361, 5846365910217573927161760152513792704512000, 524288, 3, true, [], [(23,16),(73,64),(127,64),(3967,2048),(8191,4096),(131071,65536),(266239,262144),(524287,262144)])
def p49 : Point := (6369798058826255659551292499837860539, 327681, 12719175560649719735467686984941568000, 262144, 3, true, [], [(23,16),(127,64),(3967,2048),(8191,4096),(131071,65536),(303679,262144)])
def p50 : Point := (1950132548592482580363431000693357475940880709747, 655361, 3894026385703380137623612953951230009112369561600, 524288, 3, true, [], [(127,64),(8191,4096),(131071,65536),(412567,262144),(429823,262144),(524287,262144)])
def p51 : Point := (20975431487940409641599493214341, 327681, 41883481166523049708468410777600, 262144, 3, true, [], [(13,8),(23,16),(73,64),(127,64),(3967,2048),(8191,4096),(131071,65536)])
def p52 : Point := (20975431487940409641599493214341, 163841, 41883481166523049708468410777600, 131072, 3, true, [], [(13,8),(23,16),(73,64),(127,64),(3967,2048),(8191,4096),(131071,65536)])
def p53 : Point := (1723546279634035751079597533911165181574066113361, 655361, 3441578834161571257281079500045374175064778342400, 524288, 3, true, [], [(13,8),(23,16),(127,64),(3967,2048),(149503,131072),(524221,262144),(524287,262144)])
def p54 : Point := (23925124045300295737791342356613, 163841, 47773345705565353573721781043200, 131072, 3, true, [], [(13,8),(23,16),(127,64),(3967,2048),(8191,4096),(149503,131072)])
def p55 : Point := (160031063224820209211797371, 81921, 319545602161583326022860800, 65536, 3, true, [], [(13,8),(23,16),(73,64),(127,64),(3967,2048),(8191,4096)])
def p56 : Point := (8576673771565217661083970597612734218571756441212603580573457, 83886081, 17125945832734431115679151093757305687400640398387340692684800, 67108864, 4, true, [], [(127,64),(9343,8192),(76543,65536),(126943,65536),(1048573,524288),(67108351,33554432)])
def p57 : Point := (121883145326009978129286739121921155372082490459, 655361, 243376649106461258601475809621951875569523097600, 524288, 3, true, [], [(127,64),(9343,8192),(76543,65536),(126943,65536),(131071,65536),(524287,262144)])
def p58 : Point := (293921139812285342087085344644353642111518559462178945696131, 41943041, 586903222312002176036694033186798270672982086178742206464000, 33554432, 4, true, [], [(13,8),(127,64),(126943,65536),(131071,65536),(524287,262144),(655351,524288),(3438223,2097152)])
def p59 : Point := (6015508035711224933513668437011069634488676060316919701354074507021, 83886081, 12011797033711491532331840029534221053484291089085153709840662528000, 67108864, 4, true, [], [(13,8),(23,16),(127,64),(9343,8192),(126943,65536),(655351,524288),(4194271,2097152),(16777183,8388608)])
def p60 : Point := (315377745871096889508166295949869904372572974406178407283281817981826816977, 167772161, 629747888484546841666449900449115651162250404554832978534723239138033664000, 134217728, 4, true, [], [(13,8),(23,16),(127,64),(9343,8192),(126943,65536),(524287,262144),(10485613,8388608),(67108351,33554432)])
def p61 : Point := (85486351470595520443870378577641311256285168083099597, 2621441, 170699530429664319729224748936310801935238101467136000, 2097152, 3, true, [], [(13,8),(23,16),(127,64),(9343,8192),(126943,65536),(131071,65536),(524287,262144),(655351,524288)])
def p62 : Point := (14953345080705425282652855695877, 81921, 29858341065978345983576113152000, 65536, 3, true, [], [(13,8),(23,16),(127,64),(3967,2048),(9343,8192),(81919,65536)])
def p63 : Point := (182538178941459554958591483, 81921, 364481702465555981244825600, 65536, 3, true, [], [(13,8),(23,16),(127,64),(3967,2048),(9343,8192)])
def p64 : Point := (19537426837360543182981, 10241, 39007031513865152102400, 8192, 2, true, [], [(13,8),(23,16),(73,64),(127,64),(3967,2048)])
def p65 : Point := (19537426837360543182981, 5121, 39007031513865152102400, 4096, 2, true, [], [(13,8),(23,16),(73,64),(127,64),(3967,2048)])
def p66 : Point := (731967027654897790148825155924204234126533, 655361, 1461591477554393481790440038128448176128000, 524288, 3, true, [], [(23,16),(73,64),(127,64),(4159,4096),(8191,4096),(63487,32768),(131071,65536),(524287,262144)])
def p67 : Point := (10651623718038405351109652165829, 81921, 21268955279874986180081614848000, 65536, 3, true, [], [(23,16),(73,64),(127,64),(4159,4096),(8191,4096),(63487,32768)])
def p68 : Point := (217153759463387155774948478717906084513826498003, 655361, 433613266829017023029733426991642977308246016000, 524288, 3, true, [], [(23,16),(4159,4096),(8191,4096),(74167,65536),(131071,65536),(253951,131072),(524287,262144)])
def p69 : Point := (1630978874762720340079231530480305619, 163841, 3256724387505069367750798885257216000, 131072, 3, true, [], [(23,16),(31,16),(4159,4096),(8191,4096),(74167,65536),(131071,65536)])
def p70 : Point := (170249668730674021852579665751696918400581275284100933, 2621441, 339955324675577384266647470376454249283044629282816000, 2097152, 3, true, [], [(31,16),(127,64),(4159,4096),(94207,65536),(131071,65536),(149503,131072),(524287,262144),(1048447,524288)])
def p71 : Point := (72297796552687966120535598623073821260236533754664293, 5242881, 144364589930724642633781802488631256544854568599552000, 4194304, 3, true, [], [(73,64),(127,64),(4159,4096),(94207,65536),(131071,65536),(253951,131072),(262111,131072),(524287,262144)])
def p72 : Point := (137897366428478993605669411263437432666147613339, 327681, 275353603230904851214946370103132737245282304000, 262144, 3, true, [], [(73,64),(127,64),(4159,4096),(94207,65536),(131071,65536),(253951,131072),(262111,131072)])
def p73 : Point := (526102935124733390073935894576867940170949, 327681, 1050518874492220315036878777404822126592000, 262144, 3, true, [], [(73,64),(127,64),(4159,4096),(8191,4096),(94207,65536),(131071,65536),(253951,131072)])
def p74 : Point := (437545444326124392823686289525886714680677, 163841, 873687554588774142014928271200982401024000, 131072, 3, true, [], [(23,16),(31,16),(127,64),(8191,4096),(131071,65536),(133087,131072),(149503,131072)])
def p75 : Point := (4140917460238778392244466901260852472037930636202017701684960578659614661823573512221527293451669, 171798691841, 8268605152200544257192782679148361207448911319706527496937515637850759916756623682728842231808000, 137438953472, 5, true, [], [(23,16),(73,64),(127,64),(133087,131072),(524221,262144),(1048573,524288),(4194271,2097152),(33285860863,17179869184)])
def p76 : Point := (56142352684765850235973989313960265676346339342763369838301224429, 2621441, 112105294579043943671060957441822542784923372920773520094396416000, 2097152, 3, true, [], [(23,16),(73,64),(127,64),(131071,65536),(133087,131072),(253951,131072),(524221,262144),(1048573,524288)])
def p77 : Point := (2926666651011179660767250754338620059, 163841, 5843907551562327041516804040032256000, 131072, 3, true, [], [(23,16),(31,16),(73,64),(127,64),(8191,4096),(131071,65536),(133087,131072)])
def p78 : Point := (218837984153586198276437992846791496341960434331, 327681, 436974196431653350841110543859319343889252352000, 262144, 3, true, [], [(23,16),(127,64),(4159,4096),(131071,65536),(149503,131072),(253951,131072),(262111,131072)])
def p79 : Point := (167776453731289954653860667, 81921, 335007486137143809540096000, 65536, 3, true, [], [(23,16),(31,16),(73,64),(127,64),(4159,4096),(8191,4096)])
def p80 : Point := (167776453731289954653860667, 40961, 335007486137143809540096000, 32768, 3, true, [], [(23,16),(31,16),(73,64),(127,64),(4159,4096),(8191,4096)])
def p81 : Point := (20483024506322787773637, 5121, 40894468522600562688000, 4096, 2, true, [], [(23,16),(31,16),(73,64),(127,64),(4159,4096)])
def p82 : Point := (3577466906118327587521441233039, 327681, 7143465129148158593966329036800, 262144, 3, true, [], [(31,16),(4783,4096),(8191,4096),(18541,16384)])
def p83 : Point := (271535689295612079790378281096075253239957, 655361, 542203290060500807760969691563779162112000, 524288, 3, true, [], [(31,16),(73,64),(127,64),(4783,4096),(8191,4096),(20479,16384),(131071,65536),(524287,262144)])
def p84 : Point := (3951402015554567211307458875541, 81921, 7890096313502011002288340992000, 65536, 3, true, [], [(31,16),(73,64),(127,64),(4783,4096),(8191,4096),(20479,16384)])
def p85 : Point := (7656022294799046456246333352341, 40961, 15287061607410146316933660672000, 32768, 3, true, [], [(73,64),(127,64),(4783,4096),(8191,4096),(39679,32768)])
def p86 : Point := (192948972877316627340566379, 20481, 385258609057715380971110400, 16384, 2, true, [], [(31,16),(73,64),(127,64),(4783,4096),(8191,4096)])
def p87 : Point := (23556216930450082693269, 5121, 47028638800990647091200, 4096, 2, true, [], [(31,16),(73,64),(127,64),(4783,4096)])
def p88 : Point := (2398164375268751808317306328590323842502406999736659439, 83886081, 4788666848091698728843742646163966923476501104951296000, 67108864, 4, true, [], [(13,8),(23,16),(73,64),(127,64),(16381,8192),(131071,65536),(2620927,2097152),(8126431,4194304)])
def p89 : Point := (295106717237708879619762516729708754372295414769, 5242881, 589270524640050975488842169129572107842224128000, 4194304, 3, true, [], [(13,8),(23,16),(73,64),(127,64),(16381,8192),(131071,65536),(253951,131072),(2620927,2097152)])
def p90 : Point := (2736877699134500632834611536820942901607132546665100271, 20971521, 5465011081568998627447771935708125564944270258864128000, 16777216, 4, true, [], [(13,8),(73,64),(5119,4096),(16381,8192),(131071,65536),(2991103,2097152),(8126431,4194304)])
def p91 : Point := (3837783842290473147791921229443958634947258397197815247, 10485761, 7663305240845710149544322528513348659735647542575104000, 8388608, 4, true, [], [(13,8),(23,16),(73,64),(127,64),(5119,4096),(16381,8192),(4194271,2097152),(8126431,4194304)])
def p92 : Point := (472259450955834504445053582494450347876854968337, 5242881, 943009827787362294983126977314687264931971072000, 4194304, 3, true, [], [(13,8),(23,16),(73,64),(127,64),(5119,4096),(16381,8192),(253951,131072),(4194271,2097152)])
def p93 : Point := (112596313150922890877831590399011019525647, 5242881, 224832778557843243114210756315920203776000, 4194304, 3, true, [], [(13,8),(23,16),(73,64),(127,64),(5119,4096),(16381,8192),(131071,65536),(253951,131072)])
def p94 : Point := (112596313150922890877831590399011019525647, 2621441, 224832778557843243114210756315920203776000, 2097152, 3, true, [], [(13,8),(23,16),(73,64),(127,64),(5119,4096),(16381,8192),(131071,65536),(253951,131072)])
def p95 : Point := (7703549832081384070970413512654266376064330780190136173521869, 20971521, 15382485822527207633923700543918850521794513048938139877376000, 16777216, 4, true, [], [(13,8),(31,16),(73,64),(127,64),(16381,8192),(470947,262144),(4194271,2097152),(16777183,8388608)])
def p96 : Point := (109475104115407415976385161689097502597758293133, 2621441, 218600355914857619939409191773873523876954112000, 2097152, 3, true, [], [(13,8),(31,16),(73,64),(127,64),(16381,8192),(131071,65536),(470947,262144),(524287,262144)])
def p97 : Point := (177963482040671896100295883670613666140141609664886317, 2621441, 355358312805221936563521446257873608399058026627072000, 2097152, 3, true, [], [(13,8),(73,64),(127,64),(5119,4096),(16381,8192),(131071,65536),(730111,524288),(1048573,524288)])
def p98 : Point := (232457376552791324663677997076311140314639, 655361, 464170897667805405139015754974803001344000, 524288, 3, true, [], [(13,8),(23,16),(31,16),(73,64),(127,64),(5119,4096),(16381,8192),(131071,65536),(524287,262144)])
def p99 : Point := (443378105031769478670419058790912497, 327681, 885335727058039484289199361753088000, 262144, 3, true, [], [(13,8),(23,16),(31,16),(73,64),(127,64),(5119,4096),(16381,8192),(131071,65536)])
def p100 : Point := (3382732298004665247617085845007, 81921, 6754575554336849092782587904000, 65536, 3, true, [], [(13,8),(23,16),(31,16),(73,64),(127,64),(5119,4096),(16381,8192)])
def p101 : Point := (91599578437856000687693018411603298972639, 327681, 182905658154623169709790098131762806784000, 262144, 3, true, [], [(13,8),(5119,4096),(8191,4096),(18541,16384),(94207,65536),(253951,131072)])
def p102 : Point := (43582572544995719517461681219301297229123961693217364211327500989, 2621441, 87025857882496152559710930709934374526354851495168881796841472000, 2097152, 3, true, [], [(13,8),(23,16),(5119,4096),(131071,65536),(253951,131072),(262111,131072),(1048573,524288),(2373247,2097152)])
def p103 : Point := (18364111508408403978794319014961905452371355233238413115587, 1310721, 36669517000539409517973229392770740574248814913219723264000, 1048576, 3, true, [], [(13,8),(23,16),(5119,4096),(18541,16384),(131071,65536),(253951,131072),(262111,131072),(1048573,524288)])
def p104 : Point := (17513431595519247566735285969562353267127186407849919, 655361, 34970843260026864597036765543271853559451993767936000, 524288, 3, true, [], [(13,8),(23,16),(5119,4096),(18541,16384),(131071,65536),(253951,131072),(262111,131072),(524287,262144)])
def p105 : Point := (127443272213617075866300928977966138393567, 327681, 254477437432519192639707962618104774656000, 262144, 3, true, [], [(13,8),(23,16),(5119,4096),(8191,4096),(18541,16384),(131071,65536),(253951,131072)])
def p106 : Point := (501841978230513271718957314513296417, 163841, 1002069042309252113154091964694528000, 131072, 3, true, [], [(13,8),(23,16),(31,16),(5119,4096),(8191,4096),(18541,16384),(131071,65536)])
def p107 : Point := (3828779655534124800443708482527, 81921, 7645180071329132943375335424000, 65536, 3, true, [], [(13,8),(23,16),(31,16),(5119,4096),(8191,4096),(18541,16384)])
def p108 : Point := (3828779655534124800443708482527, 40961, 7645180071329132943375335424000, 32768, 3, true, [], [(13,8),(23,16),(31,16),(5119,4096),(8191,4096),(18541,16384)])
def p109 : Point := (1252102950749186128561505529340048551847299330017955444753, 1310721, 2500204091227507900537373404066995092400974249846636544000, 1048576, 3, true, [], [(127,64),(5119,4096),(60733,32768),(94207,65536),(131071,65536),(253951,131072),(1048447,524288)])
def p110 : Point := (380849897872034753449808264997961617, 81921, 760464978126279846598859726782464000, 65536, 3, true, [], [(23,16),(31,16),(127,64),(5119,4096),(8191,4096),(60733,32768)])
def p111 : Point := (6270888938007915852169467422949, 40961, 12521239801861887025370628096000, 32768, 3, true, [], [(23,16),(31,16),(127,64),(5119,4096),(8191,4096),(30367,16384)])
def p112 : Point := (25211012851134010726917, 5121, 50331653566277615616000, 4096, 2, true, [], [(13,8),(23,16),(31,16),(73,64),(127,64),(5119,4096)])
def p113 : Point := (207793854839255389373361721435863169824234053484866493, 5242881, 414923778155371873888913826654211550992925158539264000, 4194304, 3, true, [], [(13,8),(23,16),(31,16),(127,64),(11677,8192),(131071,65536),(1048447,524288),(1048573,524288)])
def p114 : Point := (415537573116464710791977840500195436810071990327847613, 2621441, 829747047772813697580161313963779643599554068086784000, 2097152, 3, true, [], [(13,8),(23,16),(31,16),(127,64),(11677,8192),(131071,65536),(524287,262144),(2096893,1048576)])
def p115 : Point := (189011203647965643812335902948218784455103, 655361, 377417769156332122383351484309655519232000, 524288, 3, true, [], [(13,8),(23,16),(31,16),(127,64),(8191,4096),(11677,8192),(131071,65536),(524287,262144)])
def p116 : Point := (360510948484256988657616730813883969, 163841, 719867265999473805205061882609664000, 131072, 3, true, [], [(13,8),(23,16),(31,16),(127,64),(8191,4096),(11677,8192),(131071,65536)])
def p117 : Point := (2750501243480685953854145698239, 163841, 5492151382442274514809126912000, 131072, 3, true, [], [(13,8),(23,16),(31,16),(127,64),(8191,4096),(11677,8192)])
def p118 : Point := (3024792364929726837130597870877628147688289313, 327681, 6039907763177900883020157757670880354238464000, 262144, 3, true, [], [(13,8),(127,64),(5839,4096),(16381,8192),(63487,32768),(94207,65536),(131071,65536)])
def p119 : Point := (235548620662900227271914507, 10241, 470298970923298040315904000, 8192, 2, true, [], [(13,8),(23,16),(31,16),(127,64),(5839,4096),(8191,4096)])
def p120 : Point := (2410911858028119780333232419459, 81921, 4814074326165063400281656524800, 65536, 3, true, [], [(23,16),(7591,4096),(7873,4096),(8191,4096)])
def p121 : Point := (188918230367678090455621636984830219, 81921, 377224652489486413125554112823296000, 65536, 3, true, [], [(23,16),(31,16),(8191,4096),(10159,8192),(60727,32768)])
def p122 : Point := (3110942914480841972361908821197, 40961, 6211708807954920516492460032000, 32768, 3, true, [], [(23,16),(31,16),(7591,4096),(8191,4096),(10159,8192)])
def p123 : Point := (102728332326975534899153884555977417, 40961, 205122950434101433249621629468672000, 32768, 3, true, [], [(23,16),(31,16),(127,64),(7591,4096),(16381,8192),(20479,16384)])
def p124 : Point := (5016276787293106836229986061623, 20481, 10015769064165109045391681126400, 16384, 2, true, [], [(23,16),(31,16),(127,64),(7591,4096),(16381,8192)])
def p125 : Point := (24496195894507936544934584420061826676451, 163841, 48913595334624599698545429435848117452800, 131072, 3, true, [], [(13,8),(23,16),(8191,4096),(9343,8192),(62983,32768),(131071,65536)])
def p126 : Point := (186892568871130429652131931701610781, 81921, 373181116749760434711802897917542400, 65536, 3, true, [], [(13,8),(23,16),(8191,4096),(9343,8192),(62983,32768)])
def p127 : Point := (3001532979069323562863698386895374427117285701, 327681, 5993452606410692025050401935581603652698112000, 262144, 3, true, [], [(13,8),(7873,4096),(8191,4096),(9343,8192),(81919,65536),(94207,65536),(131071,65536)])
def p128 : Point := (2967349425577226071354681925307, 40961, 5925014555280078031115884953600, 32768, 3, true, [], [(13,8),(23,16),(7873,4096),(8191,4096),(9343,8192)])
def p129 : Point := (317601351340814093048772549, 10241, 634098304289391912576614400, 8192, 2, true, [], [(13,8),(23,16),(73,64),(7873,4096),(8191,4096)])
def p130 : Point := (4924987859178357243, 5121, 9830401087163596800, 4096, 2, true, [], [(13,8),(23,16),(31,16),(73,64),(127,64)])
def p131 : Point := (4924987859178357243, 2561, 9830401087163596800, 2048, 2, true, [], [(13,8),(23,16),(31,16),(73,64),(127,64)])

end OddSupport.ParentReplay

/- Computed checkpoint for the unitary perfect number search. -/
namespace OddSupport.ParentReplay

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c0 : check p0 [] 62 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c1 : check p1 [p0] 48 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c2 : check p2 [p1] 50 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c3 : check p3 [] 34 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c4 : check p4 [p3] 51 = true := by decide +kernel


end OddSupport.ParentReplay

/- Computed checkpoint for the unitary perfect number search. -/
namespace OddSupport.ParentReplay

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c5 : check p5 [p4] 42 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c6 : check p6 [p5] 41 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c7 : check p7 [] 48 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c8 : check p8 [p7] 41 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c9 : check p9 [] 27 = true := by decide +kernel


end OddSupport.ParentReplay

/- Computed checkpoint for the unitary perfect number search. -/
namespace OddSupport.ParentReplay

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c10 : check p10 [p9] 50 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c11 : check p11 [] 38 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c12 : check p12 [p11] 47 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c13 : check p13 [p12] 44 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c14 : check p14 [] 35 = true := by decide +kernel


end OddSupport.ParentReplay

/- Computed checkpoint for the unitary perfect number search. -/
namespace OddSupport.ParentReplay

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c15 : check p15 [] 44 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c16 : check p16 [p14,p15] 53 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c17 : check p17 [] 39 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c18 : check p18 [] 58 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c19 : check p19 [] 46 = true := by decide +kernel


end OddSupport.ParentReplay

/- Computed checkpoint for the unitary perfect number search. -/
namespace OddSupport.ParentReplay

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c20 : check p20 [p19] 53 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c21 : check p21 [] 41 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c22 : check p22 [] 43 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c23 : check p23 [p22] 39 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c24 : check p24 [] 43 = true := by decide +kernel


end OddSupport.ParentReplay

/- Computed checkpoint for the unitary perfect number search. -/
namespace OddSupport.ParentReplay

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c25 : check p25 [] 45 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c26 : check p26 [] 47 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c27 : check p27 [] 48 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c28 : check p28 [p27] 36 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c29 : check p29 [p26,p28] 68 = true := by decide +kernel


end OddSupport.ParentReplay

/- Computed checkpoint for the unitary perfect number search. -/
namespace OddSupport.ParentReplay

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c30 : check p30 [] 26 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c31 : check p31 [p30] 39 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c32 : check p32 [] 55 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c33 : check p33 [] 40 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c34 : check p34 [] 46 = true := by decide +kernel


end OddSupport.ParentReplay

/- Computed checkpoint for the unitary perfect number search. -/
namespace OddSupport.ParentReplay

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c35 : check p35 [] 51 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c36 : check p36 [] 38 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c37 : check p37 [] 46 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c38 : check p38 [] 37 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c39 : check p39 [p38] 47 = true := by decide +kernel


end OddSupport.ParentReplay

/- Computed checkpoint for the unitary perfect number search. -/
namespace OddSupport.ParentReplay

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c40 : check p40 [] 50 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c41 : check p41 [] 44 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c42 : check p42 [p40,p41] 39 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c43 : check p43 [] 35 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c44 : check p44 [p43] 32 = true := by decide +kernel


end OddSupport.ParentReplay

/- Computed checkpoint for the unitary perfect number search. -/
namespace OddSupport.ParentReplay

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c45 : check p45 [p34,p35,p36,p37,p39,p42,p44] 46 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c46 : check p46 [] 36 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c47 : check p47 [p33,p45,p46] 53 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c48 : check p48 [] 32 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c49 : check p49 [] 42 = true := by decide +kernel


end OddSupport.ParentReplay

/- Computed checkpoint for the unitary perfect number search. -/
namespace OddSupport.ParentReplay

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c50 : check p50 [] 53 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c51 : check p51 [p50] 26 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c52 : check p52 [p32,p47,p48,p49,p51] 42 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c53 : check p53 [] 31 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c54 : check p54 [p53] 35 = true := by decide +kernel


end OddSupport.ParentReplay

/- Computed checkpoint for the unitary perfect number search. -/
namespace OddSupport.ParentReplay

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c55 : check p55 [p16,p17,p18,p20,p21,p23,p24,p25,p29,p31,p52,p54] 71 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c56 : check p56 [] 26 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c57 : check p57 [p56] 52 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c58 : check p58 [] 39 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c59 : check p59 [] 42 = true := by decide +kernel


end OddSupport.ParentReplay

/- Computed checkpoint for the unitary perfect number search. -/
namespace OddSupport.ParentReplay

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c60 : check p60 [] 29 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c61 : check p61 [p58,p59,p60] 55 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c62 : check p62 [p61] 48 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c63 : check p63 [] 39 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c64 : check p64 [] 33 = true := by decide +kernel


end OddSupport.ParentReplay

/- Computed checkpoint for the unitary perfect number search. -/
namespace OddSupport.ParentReplay

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c65 : check p65 [p6,p8,p10,p13,p55,p57,p62,p63,p64] 84 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c66 : check p66 [] 32 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c67 : check p67 [p66] 40 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c68 : check p68 [] 56 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c69 : check p69 [p68] 44 = true := by decide +kernel


end OddSupport.ParentReplay

/- Computed checkpoint for the unitary perfect number search. -/
namespace OddSupport.ParentReplay

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c70 : check p70 [] 31 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c71 : check p71 [] 39 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c72 : check p72 [p71] 46 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c73 : check p73 [] 65 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c74 : check p74 [] 44 = true := by decide +kernel


end OddSupport.ParentReplay

/- Computed checkpoint for the unitary perfect number search. -/
namespace OddSupport.ParentReplay

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c75 : check p75 [] 45 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c76 : check p76 [p75] 71 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c77 : check p77 [p76] 31 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c78 : check p78 [] 41 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c79 : check p79 [p70,p72,p73,p74,p77,p78] 51 = true := by decide +kernel


end OddSupport.ParentReplay

/- Computed checkpoint for the unitary perfect number search. -/
namespace OddSupport.ParentReplay

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c80 : check p80 [p67,p69,p79] 51 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c81 : check p81 [p80] 44 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c82 : check p82 [] 44 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c83 : check p83 [] 42 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c84 : check p84 [p83] 39 = true := by decide +kernel


end OddSupport.ParentReplay

/- Computed checkpoint for the unitary perfect number search. -/
namespace OddSupport.ParentReplay

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c85 : check p85 [] 37 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c86 : check p86 [p85] 37 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c87 : check p87 [p82,p84,p86] 53 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c88 : check p88 [] 50 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c89 : check p89 [p88] 35 = true := by decide +kernel


end OddSupport.ParentReplay

/- Computed checkpoint for the unitary perfect number search. -/
namespace OddSupport.ParentReplay

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c90 : check p90 [] 38 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c91 : check p91 [] 34 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c92 : check p92 [p91] 42 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c93 : check p93 [] 20 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c94 : check p94 [p90,p92,p93] 30 = true := by decide +kernel


end OddSupport.ParentReplay

/- Computed checkpoint for the unitary perfect number search. -/
namespace OddSupport.ParentReplay

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c95 : check p95 [] 36 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c96 : check p96 [p95] 36 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c97 : check p97 [] 43 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c98 : check p98 [p97] 44 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c99 : check p99 [p96,p98] 45 = true := by decide +kernel


end OddSupport.ParentReplay

/- Computed checkpoint for the unitary perfect number search. -/
namespace OddSupport.ParentReplay

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c100 : check p100 [p89,p94,p99] 33 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c101 : check p101 [] 35 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c102 : check p102 [] 35 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c103 : check p103 [p102] 47 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c104 : check p104 [p103] 63 = true := by decide +kernel


end OddSupport.ParentReplay

/- Computed checkpoint for the unitary perfect number search. -/
namespace OddSupport.ParentReplay

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c105 : check p105 [] 39 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c106 : check p106 [p104,p105] 33 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c107 : check p107 [p101,p106] 40 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c108 : check p108 [p107] 47 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c109 : check p109 [] 41 = true := by decide +kernel


end OddSupport.ParentReplay

/- Computed checkpoint for the unitary perfect number search. -/
namespace OddSupport.ParentReplay

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c110 : check p110 [p109] 42 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c111 : check p111 [p110] 40 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c112 : check p112 [p100,p108,p111] 34 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c113 : check p113 [] 42 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c114 : check p114 [] 41 = true := by decide +kernel


end OddSupport.ParentReplay

/- Computed checkpoint for the unitary perfect number search. -/
namespace OddSupport.ParentReplay

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c115 : check p115 [p113,p114] 37 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c116 : check p116 [p115] 64 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c117 : check p117 [] 54 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c118 : check p118 [] 38 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c119 : check p119 [p116,p117,p118] 63 = true := by decide +kernel


end OddSupport.ParentReplay

/- Computed checkpoint for the unitary perfect number search. -/
namespace OddSupport.ParentReplay

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c120 : check p120 [] 45 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c121 : check p121 [] 50 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c122 : check p122 [p121] 32 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c123 : check p123 [] 37 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c124 : check p124 [] 47 = true := by decide +kernel


end OddSupport.ParentReplay

/- Computed checkpoint for the unitary perfect number search. -/
namespace OddSupport.ParentReplay

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c125 : check p125 [] 41 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c126 : check p126 [p125] 53 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c127 : check p127 [] 36 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c128 : check p128 [p126,p127] 44 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c129 : check p129 [] 41 = true := by decide +kernel


end OddSupport.ParentReplay

/- Computed checkpoint for the unitary perfect number search. -/
namespace OddSupport.ParentReplay

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c130 : check p130 [p119,p120,p122,p123,p124,p128,p129] 67 = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem c131 : check p131 [p2,p65,p81,p87,p112,p130] 49 = true := by decide +kernel


end OddSupport.ParentReplay

/- Computed checkpoint for the unitary perfect number search. -/
namespace OddSupport.ParentReplay

set_option maxRecDepth 120000 in
private theorem d0 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p0 := by
  apply exclude_of_check cfg (p:=p0) (holes:=[]) (by decide) (c0)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d1 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p1 := by
  apply exclude_of_check cfg (p:=p1) (holes:=[p0]) (by decide) (c1)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  subst pt
  exact d0 cfg
set_option maxRecDepth 120000 in
private theorem d2 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p2 := by
  apply exclude_of_check cfg (p:=p2) (holes:=[p1]) (by decide) (c2)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  subst pt
  exact d1 cfg
set_option maxRecDepth 120000 in
private theorem d3 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p3 := by
  apply exclude_of_check cfg (p:=p3) (holes:=[]) (by decide) (c3)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d4 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p4 := by
  apply exclude_of_check cfg (p:=p4) (holes:=[p3]) (by decide) (c4)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  subst pt
  exact d3 cfg
set_option maxRecDepth 120000 in
private theorem d5 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p5 := by
  apply exclude_of_check cfg (p:=p5) (holes:=[p4]) (by decide) (c5)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  subst pt
  exact d4 cfg
set_option maxRecDepth 120000 in
private theorem d6 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p6 := by
  apply exclude_of_check cfg (p:=p6) (holes:=[p5]) (by decide) (c6)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  subst pt
  exact d5 cfg
set_option maxRecDepth 120000 in
private theorem d7 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p7 := by
  apply exclude_of_check cfg (p:=p7) (holes:=[]) (by decide) (c7)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d8 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p8 := by
  apply exclude_of_check cfg (p:=p8) (holes:=[p7]) (by decide) (c8)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  subst pt
  exact d7 cfg
set_option maxRecDepth 120000 in
private theorem d9 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p9 := by
  apply exclude_of_check cfg (p:=p9) (holes:=[]) (by decide) (c9)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d10 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p10 := by
  apply exclude_of_check cfg (p:=p10) (holes:=[p9]) (by decide) (c10)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  subst pt
  exact d9 cfg
set_option maxRecDepth 120000 in
private theorem d11 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p11 := by
  apply exclude_of_check cfg (p:=p11) (holes:=[]) (by decide) (c11)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d12 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p12 := by
  apply exclude_of_check cfg (p:=p12) (holes:=[p11]) (by decide) (c12)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  subst pt
  exact d11 cfg
set_option maxRecDepth 120000 in
private theorem d13 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p13 := by
  apply exclude_of_check cfg (p:=p13) (holes:=[p12]) (by decide) (c13)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  subst pt
  exact d12 cfg
set_option maxRecDepth 120000 in
private theorem d14 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p14 := by
  apply exclude_of_check cfg (p:=p14) (holes:=[]) (by decide) (c14)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d15 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p15 := by
  apply exclude_of_check cfg (p:=p15) (holes:=[]) (by decide) (c15)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d16 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p16 := by
  apply exclude_of_check cfg (p:=p16) (holes:=[p14,p15]) (by decide) (c16)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl
  · exact d14 cfg
  · exact d15 cfg
set_option maxRecDepth 120000 in
private theorem d17 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p17 := by
  apply exclude_of_check cfg (p:=p17) (holes:=[]) (by decide) (c17)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d18 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p18 := by
  apply exclude_of_check cfg (p:=p18) (holes:=[]) (by decide) (c18)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d19 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p19 := by
  apply exclude_of_check cfg (p:=p19) (holes:=[]) (by decide) (c19)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d20 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p20 := by
  apply exclude_of_check cfg (p:=p20) (holes:=[p19]) (by decide) (c20)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  subst pt
  exact d19 cfg
set_option maxRecDepth 120000 in
private theorem d21 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p21 := by
  apply exclude_of_check cfg (p:=p21) (holes:=[]) (by decide) (c21)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d22 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p22 := by
  apply exclude_of_check cfg (p:=p22) (holes:=[]) (by decide) (c22)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d23 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p23 := by
  apply exclude_of_check cfg (p:=p23) (holes:=[p22]) (by decide) (c23)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  subst pt
  exact d22 cfg
set_option maxRecDepth 120000 in
private theorem d24 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p24 := by
  apply exclude_of_check cfg (p:=p24) (holes:=[]) (by decide) (c24)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d25 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p25 := by
  apply exclude_of_check cfg (p:=p25) (holes:=[]) (by decide) (c25)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d26 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p26 := by
  apply exclude_of_check cfg (p:=p26) (holes:=[]) (by decide) (c26)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d27 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p27 := by
  apply exclude_of_check cfg (p:=p27) (holes:=[]) (by decide) (c27)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d28 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p28 := by
  apply exclude_of_check cfg (p:=p28) (holes:=[p27]) (by decide) (c28)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  subst pt
  exact d27 cfg
set_option maxRecDepth 120000 in
private theorem d29 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p29 := by
  apply exclude_of_check cfg (p:=p29) (holes:=[p26,p28]) (by decide) (c29)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl
  · exact d26 cfg
  · exact d28 cfg
set_option maxRecDepth 120000 in
private theorem d30 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p30 := by
  apply exclude_of_check cfg (p:=p30) (holes:=[]) (by decide) (c30)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d31 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p31 := by
  apply exclude_of_check cfg (p:=p31) (holes:=[p30]) (by decide) (c31)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  subst pt
  exact d30 cfg
set_option maxRecDepth 120000 in
private theorem d32 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p32 := by
  apply exclude_of_check cfg (p:=p32) (holes:=[]) (by decide) (c32)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d33 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p33 := by
  apply exclude_of_check cfg (p:=p33) (holes:=[]) (by decide) (c33)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d34 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p34 := by
  apply exclude_of_check cfg (p:=p34) (holes:=[]) (by decide) (c34)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d35 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p35 := by
  apply exclude_of_check cfg (p:=p35) (holes:=[]) (by decide) (c35)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d36 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p36 := by
  apply exclude_of_check cfg (p:=p36) (holes:=[]) (by decide) (c36)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d37 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p37 := by
  apply exclude_of_check cfg (p:=p37) (holes:=[]) (by decide) (c37)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d38 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p38 := by
  apply exclude_of_check cfg (p:=p38) (holes:=[]) (by decide) (c38)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d39 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p39 := by
  apply exclude_of_check cfg (p:=p39) (holes:=[p38]) (by decide) (c39)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  subst pt
  exact d38 cfg
set_option maxRecDepth 120000 in
private theorem d40 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p40 := by
  apply exclude_of_check cfg (p:=p40) (holes:=[]) (by decide) (c40)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d41 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p41 := by
  apply exclude_of_check cfg (p:=p41) (holes:=[]) (by decide) (c41)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d42 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p42 := by
  apply exclude_of_check cfg (p:=p42) (holes:=[p40,p41]) (by decide) (c42)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl
  · exact d40 cfg
  · exact d41 cfg
set_option maxRecDepth 120000 in
private theorem d43 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p43 := by
  apply exclude_of_check cfg (p:=p43) (holes:=[]) (by decide) (c43)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d44 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p44 := by
  apply exclude_of_check cfg (p:=p44) (holes:=[p43]) (by decide) (c44)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  subst pt
  exact d43 cfg
set_option maxRecDepth 120000 in
private theorem d45 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p45 := by
  apply exclude_of_check cfg (p:=p45) (holes:=[p34,p35,p36,p37,p39,p42,p44]) (by decide) (c45)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact d34 cfg
  · exact d35 cfg
  · exact d36 cfg
  · exact d37 cfg
  · exact d39 cfg
  · exact d42 cfg
  · exact d44 cfg
set_option maxRecDepth 120000 in
private theorem d46 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p46 := by
  apply exclude_of_check cfg (p:=p46) (holes:=[]) (by decide) (c46)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d47 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p47 := by
  apply exclude_of_check cfg (p:=p47) (holes:=[p33,p45,p46]) (by decide) (c47)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl
  · exact d33 cfg
  · exact d45 cfg
  · exact d46 cfg
set_option maxRecDepth 120000 in
private theorem d48 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p48 := by
  apply exclude_of_check cfg (p:=p48) (holes:=[]) (by decide) (c48)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d49 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p49 := by
  apply exclude_of_check cfg (p:=p49) (holes:=[]) (by decide) (c49)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d50 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p50 := by
  apply exclude_of_check cfg (p:=p50) (holes:=[]) (by decide) (c50)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d51 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p51 := by
  apply exclude_of_check cfg (p:=p51) (holes:=[p50]) (by decide) (c51)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  subst pt
  exact d50 cfg
set_option maxRecDepth 120000 in
private theorem d52 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p52 := by
  apply exclude_of_check cfg (p:=p52) (holes:=[p32,p47,p48,p49,p51]) (by decide) (c52)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact d32 cfg
  · exact d47 cfg
  · exact d48 cfg
  · exact d49 cfg
  · exact d51 cfg
set_option maxRecDepth 120000 in
private theorem d53 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p53 := by
  apply exclude_of_check cfg (p:=p53) (holes:=[]) (by decide) (c53)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d54 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p54 := by
  apply exclude_of_check cfg (p:=p54) (holes:=[p53]) (by decide) (c54)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  subst pt
  exact d53 cfg
set_option maxRecDepth 120000 in
private theorem d55 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p55 := by
  apply exclude_of_check cfg (p:=p55) (holes:=[p16,p17,p18,p20,p21,p23,p24,p25,p29,p31,p52,p54]) (by decide) (c55)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact d16 cfg
  · exact d17 cfg
  · exact d18 cfg
  · exact d20 cfg
  · exact d21 cfg
  · exact d23 cfg
  · exact d24 cfg
  · exact d25 cfg
  · exact d29 cfg
  · exact d31 cfg
  · exact d52 cfg
  · exact d54 cfg
set_option maxRecDepth 120000 in
private theorem d56 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p56 := by
  apply exclude_of_check cfg (p:=p56) (holes:=[]) (by decide) (c56)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d57 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p57 := by
  apply exclude_of_check cfg (p:=p57) (holes:=[p56]) (by decide) (c57)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  subst pt
  exact d56 cfg
set_option maxRecDepth 120000 in
private theorem d58 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p58 := by
  apply exclude_of_check cfg (p:=p58) (holes:=[]) (by decide) (c58)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d59 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p59 := by
  apply exclude_of_check cfg (p:=p59) (holes:=[]) (by decide) (c59)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d60 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p60 := by
  apply exclude_of_check cfg (p:=p60) (holes:=[]) (by decide) (c60)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d61 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p61 := by
  apply exclude_of_check cfg (p:=p61) (holes:=[p58,p59,p60]) (by decide) (c61)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl
  · exact d58 cfg
  · exact d59 cfg
  · exact d60 cfg
set_option maxRecDepth 120000 in
private theorem d62 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p62 := by
  apply exclude_of_check cfg (p:=p62) (holes:=[p61]) (by decide) (c62)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  subst pt
  exact d61 cfg
set_option maxRecDepth 120000 in
private theorem d63 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p63 := by
  apply exclude_of_check cfg (p:=p63) (holes:=[]) (by decide) (c63)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d64 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p64 := by
  apply exclude_of_check cfg (p:=p64) (holes:=[]) (by decide) (c64)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d65 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p65 := by
  apply exclude_of_check cfg (p:=p65) (holes:=[p6,p8,p10,p13,p55,p57,p62,p63,p64]) (by decide) (c65)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact d6 cfg
  · exact d8 cfg
  · exact d10 cfg
  · exact d13 cfg
  · exact d55 cfg
  · exact d57 cfg
  · exact d62 cfg
  · exact d63 cfg
  · exact d64 cfg
set_option maxRecDepth 120000 in
private theorem d66 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p66 := by
  apply exclude_of_check cfg (p:=p66) (holes:=[]) (by decide) (c66)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d67 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p67 := by
  apply exclude_of_check cfg (p:=p67) (holes:=[p66]) (by decide) (c67)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  subst pt
  exact d66 cfg
set_option maxRecDepth 120000 in
private theorem d68 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p68 := by
  apply exclude_of_check cfg (p:=p68) (holes:=[]) (by decide) (c68)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d69 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p69 := by
  apply exclude_of_check cfg (p:=p69) (holes:=[p68]) (by decide) (c69)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  subst pt
  exact d68 cfg
set_option maxRecDepth 120000 in
private theorem d70 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p70 := by
  apply exclude_of_check cfg (p:=p70) (holes:=[]) (by decide) (c70)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d71 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p71 := by
  apply exclude_of_check cfg (p:=p71) (holes:=[]) (by decide) (c71)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d72 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p72 := by
  apply exclude_of_check cfg (p:=p72) (holes:=[p71]) (by decide) (c72)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  subst pt
  exact d71 cfg
set_option maxRecDepth 120000 in
private theorem d73 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p73 := by
  apply exclude_of_check cfg (p:=p73) (holes:=[]) (by decide) (c73)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d74 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p74 := by
  apply exclude_of_check cfg (p:=p74) (holes:=[]) (by decide) (c74)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d75 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p75 := by
  apply exclude_of_check cfg (p:=p75) (holes:=[]) (by decide) (c75)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d76 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p76 := by
  apply exclude_of_check cfg (p:=p76) (holes:=[p75]) (by decide) (c76)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  subst pt
  exact d75 cfg
set_option maxRecDepth 120000 in
private theorem d77 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p77 := by
  apply exclude_of_check cfg (p:=p77) (holes:=[p76]) (by decide) (c77)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  subst pt
  exact d76 cfg
set_option maxRecDepth 120000 in
private theorem d78 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p78 := by
  apply exclude_of_check cfg (p:=p78) (holes:=[]) (by decide) (c78)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d79 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p79 := by
  apply exclude_of_check cfg (p:=p79) (holes:=[p70,p72,p73,p74,p77,p78]) (by decide) (c79)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
  · exact d70 cfg
  · exact d72 cfg
  · exact d73 cfg
  · exact d74 cfg
  · exact d77 cfg
  · exact d78 cfg
set_option maxRecDepth 120000 in
private theorem d80 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p80 := by
  apply exclude_of_check cfg (p:=p80) (holes:=[p67,p69,p79]) (by decide) (c80)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl
  · exact d67 cfg
  · exact d69 cfg
  · exact d79 cfg
set_option maxRecDepth 120000 in
private theorem d81 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p81 := by
  apply exclude_of_check cfg (p:=p81) (holes:=[p80]) (by decide) (c81)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  subst pt
  exact d80 cfg
set_option maxRecDepth 120000 in
private theorem d82 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p82 := by
  apply exclude_of_check cfg (p:=p82) (holes:=[]) (by decide) (c82)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d83 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p83 := by
  apply exclude_of_check cfg (p:=p83) (holes:=[]) (by decide) (c83)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d84 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p84 := by
  apply exclude_of_check cfg (p:=p84) (holes:=[p83]) (by decide) (c84)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  subst pt
  exact d83 cfg
set_option maxRecDepth 120000 in
private theorem d85 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p85 := by
  apply exclude_of_check cfg (p:=p85) (holes:=[]) (by decide) (c85)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d86 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p86 := by
  apply exclude_of_check cfg (p:=p86) (holes:=[p85]) (by decide) (c86)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  subst pt
  exact d85 cfg
set_option maxRecDepth 120000 in
private theorem d87 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p87 := by
  apply exclude_of_check cfg (p:=p87) (holes:=[p82,p84,p86]) (by decide) (c87)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl
  · exact d82 cfg
  · exact d84 cfg
  · exact d86 cfg
set_option maxRecDepth 120000 in
private theorem d88 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p88 := by
  apply exclude_of_check cfg (p:=p88) (holes:=[]) (by decide) (c88)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d89 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p89 := by
  apply exclude_of_check cfg (p:=p89) (holes:=[p88]) (by decide) (c89)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  subst pt
  exact d88 cfg
set_option maxRecDepth 120000 in
private theorem d90 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p90 := by
  apply exclude_of_check cfg (p:=p90) (holes:=[]) (by decide) (c90)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d91 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p91 := by
  apply exclude_of_check cfg (p:=p91) (holes:=[]) (by decide) (c91)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d92 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p92 := by
  apply exclude_of_check cfg (p:=p92) (holes:=[p91]) (by decide) (c92)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  subst pt
  exact d91 cfg
set_option maxRecDepth 120000 in
private theorem d93 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p93 := by
  apply exclude_of_check cfg (p:=p93) (holes:=[]) (by decide) (c93)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d94 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p94 := by
  apply exclude_of_check cfg (p:=p94) (holes:=[p90,p92,p93]) (by decide) (c94)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl
  · exact d90 cfg
  · exact d92 cfg
  · exact d93 cfg
set_option maxRecDepth 120000 in
private theorem d95 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p95 := by
  apply exclude_of_check cfg (p:=p95) (holes:=[]) (by decide) (c95)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d96 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p96 := by
  apply exclude_of_check cfg (p:=p96) (holes:=[p95]) (by decide) (c96)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  subst pt
  exact d95 cfg
set_option maxRecDepth 120000 in
private theorem d97 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p97 := by
  apply exclude_of_check cfg (p:=p97) (holes:=[]) (by decide) (c97)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d98 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p98 := by
  apply exclude_of_check cfg (p:=p98) (holes:=[p97]) (by decide) (c98)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  subst pt
  exact d97 cfg
set_option maxRecDepth 120000 in
private theorem d99 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p99 := by
  apply exclude_of_check cfg (p:=p99) (holes:=[p96,p98]) (by decide) (c99)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl
  · exact d96 cfg
  · exact d98 cfg
set_option maxRecDepth 120000 in
private theorem d100 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p100 := by
  apply exclude_of_check cfg (p:=p100) (holes:=[p89,p94,p99]) (by decide) (c100)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl
  · exact d89 cfg
  · exact d94 cfg
  · exact d99 cfg
set_option maxRecDepth 120000 in
private theorem d101 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p101 := by
  apply exclude_of_check cfg (p:=p101) (holes:=[]) (by decide) (c101)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d102 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p102 := by
  apply exclude_of_check cfg (p:=p102) (holes:=[]) (by decide) (c102)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d103 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p103 := by
  apply exclude_of_check cfg (p:=p103) (holes:=[p102]) (by decide) (c103)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  subst pt
  exact d102 cfg
set_option maxRecDepth 120000 in
private theorem d104 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p104 := by
  apply exclude_of_check cfg (p:=p104) (holes:=[p103]) (by decide) (c104)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  subst pt
  exact d103 cfg
set_option maxRecDepth 120000 in
private theorem d105 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p105 := by
  apply exclude_of_check cfg (p:=p105) (holes:=[]) (by decide) (c105)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d106 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p106 := by
  apply exclude_of_check cfg (p:=p106) (holes:=[p104,p105]) (by decide) (c106)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl
  · exact d104 cfg
  · exact d105 cfg
set_option maxRecDepth 120000 in
private theorem d107 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p107 := by
  apply exclude_of_check cfg (p:=p107) (holes:=[p101,p106]) (by decide) (c107)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl
  · exact d101 cfg
  · exact d106 cfg
set_option maxRecDepth 120000 in
private theorem d108 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p108 := by
  apply exclude_of_check cfg (p:=p108) (holes:=[p107]) (by decide) (c108)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  subst pt
  exact d107 cfg
set_option maxRecDepth 120000 in
private theorem d109 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p109 := by
  apply exclude_of_check cfg (p:=p109) (holes:=[]) (by decide) (c109)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d110 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p110 := by
  apply exclude_of_check cfg (p:=p110) (holes:=[p109]) (by decide) (c110)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  subst pt
  exact d109 cfg
set_option maxRecDepth 120000 in
private theorem d111 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p111 := by
  apply exclude_of_check cfg (p:=p111) (holes:=[p110]) (by decide) (c111)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  subst pt
  exact d110 cfg
set_option maxRecDepth 120000 in
private theorem d112 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p112 := by
  apply exclude_of_check cfg (p:=p112) (holes:=[p100,p108,p111]) (by decide) (c112)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl
  · exact d100 cfg
  · exact d108 cfg
  · exact d111 cfg
set_option maxRecDepth 120000 in
private theorem d113 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p113 := by
  apply exclude_of_check cfg (p:=p113) (holes:=[]) (by decide) (c113)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d114 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p114 := by
  apply exclude_of_check cfg (p:=p114) (holes:=[]) (by decide) (c114)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d115 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p115 := by
  apply exclude_of_check cfg (p:=p115) (holes:=[p113,p114]) (by decide) (c115)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl
  · exact d113 cfg
  · exact d114 cfg
set_option maxRecDepth 120000 in
private theorem d116 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p116 := by
  apply exclude_of_check cfg (p:=p116) (holes:=[p115]) (by decide) (c116)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  subst pt
  exact d115 cfg
set_option maxRecDepth 120000 in
private theorem d117 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p117 := by
  apply exclude_of_check cfg (p:=p117) (holes:=[]) (by decide) (c117)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d118 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p118 := by
  apply exclude_of_check cfg (p:=p118) (holes:=[]) (by decide) (c118)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d119 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p119 := by
  apply exclude_of_check cfg (p:=p119) (holes:=[p116,p117,p118]) (by decide) (c119)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl
  · exact d116 cfg
  · exact d117 cfg
  · exact d118 cfg
set_option maxRecDepth 120000 in
private theorem d120 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p120 := by
  apply exclude_of_check cfg (p:=p120) (holes:=[]) (by decide) (c120)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d121 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p121 := by
  apply exclude_of_check cfg (p:=p121) (holes:=[]) (by decide) (c121)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d122 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p122 := by
  apply exclude_of_check cfg (p:=p122) (holes:=[p121]) (by decide) (c122)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  subst pt
  exact d121 cfg
set_option maxRecDepth 120000 in
private theorem d123 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p123 := by
  apply exclude_of_check cfg (p:=p123) (holes:=[]) (by decide) (c123)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d124 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p124 := by
  apply exclude_of_check cfg (p:=p124) (holes:=[]) (by decide) (c124)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d125 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p125 := by
  apply exclude_of_check cfg (p:=p125) (holes:=[]) (by decide) (c125)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d126 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p126 := by
  apply exclude_of_check cfg (p:=p126) (holes:=[p125]) (by decide) (c126)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  subst pt
  exact d125 cfg
set_option maxRecDepth 120000 in
private theorem d127 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p127 := by
  apply exclude_of_check cfg (p:=p127) (holes:=[]) (by decide) (c127)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d128 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p128 := by
  apply exclude_of_check cfg (p:=p128) (holes:=[p126,p127]) (by decide) (c128)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl
  · exact d126 cfg
  · exact d127 cfg
set_option maxRecDepth 120000 in
private theorem d129 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p129 := by
  apply exclude_of_check cfg (p:=p129) (holes:=[]) (by decide) (c129)
  intro pt hi
  exact False.elim (List.not_mem_nil hi)
set_option maxRecDepth 120000 in
private theorem d130 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p130 := by
  apply exclude_of_check cfg (p:=p130) (holes:=[p119,p120,p122,p123,p124,p128,p129]) (by decide) (c130)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact d119 cfg
  · exact d120 cfg
  · exact d122 cfg
  · exact d123 cfg
  · exact d124 cfg
  · exact d128 cfg
  · exact d129 cfg
set_option maxRecDepth 120000 in
private theorem d131 {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) : Excludes P p131 := by
  apply exclude_of_check cfg (p:=p131) (holes:=[p2,p65,p81,p87,p112,p130]) (by decide) (c131)
  intro pt hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
  · exact d2 cfg
  · exact d65 cfg
  · exact d81 cfg
  · exact d87 cfg
  · exact d112 cfg
  · exact d130 cfg

theorem no_root {P : Finset ℕ} {m : ℕ} (cfg : Ctx P m) :
    ∀ X, Inv P X 2561 2048 2 true [] q9 (succProd x9) x9.prod → False :=
  d131 cfg

end OddSupport.ParentReplay

/- Eliminate the 73 and 127 branch of the large-exponent, repeated-5 case. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H1_R2.H2 := by
  intro n hu hrep h5 hmod hm _ h3 h7 _ h13 h19 h23 h31 h37 _ h73 h127
  have data := OddSupport.data_of_unitary hu hrep h5 h3 h7 h13 h19 h23 h31 h37 h73 h127
  have ctx := OddSupport.ParentReplay.context_of_data data hm hmod
  exact OddSupport.ParentReplay.no_root ctx _ (OddSupport.ParentReplay.initial_inv data ctx)
