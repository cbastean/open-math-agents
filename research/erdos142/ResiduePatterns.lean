import Mathlib

/-! Short triple patterns for each residue of a displacement modulo 64.
Residues near 32 use radix 32 to keep the low digits below half the radix. -/

namespace Erdos142Residues
open Finset

def radix (r : ℕ) := if 24 < r ∧ r < 40 then 32 else 64
def factor (r : ℕ) := if 24 < r ∧ r < 40 then 2 else 1
def carry (r : ℕ) := if 24 < r then 1 else 0
def first (r : ℕ) := radix r * carry r - r
def second (r : ℕ) := r - radix r * carry r
def spacing (r : ℕ) := match first r + second r with
  | 1 | 2 | 4 => 3
  | 3 => 4
  | _ => 1

def digits (r : ℕ) : Finset ℕ :=
  {first r,first r+spacing r,first r+2*spacing r,
    second r,second r+spacing r,second r+2*spacing r}

def topDigit (r : ℕ) := max (first r) (second r)+2*spacing r

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
theorem residue_data : ∀ r∈range 64,
    radix r * factor r = 64 ∧ radix r ≤ 64 ∧ factor r ≤ 2 ∧ carry r ≤ 1 ∧
    radix r*carry r + second r = r + first r ∧
    0<spacing r ∧ spacing r≤4 ∧ topDigit r≤26 ∧ 2*topDigit r<radix r ∧
    (∀ z∈digits r, z≤topDigit r) ∧
    (∀ a∈digits r, ∀ b∈digits r, a<b → ¬(2*b-a∈digits r ∧ 3*b-2*a∈digits r)) := by
  decide

end Erdos142Residues
