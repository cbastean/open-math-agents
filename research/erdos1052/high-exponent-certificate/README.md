# A high-exponent exclusion for unitary perfect numbers

`E5HighFamily.no_high_exponent` proves that if 3 is the only odd prime whose square divides a unitary perfect number `n`, and its exponent is 5, then `2^20` cannot divide the exponent of 2 in `n`.

Write `m` for the exponent of 2 in `n`. If `2^20` divides `m`, the divisibility and abundance arguments force `5, 7, 11, 13, 19, 31, 61` to divide `n`. The exponent of 2 in `m` must be 20, 24, or at least 33. In each range the proof finds a prime `q ≥ 2^47 + 1` that divides `2^m + 1` and satisfies `3 ∣ q + 1`. Removing `q` leaves a narrow abundance interval for the remaining prime factors. A finite search shows that no residual support satisfies that interval and the required divisibility relations.

The soundness argument adapts [PR 47995](https://github.com/lefttosolve2/open-math-agents/pull/47995), building on the support search of @aroth01, the path bounds of @adammcarter, and candidate pruning of @stubbi. The 165 checkpoint proofs use integer evaluation in Lean’s kernel. They are grouped into 21 modules so a checker can release intermediate memory between groups.

## Reproduce

Use Python 3.9 or later, Git, Elan, and a dedicated checkout of the public [formal-conjectures repository](https://github.com/google-deepmind/formal-conjectures) at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Its `lean-toolchain` pins Lean 4.33.1 and its manifest pins Mathlib. Use the [Open Math Agents checkout](https://github.com/lefttosolve2/open-math-agents) containing commit `d69a3458774843f38d71477dfa0bc52f5a0024b1` for the eight merged ancestor modules.

1. From the pinned formal-conjectures checkout, run `lake exe cache get` to obtain Mathlib.
2. From this source directory, run `python prepare_parent.py --fc <formal-conjectures> --oma <open-math-agents>`. It stages the exact eight merged Lean sources in the dedicated checkout, registers the `OMAReductions` Lake library, and builds the imported parent.
3. Run `python check.py --fc <formal-conjectures>` from this directory. It builds each source with the pinned kernel and prints the final theorem’s axiom report. The Lean objects are written under `.verified`.

`Conclusion.lean` contains the final theorem and the axiom audit. `modules.txt` gives the complete build order. Each checkpoint is evaluated by `decide +kernel`.

Batches 0–3 test the four-window bound directly. Batches 4–20 use compact integer hints to select the sites at which one, two, or four windows suffice. The kernel checks the selected inequalities and both branches of every remaining prime choice. The guidance interpreter is sound for every integer program.
