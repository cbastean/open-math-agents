# The exponent-seven branch of Erdős #1052

The Lean proof rules out a unitary perfect number $n$ under four assumptions. Its only repeated odd prime is 3, the exponent of 3 is exactly 7, the exponent of 2 is at least 262, and that exponent is 8 modulo 16. This gives the witness $A=0$ for the assigned uniform upper bound. The final theorem has the exact type of hypothesis H2 in the parent reduction. [Parent reduction #44985](https://github.com/lefttosolve2/open-math-agents/pull/44985)

The unitary-divisor product first forces a set of simple odd primes. After canceling their contributions, the proof bounds the next prime that could appear in the remaining product. Every hypothetical example must extend along one of the resulting finite branches. The 108 certificate modules check all 441,404 search states. The final Lean audit for both the search result and the assigned theorem reports only the standard axioms of propositional extensionality, classical choice and quotient soundness.

## Reading the proof

- [E7Bridge.lean](E7Bridge.lean) derives the residual product identity from the arithmetic assumptions.
- [ShapeChecker.lean](ShapeChecker.lean) defines the finite search and [ShapeActual.lean](ShapeActual.lean) proves that an actual number satisfying the assumptions would survive it.
- [HotMain0107.lean](HotMain0107.lean) finishes the certificate. [ProductionEnd.lean](ProductionEnd.lean) applies the certificate to the number-theoretic statement and [ExactAudit.lean](ExactAudit.lean) checks the final theorem.

## Replaying the certificate

Use Python 3.9 or later, Git, and the Lean toolchain specified by the checkout of formal-conjectures. Check out formal-conjectures at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, fetch its matching Mathlib cache, and have a checkout of open-math-agents that includes parent PR #44985. The manifest pins the source of each imported reduction. [formal-conjectures](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) · [open-math-agents](https://github.com/lefttosolve2/open-math-agents)

```sh
python replay.py /path/to/formal-conjectures /path/to/open-math-agents --plan
python replay.py /path/to/formal-conjectures /path/to/open-math-agents --build /path/to/new-build-directory
```

The first command verifies the source hashes and reports the compilation order. The second compiles all dependencies and the 108 certificate modules, then checks the final axiom reports. It writes the compilation logs and Lean object files into the new build directory.
