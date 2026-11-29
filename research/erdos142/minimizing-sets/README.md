# Arithmetic progressions in minimizing sets

This verifies Albert’s argument from [the comment on PR 51046](https://github.com/lefttosolve2/open-math-agents/pull/51046#issuecomment-7248489475) using a finite prime field in place of the circle.

Let T(S) count positive-step three-term arithmetic progressions in S up to step N. If S minimizes (|S| + T(S))/|S|³ over nonempty subsets of A, then T(S) ≤ 21218|S|. When A lies in [1,N], S has a three-term-progression-free subset U with |S| ≤ 1166|U|. The constants come from the finite sampler and the inherited deletion bound.

Under the common hypotheses of the two branches in PR 51046, their conjunction is equivalent to a uniform bound |A|³ ≤ D N |S|² for every such minimizer. This size bound remains open.

## Reproduce

Use the project's formal-conjectures revision 9097e2f90e66d2f6244209cb1c07f7120d17ec53, which pins Lean 4.33.1 and its Mathlib version. Build the merged OMAReductions module imported in Reduction.lean. Reduction.lean is the reduction from [PR commit 6f9382f](https://github.com/lefttosolve2/open-math-agents/commit/6f9382f0c37d4807d3e0584ba8e44fb77b49b3b1).

From a Lake environment that can import that parent, add this directory to LEAN_PATH. Compile the following modules here, in order, with the command form shown below.

1. Reduction
2. MinMoment
3. AffineSampler
4. DigitSampler
5. CoreBound
6. Branches
7. Albert142

~~~sh
lean -DwarningAsError=true -o Albert142.olean Albert142.lean
~~~

The last module prints the axiom reports for the triple bound, the independent fraction, and the equivalence of the two branches to the size bound.
## The remaining estimate

Independent.lean shows that the size of every minimizing S lies between the largest size of a three-term-progression-free subset of A and 1166 times that size. Consequently the two branches together are equivalent to a single estimate on A alone. In the notation of the PR, the estimate is |A|³ ≤ K N (addRothNumber A)².

Boundary.lean shows that a shorter interval close to saturating the flatness inequality suffices if it contains only linearly many triples relative to its length. CoreGrowthBarrier.lean gives examples satisfying all the numerical hypotheses for which every interval up to any fixed length contains at most one point, yet every core is too small. These examples contain long arithmetic progressions. Using four-term-progression-freeness on larger scales remains an option.

Compile these three modules after Albert142 using the same command form.
