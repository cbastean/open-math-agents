# The optimal integer multiplier at one offset

With the notation of [the one-offset proof](SingleOffset.md), the multiplier
\(L=3\) works for every fixed eligible \(M,B\) and every interior cutoff
\(C\ge2\). The multiplier \(L=2\) fails on every such progression already
at \(C=100\). The analytic estimates below are paper proofs; the accompanying
[rational arithmetic](certify_third.py) verifies both strict margins.

## Two marked primes below the square root

Here is the extra Fourier estimate needed in both directions. Let \(p<q\)
be in fixed compact bands strictly below exponent \(1/2\), away from
reciprocal boundaries. Put \(\alpha=\log_Xp,\ \beta=\log_Xq\). The count
of pairs of failed marks, divided by \(X/M\), has limiting intensity
\[
 w(\alpha)w(\beta)\frac{d\alpha\,d\beta}{\alpha\beta},\qquad
 w(\alpha)=2^{1-\lfloor1/\alpha\rfloor}.
\]
This is the fixed-progression version of the
[two-prime marked estimate](https://github.com/parton69/open-math-agents/blob/dea7a5396fc704276194ac886c13a927ad9aae06/research/erdos396/curiosai/deficit/MarkedPrimes.md).
To verify it, write \(n=pqh\) as before. At a nonzero joint Fourier frequency
the increment is \(q c(p)+p d(q)\), where
\(c(p)=M\sum u_r p^{1-r}\) and \(d(q)=M\sum v_s q^{1-s}\).
Existence of the limiting proportion is only asserted for fixed \(M\).
When active, write \(r,s\) for the first nonzero indices at each site.
Trim the diagonal so that \(q/p\ge X^\varepsilon\), and trim
\(\beta=(r-1)\alpha\) and \(r\alpha=s\beta\) when applicable. The \(q\)-site
term \(pd(q)\), if present, is \(O_M(X^{-\varepsilon})\).

If \(q c(p)\) is large, the exceptional integer count from the mixed-pair
proof applies to \(\|q c(p)\|\) at tolerance \(2X^{-\eta}\).
Outside the exceptional set the small \(p d(q)\) cannot spoil the saving.
If \(q c(p)\) is small or absent, both active terms are small. When both
are present, their magnitudes differ by a power of \(X\) by the last
trimmed line, preventing cancellation. Multiplying the dominant nonzero
term by the progression length gives magnitude comparable to
\(X/p^r\) or \(X/q^s\), each bounded below by a positive power of \(X\) on
the trimmed bands. Geometric summation and finite trigonometric
approximation now give the stated joint law. The harmonic area of the
discarded strips tends to zero. For upper bounds as well as lower ones,
the progression has normalized count at most \((1+2M)/(pq)\) whenever
\(pq\le2X\). This includes the simplex boundary for mixed pairs involving
a prime above the square root. Mertens on the compact exponent ranges
therefore bounds all boundary losses, with \(M\) fixed before the trims
are removed. Equal-prime diagonals of the harmonic product have mass
\(o(1)\); the pair count always uses distinct primes.

## Three suffices

Retain the unordered pair saving from two failed primes of exponents
\((1/3,1/2)\) and the mixed saving with a unique prime \(q>2\sqrt X\)
described in the earlier proof. Use levels \(j=2,\ldots,15\) for the
latter saving. Call a failed prime of exponent \(\beta\in(1/3,1/2)\) an
upper prime. Add two half-unit credits for a failed prime \(p\) of exponent
\(\alpha\in(1/(j+1),1/j)\), \(3\le j\le15\), and a failed upper prime.
Award one half when \(\alpha+\beta>1/2\) and an additional half when
\(\alpha+\beta>2/3\).

Trim all inequalities by fixed positive exponent margins before counting.
The new pairs cannot coexist with a prime \(q>2\sqrt X\) because their
product exceeds \(X^{1/2+\varepsilon}\). There are at most two upper
primes at an endpoint. When there is only one, each lower failed prime
gets at most one total credit. When there are two, neither can form a
pair with \(\alpha+\beta>2/3\), since multiplication by the other upper
prime would put the product above \(2X\). Each lower failed prime again
gets at most one credit across both upper primes. The old upper-upper
pair contributes exactly one further credit when there are two upper
failures. Thus all credited edges at an endpoint together use at most
\(Z-1\) units when \(Z>0\). The mixed-star case remains as before.

Each half-credit at level \(j\) and threshold \(v=1/2,2/3\) contributes
\[
 \frac{2^{1-j}}4
 \int_{1/(j+1)}^{1/j}
 \log_+\!\left(\frac{1/2}{\max(1/3,v-\alpha)}\right)
 \frac{d\alpha}{\alpha},
 \qquad \log_+(x)=\max(0,\log x).
\]
The factor \(1/4\) consists of the half-credit and the upper-prime failure
probability \(1/2\). These pairs all satisfy \(\alpha+\beta<1\).
After including the other savings, the good lower density exceeds \(0.1029\).
The smooth upper density is less than \(0.307\), so for every sufficiently
large sample three times the all-prime good count exceeds the smooth
count. Taking the all-prime good set as the interior witness proves H2
for \(k=0,\ L=3,\ B_0=2\).

## Two fails

Let \(Y\) be the number of failed primes with exponent in
\(J=(1/6,49/100)\) on the dyadic interval \(X<n\le2X\). Put
\[
 \mu=\int_J w(\alpha)\frac{d\alpha}{\alpha},\qquad
 \nu=\int_J w(\alpha)\log(2(1-\alpha))\frac{d\alpha}{\alpha}.
\]
The single-site first moment tends to \(\mu\), and the unordered
distinct-pair moment tends to \(\mu^2/2\), by the two-prime calculation.
For a nonsmooth endpoint, some prime \(q\mid n\) satisfies \(q^2>2n\)
and in particular \(q>\sqrt X\). Charge each of its \(Y\) failures to
one such \(q\). The upper limiting mean of \(Y\) on nonsmooth endpoints
is at most \(\nu\). In fact the mixed marked-pair estimate applies on
\(\beta>1/2,\ \alpha+\beta<1\); above \(pq>2X\) there are no pairs. The
strip left at the boundary has vanishing harmonic area as explained above.
Here the mark requested at \(q\) is only divisibility, so no converse
implication from \(q>\sqrt X\) to nonsmoothness is needed.

The pointwise inequality \(1_{Y>0}\ge Y-\binom Y2\) on smooth endpoints
therefore yields
\[
 \liminf \Pr(\text{smooth and }Y>0)\ \ge\ \mu-\nu-\mu^2/2\ >\ 0.181.
\]
For \(T=4^m\) and \(C=100\), the actual interior threshold is at least
\(T^{0.495}\). On every dyadic interval in the prefix up to \(MT\), primes
in \(J\) have size at most \((MT)^{0.49}<T^{0.495}\) for all sufficiently
large \(T\). For a fixed \(B\), such primes also exceed \(B\) once the
dyadic interval is large. Summing the dyadic lower bounds and discarding
the fixed finite initial segment transfers the inequality to this prefix.
More than \(0.181 T\) smooth indices thus fail an interior test, whereas
there are fewer than \(0.307 T\) smooth indices in total. Less than half
can pass, ruling out \(L=2\) and hence \(L=1\).

The certificate partitions each active exponent level into 256 intervals.
For lower integrals it uses rectangles lying inside the permitted region.
For the upper integral \(\nu\) it uses the left endpoint for the upper
\(\beta\)-boundary. Logarithms and rounding errors are enclosed by exact
rational inequalities throughout.
