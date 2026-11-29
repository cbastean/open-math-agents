# A uniform surviving fraction at one offset

Fix integers \(M>1\) and \(B\ge2\) with every prime factor of \(M\) at most
\(B\). Put \(n=M(t+1)-1\). Call \(t\) good if every prime \(p>B\) dividing \(n\)
has some base-\(p\) digit of \(n\) at least \(p/2\). Call it smooth if
\(p^2\le2n\) for all such primes. The lower natural density of good parameters
is greater than \(0.079\). The upper natural density of smooth parameters is
less than \(0.307\). A good parameter is smooth, since \(p^2>2n\) and \(p\mid n\)
imply \(n=p h\) with \(h<p/2\).

Consequently, for all sufficiently large \(m\), at least one quarter of the
smooth parameters below \(4^m\) pass all the digit tests. This proves the
\(k=0\) specialization of H2 with \(L=4,\ B_0=2\), simultaneously for every
cutoff parameter \(C\). The threshold may depend on \(M\) and \(B\). The
argument below is a paper proof. Its numerical inequalities have an independent
[exact rational certificate](certify_single.py).

## Counting a single failed prime

Average over \(X<n\le2X\) with \(n\equiv-1\bmod M\), dividing counts by \(X/M\).
For \(p>B\) the integers \(n=p h\) lie in one progression for \(h\bmod M\).
Write \(\alpha=\log p/\log X\). Fix a closed subinterval of
\((1/(j+1),1/j)\), \(j\ge2\). Eventually \(p^{j+1}>4X\), so the most significant
digit is below \(p/2\). The units digit is zero. The other \(j-1\) digits are the
bottom digits of \(h\). Among \(p^{j-1}\) successive terms in its progression
the fraction having all these digits low is \(((p+1)/(2p))^{j-1}\).
The last incomplete block contributes relative error \(O_M(p^j/X)=o(1)\),
uniformly on this closed band. The limiting failed-prime intensity is
\(2^{1-j}\,d\alpha/\alpha\), by the harmonic form of Mertens' theorem.
On exponents above \(1/2\), use the upper bound from counting all prime
divisors. The sum of progression endpoint errors normalized by \(X/M\) is
\(O(M\pi(2X)/X)=o(1)\), giving intensity of total mass \(\log 2\). This also
bounds the smooth fraction from above by \(1-\log2\): every
\(2\sqrt X<q\le X\) dividing \(n\) prevents smoothness, and at most one such
prime divides an integer in this dyadic interval.

For any fixed positive exponent cutoff the discarded thin strips at the band
boundaries have arbitrarily small harmonic mass, with the same endpoint bound.
Primes below \(X^a\) may be discarded as an exceptional union of density
tending to zero as \(a\downarrow0\). Indeed, take \(d=\lfloor1/(2a)\rfloor\),
extend to the initial range \(t<\lceil2X/M\rceil\), and apply the following
uniform failed-parameter count: if \(p^d\le T\), the fraction lost to the union over all such
prime is at most \(208/\max(d^2,2^{\lfloor(d-1)/2\rfloor})\). For fixed \(M\)
and large \(X\) one has \(X^{ad}\le\sqrt X\le\lceil 2X/M\rceil\). The
extension multiplies this bound by \(2+o(1)\). This step controls a union,
so no exchange with an unbounded first moment is required.
[CataP97's verified progression estimate](https://github.com/CataP97/open-math-agents/tree/c3fdfb111c7b73ab10049907a22cacedd60174b1/research/erdos396-smooth-ap)

Thus the plain sum bound for the failed fraction costs at most
\[
 \lambda=\sum_{j\ge1}2^{1-j}\log(1+1/j)<1.015668.
\]
Pairs of failed primes recover the following overcount.

## Pair equidistribution on a fixed progression

Write \(n=pqh\), with \(p,q>B\) distinct. Put \(\beta=\log q/\log X\).
On a compact subset of \(\alpha+\beta<1\) the progression for \(h\) has
length \(K=X/(Mpq)+O(1)\gg_M X^\varepsilon\). Its step is \(M\).
For \(p\mid n\) in band \(j\), failure is equivalent to each coordinate
\(\{n/p^r\}\), \(2\le r\le j\), being below \(1/2\). Indeed, if all digits
are low, every lower block is at most \((p^r-1)/2\). A high digit makes the
block ending at that digit exceed \(p^r/2\). The positions outside the given
range are zero at \(r=1\) or below \(1/2\) at every \(r>j\).

First take \(p,q\) in \((X^{1/3},X^{1/2})\) and \(p<q\). Work away from
the exponent endpoints and the diagonal, so \(q/p\ge X^\varepsilon\).
Only two coordinates occur, \(\{qh/p\},\{ph/q\}\). For a fixed nonzero
integer frequency \((r,s)\) the geometric sum has increment
\(\theta=M(rq/p+sp/q)\). If \(r=0\), then \(|\theta|=o(1)\) and
\(K|\theta|\gg X/q^2\gg X^\varepsilon\). If \(r\ne0\), exclude the primes
\(q\) with \(\|Mrq/p\|\le2X^{-\eta}\), for \(0<\eta<\varepsilon/2\).
For large \(p\), multiplication by \(Mr\) permutes residues modulo \(p\).
In a dyadic \(q\)-interval of length \(Q\gg X^\varepsilon p\) the number
of excluded integers is \(O((Q/p+1)(pX^{-\eta}+1))\). Their harmonic
contribution, summed over all \(q\)-intervals and then all \(p\), is \(o(1)\).
Else \(\|\theta\|\ge X^{-\eta}\), since \(Msp/q=o(X^{-\eta})\). The
normalized nonconstant Fourier mode therefore vanishes. The zero mode has
measure \(d\alpha\,d\beta/(\alpha\beta)\) by Mertens; its relative endpoint
error is \(O(1/K)\). Weyl approximation to the half boxes gives joint
failure probability \(1/4\). Exhausting the trimmed triangle yields the
unordered-pair saving \((\log(3/2))^2/8\). Positive omitted pairs can be
ignored when taking the limit of these lower bounds.

Next take \(p\) in one of bands \(2\le j\le5\), and \(\beta>1/2\) with
\(\alpha+\beta<1\). The prime \(q>2\sqrt X\) after trimming always fails.
For a fixed nonzero integer Fourier vector at \(p\), put
\(c(p)=M\sum_{r=2}^j u_r p^{1-r}\), and let \(r_0\) be the first active
index. The increment is \(q c(p)\), with \(|c(p)|\asymp_{M,u}p^{1-r_0}\).
Trim the line \(\beta=(r_0-1)\alpha\). If \(q|c(p)|\ll X^{-\varepsilon}\),
then \(Kq|c(p)|\gg X/p^{r_0}\gg X^\varepsilon\). Otherwise
\(q|c(p)|\gg X^\varepsilon\). In a dyadic interval \(q\asymp Q\), the
number of integers with \(\|qc(p)\|\le X^{-\eta}\) is
\[
 O\big((Q|c(p)|+1)(X^{-\eta}/|c(p)|+1)\big).
\]
This follows by counting the unit intervals visited by \(qc(p)\), and the
integer arguments in the short subinterval of each. Dividing by \(Q\)
gives a power saving since \(Q|c(p)|\gg X^\varepsilon\) and
\(|c(p)|\ll X^{-a}\) for some \(a>0\) on these bands. Summing harmonic
weights over \(O(\log X)\) dyadic intervals and the bounded prime harmonic
mass for \(p\) preserves \(o(1)\). Choose \(\eta\) smaller than both the trimming margin in \(\alpha+\beta<1\) and the separation from the phase transition. On the remaining pairs the geometric
sum saves \(O((K X^{-\eta})^{-1})\). The zero mode and half-box
approximation give mixed-pair intensity \(2^{1-j}d\alpha\,d\beta/(\alpha\beta)\).
All Fourier estimates are for fixed frequencies. Finitely many suffice
for each approximation, after which the approximation accuracy can tend
to zero. These averaging arguments specialize the published marked-prime
method and explicitly incorporate the progression step \(M\).
[CurioSAI Lab's two-prime calculation](https://github.com/parton69/open-math-agents/blob/dea7a5396fc704276194ac886c13a927ad9aae06/research/erdos396/curiosai/deficit/MarkedPrimes.md)
and [marked-simplex theorem](https://github.com/parton69/open-math-agents/blob/90db857f21edc6ca4fa31ed1020651602704f1ed/research/erdos396/curiosai/medium-sieve/README.md).

## Counting the saving once

Let \(Z\) count failed primes above the low cutoff. On an endpoint with a
prime \(q>2\sqrt X\), pair this unique failing prime with each qualifying
medium failed prime \(p\) in the mixed rectangles. Every such pair saves
one of the \(Z-1\) excess witnesses. In this case two other primes both
larger than \(X^{1/3+\varepsilon}\) cannot occur since their product with
\(q\) would exceed \(2X\). On an endpoint without such \(q\), there are at
most two primes larger than \(X^{1/3+\varepsilon}\). A pair of failed
primes from the upper medium band therefore saves one excess witness
whenever it occurs. These pointwise bounds justify adding both savings.

The resulting lower density of good endpoints in the dyadic progression is
\[
 1-\lambda+\frac{\log^2(3/2)}8+
 \sum_{j=2}^5 2^{1-j}
 \int_{1/(j+1)}^{1/j}\log(2(1-\alpha))\,\frac{d\alpha}{\alpha}>0.079.
\]
The rational certificate subdivides each of the four bands into 32
intervals \([a,b]\), keeping only mixed pairs with
\(\beta\le1-b\). Each rectangle contributes
\(2^{1-j}\log(b/a)\log(2(1-b))\). The certificate encloses each logarithm
by a positive eight-term atanh series and an explicit geometric remainder.
Summing the dyadic-interval bounds gives the same natural lower density
among \(t<T\). The ratio \(M\) is fixed before all limits and the final
constants do not depend on it.

## The restriction at multiple offsets

The two-prime simplex counts in this proof concern factors of one integer.
At distinct offsets a prime \(p>X^{1/2+\varepsilon}\) and a prime
\(q>X^{1/2+\varepsilon}\) can both occur although \(pq>X\). Their CRT class
has fewer than one endpoint on average in a dyadic interval. The replacement
by a long geometric average in the proof then fails. For H2 at two or more
offsets, unconditioned carry bounds also do not give a lower bound on the
intersection of passing endpoints with the simultaneous smooth-window set.
This argument leaves the full H2 open. Ford and Konyagin established the
one-integer divisibility density without imposing our progression. [Ford
and Konyagin, *Divisibility of the central binomial coefficient*](https://arxiv.org/abs/1909.03903)
