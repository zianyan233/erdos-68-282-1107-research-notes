# 01 · Factorial anchors and mixed-modulus rigidity

The label on a section governs its definitions, assertions and derivations. This
answers the probability-law question in the square archive's
‘adelic-residue-postmortem.md’, not the termination problem.

## [PROVED] Statement

Write $\widehat{\mathbb Z}$ for compatible residues at all positive integer
moduli, with its coordinate sigma field. Let $T$ have any probability law
there, $\|x\|=\min_{a\in\mathbb Z}|x-a|$, and
\[
 D(a/b)=\mathbb E\|a(T\bmod b)/b\|,\quad b>0,\qquad
 \delta(Y)=\sup_{n\in\mathbb N,\ n\ge Y}D(1/n^2).
\]
Passing to a common denominator by compatibility proves well-definedness
and the triangle inequality. If **either**
\[
 \sum_{i\ge0}\delta(4\exp((3/2)^i))<\infty,\qquad\text{or}\qquad
 D(1/n^2)\ll(\log\log n)^{-\epsilon}\quad(\epsilon>0)
\]
holds, then $T$ belongs almost surely to the diagonal copy of $\mathbb Z$
and $D(q)\to0$ as rational $q\to0$. The second condition need not supply
the first summability estimate; the proof uses a sparser test.

## [PROVED] Two elementary ingredients

For $K\ge1$, $a=\|\alpha\|$,
\[
 K^{-1}\sum_{k=1}^K\|k\alpha\|\ \ge\ \tfrac1{16}\min(1,Ka).
\]
If $Ka\le1/2$, the mean is $(K+1)a/2$. Otherwise $K\ge2$.
If $a\ge1/4$, take $h=1$; else take $h=\lceil1/(4a)\rceil$.
Then $1/4\le ha\le1/2$, and $h\le\lceil K/2\rceil$.
Pair $k$ with $k+h$ for $0\le k\le K-h$. Each pair costs at least $1/4$,
each term occurs at most twice, and the term at zero vanishes.
There are at least $K/2$ pairs, as required.

Here is a short proof of the four-square input. For vectors $(r,v)$ with
three-vector $v$, use the product
$(r,v)(s,w)=(rs-v\cdot w,rw+sv+v\times w)$ and conjugation
$(r,v)^*=(r,-v)$. Squaring the four coordinates and using
$|v\times w|^2=|v|^2|w|^2-(v\cdot w)^2$ gives multiplicativity of the
sum of squares, and $qq^*=(|q|^2,0)$. Thus it suffices to represent primes.
Two is immediate. For odd $p$, the two sets $x^2,-1-y^2$ of residues
each have $(p+1)/2$ elements, so they intersect. Taking centered
representatives gives $0<1+x^2+y^2<p^2$ divisible by $p$.
Choose minimal $1\le m<p$ with $|q|^2=mp$. If $m$ is even, pair
coordinates of equal parity, replacing each pair by its half-sum and
half-difference, halving the norm. If $m>1$ is odd, reduce $q$ to
centered $r\bmod m$. Then $|r|^2=mn<m^2$; $n=0$ would give $m\mid p$.
As $qr^*\equiv qq^*\equiv0\bmod m$, the integer vector $qr^*/m$
has norm $pn$, also impossible. Hence $m=1$. Zero uses four zeros.

## [PROVED] Amplification and prime averaging

For integer $X\ge2$ put $A_X=(X!)^4$, $K=X^8-1$ and
$\delta_X=\delta(A_X/X^4)=\delta(((X-1)!)^4)$. Write $s_L$ for the
representative of $T\bmod L^2$ in $[-L^2/2,L^2/2)$. If $A_X\mid L$,
every $1\le k\le K$ has four base-$X^2$ digits $a_i<X^2$.
Write each $a_i$ as four squares. Each nonzero summand after scaling
is $d^2$ with $d=mX^i$, $1\le m<X$, $0\le i\le3$. Both $m$ and $X$
divide $X!$, so $d\mid(X!)^{i+1}\mid A_X$ without any coprimality
assumption, and $d\le X^4$. Delete zero summands. Compatibility gives
$\mathbb E\|d^2s_L/L^2\|=D(1/(L/d)^2)\le\delta_X$.
The triangle inequality and averaging therefore give
\[
 \mathbb E\min(1,K|s_L|/L^2)\le256\delta_X,\qquad
 \Pr(|s_L|>2L^2/X^8)\le256\delta_X
\]
since $2K\ge X^8$. No union bound over digits of different $k$ was used.

For $X<p\le X^3$ prime apply this to $A_X$ and $A_Xp$. Outside
probability $512\delta_X$, the difference of the centered residues is a
multiple of $A_X^2$ of absolute value at most
$2A_X^2(X^{-8}+X^{-2})<A_X^2$. Hence the two are equal and
$T\equiv s_{A_X}\pmod{p^2}$.

Set $Y=X^2$ and use the **same** set $\mathcal P=(X^2,X^3]$ of primes
for both anchors. It lies in both admissible intervals. For each anchor
the expected fraction of inconsistent primes is at most $512\delta_X$
by linearity and monotonicity. Markov at $1/10$ and a union bound give
at least $4|\mathcal P|/5$ common good primes except on a set of
probability at most $10240\delta_X$. No independence is assumed.

## [PROVED] Exact CRT and passage to the limit

For clarity, the needed Chebyshev lower bound follows from
$4^m/(2m+1)\le {2m\choose m}\le (2m)^{\pi(2m)}$: the central
coefficient is the largest, and for each $p$ the valuation is the sum
of $\lfloor2m/p^i\rfloor-2\lfloor m/p^i\rfloor\in\{0,1\}$.
With $m=\lfloor x/2\rfloor$ this gives $\pi(x)\ge x/(2\log x)$ for
all sufficiently large $x$. Thus
$|\mathcal P|\ge X^3/(6\log X)-X^2\ge X^3/(12\log X)$ eventually.
The product of the common prime squares divides $s_{A_X}-s_{A_Y}$
and has logarithm at least $(4/5)4\log X\,|\mathcal P|\ge4X^3/15$.
A nonzero difference has log absolute value at most
$2\log A_Y\le8Y\log Y=16X^2\log X$, a contradiction for large $X$.
Consequently
\[
 \Pr(s_{A_X}\ne s_{A_{X^2}})\le10240\delta_X .
\]

Take $X_i=2^{2^i}$. At least $\lfloor(X_i-1)/2\rfloor$ factors in
$(X_i-1)!$ are at least $(X_i-1)/2$, so
$\log(((X_i-1)!)^4)\gg X_i\log X_i$. This eventually exceeds
$\log4+(3/2)^i$ and its logarithm is $\gg2^i$. Either hypothesis
therefore makes $\sum_i\delta_{X_i}$ finite (the second gives
$O(2^{-\epsilon i})$). The sum of the probabilities beyond index $m$
tends to zero, so almost surely the centered representatives stabilize
to a single integer $Z$. Every fixed modulus eventually divides
$A_{X_i}^2$, hence all residues agree with $Z$. For any $M$,
$D(q)\le M|q|+\Pr(|Z|>M)/2$; send $q$ to zero then $M$ to infinity.

## [PROVED] Decay alone is insufficient

Take $r_2=2$, $L_j=(r_j!)^2$, $S_j=\sum_{i=2}^j L_i$ and
$r_{j+1}=\lfloor\sqrt{j^2 S_j}\rfloor+1$. The sequence strictly
increases. Take independent Bernoulli digits of means $1/j$ and put
$T=\sum_{j\ge2}\xi_jL_j$; every fixed residue is eventually constant.
If $r_j<n\le r_{j+1}$, all terms after $j$ vanish modulo $n^2$,
including at the right endpoint. Thus for $j\ge3$,
\[
 D(1/n^2)\le S_{j-1}/r_j^2+1/(2j)<(j-1)^{-2}+1/(2j).
\]
Yet the chance of no success from $m$ through $k$ is $(m-1)/k$,
so almost surely there are infinitely many successes. Modulo
$r_{j+1}^2$ the centered residue is exactly the partial sum through
$j$, since $S_j<r_{j+1}^2/j^2$. Those sums are unbounded, whereas
an ordinary integer eventually equals all its centered representatives.
This proves non-integrality almost surely; no further discontinuity
claim is needed.

## [EXACT COMPUTATION] Reproduction

Run `python3 -B scripts/verify_profinite.py`. It checks finite identities,
not either limiting assertion.
