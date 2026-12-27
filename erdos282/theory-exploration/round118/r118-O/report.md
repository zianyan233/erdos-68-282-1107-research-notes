SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R118-O | A hypothetical infinite run is forced through signed triples

**Direct criterion; the last step remains open.** It would suffice to prove termination for sufficiently small *legal* rational inputs of the form
$$
\tag{1} \left|\frac1{2r}+\frac1{2s}-\frac1t\right|,
\qquad r,s,t\in\mathbb Z_{>0},\quad v_2(r)=v_2(s)=v_2(t).
$$
In fact along **each** hypothetical infinite ordinary trajectory every sufficiently late odd reduced numerator gives (1). Usually one can insist $r=s$, i.e. the input is a difference of two even reciprocals. The argument below addresses even the exceptional case where all late choices are new primes and the numerators grow almost exactly by doubling. Neither actual existence of these triples as bad inputs nor their finite normalization is proved. Finiteness for sums of other signs is not assumed.

Use fresh reduced inputs $a/b$ as in [R107](../../round107/r107-O/report.md), with b odd, and the true row
$$
 n=\lceil b/a\rceil_{\rm odd},\quad R=an-b,\quad
 g=\gcd(R,bn),\quad a'=R/g,\quad b'=bn/g .
$$
On an infinite run $a>1$, $0<R<2a$, and parity of the numerator alternates. All later arguments concern that same run.

## The denominator supplies enough divisors

Write $\tau$ for the number of positive divisors. The ratio $\tau(b)/a$ strictly increases. More precisely,
$$
 g\tau(b')\ge2\tau(b),
$$
with 3 in place of 2 unless n is a prime not dividing b. For $g=1$ this follows from $(n,b)=1$ (any shared prime divides R). Otherwise every prime of g divides b and n by reducedness. At an odd such prime write $e=v_p(b)$, $f=v_p(n)$ and $h=v_p(g)>0$. Its contribution to $g\tau(b')/\tau(b)$ is $p^h(e+f-h+1)/(e+1)$. This is increasing as h goes from one to $e+f$ because each successive fraction contributes at least $1/2$. At one it is already at least p. The other prime factors do not decrease the quotient. Finally $a'<2a/g$.

Thus either the ratio eventually exceeds one, or all late n are distinct new primes. In the latter alternative, if the ratio stays bounded, $a$ tends to infinity, and $a_i/2^i$ tends to a positive limit (the divisor count doubles at every sufficiently late row). This is a dichotomy for single orbits, not a statistical statement.

On any odd head, if two distinct divisors of b coincide modulo a, take $E>F$ with $E-F=Ha$. Then H is even, and
$$
 a/b=1/(Hb/E)-1/(Hb/F).
$$
Both denominators have equal positive dyadic order, so this is (1) with $r=s=Hb/E$, $t=Hb/F$. In particular this always works once $\tau(b)>a$.

## The prime-choice exception

It remains to handle odd heads with distinct divisor residues when $\tau(b)/a\le1$ on the whole run. Write $b_i$ for the successive denominators. Eventually $b_{i+1}=b_i n_i$ with $n_i$ a new prime. Set $D_i=\{d:d\mid b_i,\ d>0\}$ and $d_i=|D_i|$. At all large i, $n_i>b_{i-1}$: indeed $n_i\ge b_i/a_i=b_{i-1}n_{i-1}/a_i$ and $n_{i-1}/a_i\to\infty$. For that last assertion, the reciprocals $q=b/a$ grow by $q'=q+q^2/(n-q)>q^2/2$ while $a_i<2^i a_0$.

The number $C_i$ of ordered **integer** solutions $E+F=2G$ in $D_i$ is $o(d_i^2)$. For large i, $D_{i+1}=D_i\sqcup n_i D_i$. All three entries in one part contribute $2C_i$ altogether. A mixed triple has exactly one term divisible by the odd prime $n_i$, because two imply all three. Once its position is fixed, choose one of the other entries in $d_i$ ways. The remaining entry not divisible by $n_i$ is fixed modulo $n_i$, and has at most two possibilities in $D_i$: each of $D_{i-1}$ and $n_{i-1}D_{i-1}$ is injective modulo $n_i$ since $n_i>b_{i-1}$. The final integer entry is determined by equality. Thus $C_{i+1}\le2 C_i+6 d_i$, giving $C_i=O(i d_i)=o(d_i^2)$.

In contrast the residue representatives in $[1,a_i]$ have fixed positive lower density $\tau(b_0)/a_0$ there if they are distinct. The elementary dense-progression argument below gives $\gg a_i^2$ ordered progressions among the representatives. They yield triples $E,F,G\mid b_i$ with $E+F\equiv2G\bmod a_i$. Not all can be integer progressions. Take $H=|E+F-2G|/a_i>0$; it is even since $a_i,E,F,G$ are odd. Formula (1) follows with
$$
 (r,s,t)=\frac{H}{2}\left(\frac{b_i}{E},\frac{b_i}{F},\frac{b_i}{G}\right).
$$
This disposes of the exception in the reduction. A proof of termination on all triples (1) would therefore exclude every infinite input, as bad trajectories have arbitrarily small tails with odd heads.

## Self-contained dense-progression step

For every fixed $\rho>0$, all sufficiently large subsets of $[1,N]$ of density at least $\rho$ (N sufficiently large depending on $\rho$) have a nonconstant three-term arithmetic progression. Here is the density increment argument. Embed the interval in $\mathbb Z/(2N+1)$, so three-term progression equations on it are unchanged. Use normalized averages. For the indicator f of the set and $g=\alpha 1_{[1,N]}$ with its current density $\alpha\ge\rho$, the trilinear average
$$
 T(u,v,w)=\mathbb E_{x,h}\ u(x)v(x+h)w(x+2h)
$$
has $T(g,g,g)\gg\rho^3$, by counting small positive h, whereas in the absence of a nonconstant progression $T(f,f,f)=O(1/N)$. By linearity in each slot, some Fourier coefficient of $f-g$ has magnitude $\gg\rho^3$: the expansion is the sum over frequencies k of $\widehat u(k)\widehat v(-2k)\widehat w(k)$, and Cauchy–Schwarz plus Parseval bound the other two factors jointly by one (2 is invertible). The coefficient is not at frequency zero.

Consequently for some real $\theta$, $|\sum_{j=1}^N(f(j)-\alpha)e^{2\pi i\theta j}|\ge cN$ with fixed $c=c(\rho)>0$. Pigeonholing gives $1\le d\le\lceil\sqrt N\rceil$ with $\|d\theta\|\le1/\lceil\sqrt N\rceil$. Partition each residue class modulo d in the interval into consecutive blocks of length $L=\lfloor c\sqrt N/100\rfloor$, leaving fewer than $dL$ entries. The phase varies by less than $c/10$ within each block, and the leftovers are fewer than $cN/20$ for large N. Hence the sum over blocks of the absolute discrepancies $|\sum (f-\alpha)|$ exceeds $cN/2$, while their signed sum has magnitude below $cN/20$. One block has density at least $\alpha+c/5$. Iteration at most $\lceil5/c\rceil+1$ times contradicts density at most one if N was sufficiently large initially; each block, after rescaling, inherits absence of nonconstant progressions.

For the count, choose fixed L sufficiently large for the existence assertion at density $\rho/2$. For each $1\le d\le\rho N/(8L)$, among intervals of length L and step d contained in $[1,N]$, a positive proportion of starting positions have density at least $\rho/2$: summing over positions in each slot loses at most $(L-1)d$ points of the original set per slot. Thus $\gg_\rho N^2$ such blocks supply progressions, and any particular nonconstant progression occurs in at most $L^2$ of the blocks (its first two slot indices prescribe the step and start). This proves the stated count without a prime-modulus assumption.

[check.py](check.py) replays exact original rows, verifies the signed conversions, and separately tests the divisor count recurrence. These are controls for the reduction only.
