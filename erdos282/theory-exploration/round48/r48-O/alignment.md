SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# First-window escape even when every pair of supplied primes is allowed

Fix $B>0$, let p run through large primes, $X=p$, $Y=\exp(p^{1/B})$. Use only p and all primes $s\equiv1\bmod 3p$ in $[Y,(1+1/p)Y]$. By the Siegel–Walfisz input used in [R27 §1](../../round27/r27-O/report.md), applied at the two endpoints with fixed logarithmic exponent greater than B, their count is
$$
 k\sim\frac{Y}{2p(p-1)\log Y}.
$$
The short relative width is a reciprocal logarithmic power, so the subtracted errors are negligible. For example $B=3/5$ gives order $Y/(\log Y)^{11/5}$, within the new large-band size hypothesis for $\epsilon<1/20$. This example lacks the many small primes required in [the theorem](report.md).

In $[p,pY/2]$ there is **no** pair of multiples of the supplied primes in lanes 2 then 1 modulo 3 with gap $8\le d\le p/10$. Two multiples of p are too far apart. A large-prime multiple is $ns$ with $1\le n\le p/2$. For different n the corresponding bands are separated by at least $Y/2$. At equal n different multiples have distance at least $3p$ by the prime progression. Finally if $y=ns$ and $p\mid y+d$ then $p\mid n+d$, impossible by size. If $y+d=ns$ and $p\mid y$, then $n=d$ and $y=d(s-1)$ is 0 modulo 3, not 2.

This is a counterexample **only to geometric availability of the oriented pairs**, not an odd greedy path or a counterexample to an excess bound. It includes the reverse assignment and pairs internal to the large list. A wider band without the internal-pair guarantee is in [the candidate](candidate.md).

[Exact enumeration](align.py) · [Comparable-band search](escape.py)
