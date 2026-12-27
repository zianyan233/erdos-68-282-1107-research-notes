SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R103-O | Direct ordinary-counterexample search log

**Status.** No infinite ordinary example or exclusion yet. This log retains only the substitution that could give an actual example. Neither the residue graph nor long finite or even profinite words are enough.

## What would convert a local orbit into an ordinary seed

Write an odd greedy fresh step as
$$
 r=g y,\quad 0<r<2x,\quad b+r=0\bmod x,\quad
 (b+r)/x\text{ odd},\quad g=(r,b^2),\quad b'=b(b+r)/(xg)
$$
with reduced head $x\ge2$ and denominator $b$ odd. Suppose the heads on an infinite legal local trajectory belong to $[2,N]$. Use a cut at an odd head, and discard any primes appearing only in an initial piece of the heads, moving the cut as needed. For the recurrent odd head primes require the same equations locally; $v_p(g)$ is specified by the local gcd rule. Set
$$
 \sigma_{p,i}^M=v_p(x_i g_i)-\min(M,v_p(2b_i+r_i)).
$$
A sufficient condition for **an ordinary infinite family** is, for every recurrent prime (including two unless omitted below), that for some finite M,
$$
           \sup_{n\ge0}\sum_{i<n}\sigma_{p,i}^M<\infty.
$$
No stationarity or word periodicity is required.

Indeed, set $L_p$ so that $p^{L_p}>2N$. At each tracked prime require initial agreement to depth $H_p>\max(L_p+1,M)$ plus the displayed supremum. At row i agreement to depth $h=H_p-\sum_{j<i}\sigma_{p,j}^M$ fixes all gap, gcd and parity tests at this prime, and the difference of outputs has order at least $h-\sigma_{p,i}^M$ by the secant formula. Here $H_p$ denotes the total starting depth including the supremum. At each untracked odd prime $p\le 2N$ give the ordinary denominator order at least $L_p$. Then $p\nmid x_i,y_i$ always, $v_p(g_i)=v_p(r_i)$, and this high order persists. Larger primes need no tests. CRT and a sufficiently large representative $b>3x$ now give a genuine ordinary seed, and in fact a progression. The size bound $r<2x$ proves that the specified choices are the actual least odd ones.

If every even head has order one or two at two, omit two except for initial oddness. At two the pair odd $x$ to even $y$ to odd $z$ has first numerator $b(b+gy)$ independent of odd b modulo $2y$'s two-part: it is $3\bmod4$ for $v_2(y)=1$ and $5\bmod8$ for $v_2(y)=2$. Thus the second digit is odd automatically once the pair passes the dyadic test on one odd input. The next denominator is odd.

For a periodic word, a finite certificate needs only local balls returning into themselves (or into one another in a finite cycle). At odd p, whenever $p\nmid xg$ and the ball contains the critical center $-r/2\bmod p^h$, the output on the ball is prescribed modulo $p^{2h}$ by square completion. This can supply the extra digit burned at a future $p\mid x$. A positive average cost instead of nonpositive leaves this construction incomplete; sparse sets of possible integers cannot repair that logical gap.

## Search scratch

[scout.py](scout.py) builds candidate supports by angular arcs and joint residue projections. This is an exploratory search restricted to unit denominators at odd head primes and is **not** an exclusion of missing seeds. For $S=(3,5,7,11,13,17,19,23,29,31,37,41)$, odd squarefree parts, $N=150$ and dyadic orders at most two, the one-prime pass retains a graph of 335 rows / 559 arcs; the $(3,5),(3,7),(5,7),(3,5,7)$ passes leave 321 / 523. Residue-level critical marks in a graph do not establish a single path carrying them in the required proportions. The task is to find a word with all returning balls, not to report larger graph scans.

[close.cpp](close.cpp) then used actual finite-depth image balls at each p instead of collecting possible marks. A first visit to an odd p-head allows a fresh post-visit collection; subsequent visits must have enough precision for every row. A repeated full state would therefore require a separate, direct cycle audit. No such state was found in the trial at N=150, auxiliary depth parameter 500, and S as above (315,021 visited states). The length-42 branch was merely a long +1 climb. These are search diagnostics, not a proof of absence. The next test is a complex algebraic reference point giving several periodic local coordinates at once.
