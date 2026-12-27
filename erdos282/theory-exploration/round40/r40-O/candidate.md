SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R40-O | Can we charge rare large rises without a size cap?

Within an infinite original odd survivor, take k primes of the denominator in $[X,2X]$. Count L rises exceeding three through the event reducing this list to at most one prime by **first full erasures**. If that event never occurs then either infinitely many such rises occur or the heights stay bounded by a shifted pair obstruction; state hypotheses explicitly. Target a bound of the form $k\le 2+O(L)+O(\log Y/\log X)$ for initial height Y.

On an interval until the next payment, with l exceptional rises, the input is below $2^l y + 3ps(2^{l+1}-1)$ using the shifted pair barrier and $a_{i+1}<2a_i$ on exceptional steps, where p is the paying prime and s a remaining partner. Since $s\le 2p$, after r simultaneous erasures the output is below
$$ 2^{l+1}y/X^{2r}+12(2^{l+1}-1)/X^{2(r-1)}. $$
For $l=0$ the starting height should be at least X by the proof of (G8), applied only until the first exponent loss. Check the possible use of the step after the loss (a numerator 2 on an infinite survivor can only continue to 3). Thus low outputs with a pair remaining consume a distinct future exceptional rise. Use a clipped height potential $\max(X,y)$ and charge one missing factor for each such restart. Treat the last event separately. If a sharp constant fails, retain a rigorous weaker bound including simultaneous losses.

[Trial](jumps.py): the first crude inverse recursion with additive $24X^2$ gave exit 1 already at X=41, k=3, (0,0). Changing it to the geometric sum with $12X^2$ per segment still failed at (1,0), exit 1. The correct improvement is to compare $3ps$ with $6p^2$ **before** bounding the cost by $X^2$. This passed 29,520 short schedules; not a proof. Extend to arbitrary l, r and segments with a large terminal gain but no erasure yet.
