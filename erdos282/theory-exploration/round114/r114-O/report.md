SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R114-O | A variable-word attempt at a single ordinary counterexample

**Stopped without a certificate.** Rather than require a fixed infinite numerator word, allow the low dyadic digits to choose the next head. A *closed* nonempty collection of states of the following kind would give genuine ordinary infinite starts. Neither a local path nor one cycle obtained by choosing a convenient child would suffice.

Use the fresh equations of [R103](../../round103/r103-O/report.md): $x n=b+r$, $r=g y$, $0<r<2x$, $g=(r,b^2)$, $b'=b(b+r)/(xg)$. Keep the denominators units at a finite set P of odd primes; untracked odd primes through $2N$ can be taken at high order and remain there. Thus at every raw gap the fee g is its full odd part external to P, and the new head y uses only primes of P and two. Restrict heads to $2\le y\le N$.

After a row $(x,r,g,y)$, retain a product of nonzero unit balls at P. At two impose only what the parity and previous row already give. If y is even, the next raw gap u must satisfy
$$
 xg u=-1\pmod{\gcd(8,2y)} .
$$
Indeed $xg b'=b(b+g y)$ and $b'+u=y n'$ with $n'$ odd. If y is odd only parity matters at two. The odd parts of y determine u modulo each of their prime powers from the retained balls, requiring depth strictly greater than the corresponding valuation. Hence if $y=8z$ for z odd, the two possible gaps are **both** $u,u+y$ for the lower representative u. More generally use every child spaced by $8\operatorname{oddpart}(y)$ below $2y$ when $8\mid y$; otherwise just one child. Discarding the extra dyadic precision is a restriction of the proposed certificate, not a description of all histories.

For **every** child require a valid next head and a product containing the image of our balls. For $a\bmod m$ at p, m a p-power, let q be the p-part of y. With $m>q$ the prescribed row maps to a ball of modulus
$$
 m\gcd(2a+u,m)/q
$$
or any coarsening still fixing a unit residue. This follows by taking differences of the quadratic numerators. A finite closed family would be realized by CRT at any state: start at head y with an odd denominator in the indicated odd balls, with the indicated dyadic condition if y is even and with the high orders outside P. Choose the representative above $3y$. All actual choices remain inside the family and are precisely the legal greedy choices. The starting denominator need not be reached from the preceding row.

[cover.cpp](cover.cpp) screens candidates. Each node is a preceding row. Each option is a set of mandatory children. Remove unsupported options, sinks and sources, then search for a necessary cycle after fixing the child of **least** new head (breaking ties by first raw gap). This policy is just a rejection test on the proposed closed families; the other children may in reality have extra restrictions. Search from the branching nodes. The p-parts of balls are capped at the largest power through H or $p^2$, whichever is larger; head p-parts must be strictly smaller. Track possible balls independently at the odd primes while following one common path. At cap $p^2$ the initial unrestricted depth-two balls are compressed by residue at p until an image fixes a second digit or a division uses it. A repeated set of images is a candidate only. The optional projection passes (flag 1 in place of 0 for iterative projections) are not needed for the results below.

~~~
TMPDIR="$PWD" c++ -O3 -std=c++17 cover.cpp -o cover
./cover 300 500 6 150000 0 3 5 7 11 13 17 19 23 29 31 37 41 43 47
./cover 300 500 6 150000 0 5 7 11 13 17 19 23 29 31 37 41 43 47
./cover 140 130 4 100000 0 3 5 7 11 13
./cover 100 130 5 100000 0 3 5 7 11 13 17 19 23 29 31
python3 -B check.py
~~~

The first two trials reached 36,690 and 32,185 states respectively with no candidate. [check.py](check.py) rebuilds the two smaller trials with explicit full ball lists and direct dyadic checks, agreeing on 125 and 590 states, maximum path depths 6 and 9. No unrestricted exclusions, no transfer from profinite coordinates and no ordinary counterexample are inferred. The trial gives no reason to spend more effort increasing the caps.
