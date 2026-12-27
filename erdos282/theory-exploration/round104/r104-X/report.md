SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


# R104-X | Rejected exact-orbit search

Purpose: find an **infinite** ordinary rational orbit by a finite cycle of rational-function identities, not by simulating long terminating prefixes. No usable cycle was found; no claim about arbitrary trajectories follows. Reproduce with python3 -B verify.py here.

A state has $F=A/B$ monic, actual remainder $c F(t)$, and a proposed root $n$ with $n^2=R(t)/c$. An edge needs
$$A/B-1/R=\lambda A'(T)/B'(T),\qquad c'=\lambda c.$$
Here primes denote the next state, not derivatives. Search for cycles of these identities in bounded pole dictionaries; a successful candidate would also require an infinite integer specialization and the ordinary cell inequalities. Write $r=\deg R$, $h=\deg B$. A cycle at infinity must have $2(\deg T)r'\ge3r$ and $(\deg T)h'\le h+r$, hence $r\le h\le2r$. Pole orders of R are forced at all factors where B and $B'(T)$ have unequal orders. After clearing denominators, the coefficient conditions are linear. When an edge admits free coefficients the search also propagates actual functions into it from isolated solutions.

* search.py, graph.py, sweep.py: $T=T_d$ with $T_d(u+1/u)=u^d+1/u^d$, $1\le d\le6$. The allowed factors are cyclotomic traces of orders up to 24 for B, with $h\le10$ and even interior multiplicities. In R allow a square times either or both of $t-2,t+2$: this attempts to use the integer traces **and anti-traces** of powers of quadratic units. The cycling graph recovered only the following change of notation for the familiar halving:
$$F(t)=1/(X-2),\qquad n^2=(X+2)/c,\qquad X'=X^2-2,\qquad c'=4c,$$
where $X=T_j(t)$. The checker independently evaluates these identities at more points than their degrees on every retained edge. They cannot supply a rational orbit: the square gap $h_*^2=n^2-1/(cF)$ equals $4/c$, and $n'=n^2/h_*-h_*/2$ on the positive large branch. Two consecutive integral roots force $h_*$ rational (by the formula and rational $h_*^2$), then integral by the monic quadratic, impossible as $h_*$ halves indefinitely.
* maps.py: allow map changes among the listed monic integer maps and use 1714 polynomial square denominators, of degree through 12. The run recovered no cycling component. This is a finite **construction search**, not a classification of functional equations. In particular there is no implication from the failure of this dictionary to a general rational input.

The two runs produced respectively 28 surviving trace edges and zero further edges after graph pruning. The intended follow-up is a different mechanism, not increasing these search limits.
