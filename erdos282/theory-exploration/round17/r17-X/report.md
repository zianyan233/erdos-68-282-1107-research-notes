SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R17-X — Full splitting is compulsory in every long moving rank-two window

**Paper result on a branch, not termination.** Consider an infinite rational Square Greedy orbit on its ordinary strict suffix. Use the cleared history $M_i=\mathrm{lcm}(D,n_0,\dots,n_{i-1})$, true remainder $R_i$, positive integral $V_i=M_i^2 R_i$, $c_i=[V_i]$ in the positive rational square-class space. Suppose $M_i=n_i^{1+o(1)}$. For a window of 63 residuals starting at $b$, define
$$
 F_b=\prod_{p^e\parallel M_{b+62}\, :\ V_j\in\mathbb Q_p^{\times 2}
                          \ (b\le j\le b+62)}p^e .
$$
**For all sufficiently late such windows of rank at most two,**
$$
                      F_b> n_b^{1/1000}.                           \tag{A}
$$
The two-dimensional span can change with every window. There is no signed exception, including at 2. We count powers, not radicals, and measure against the first root. A sharpened version in §6 locates a shared debit. The result is a necessary condition, not an upper bound on what local splitting can supply.

## 1. Inputs and normalization

Use [R15-X §§1–4](../../round15/r15-X/report.md) and [R16-X §§1–2](../../round16/r16-X/report.md), on their stated subpower branch. These are internal paper inputs, not consequences of testing scripts. Suppose there is a sequence of counterexamples with starting roots tending to infinity. Extract the equality pattern and all needed logarithmic limits, using the log of the first root as unit. There are only finitely many offsets and all log scales are comparable. We also use a new unit at an interior index, its limiting log height; this only **decreases** the error budget. In each local calculation $r_0=1$.

With $g_i=(M_i,n_i),s_i=M_i/g_i,t_i=n_i/g_i$, denote normalized limiting logs of $M_i,s_i,t_i$ by $r_i,a_i,a_i$ respectively. Then
$$
 M_{i+1}=M_it_i,\qquad r_{i+1}=r_i+a_i,\qquad
 r_i/2\le a_i\le r_i.                                                  \tag{1}
$$
Each class is nonzero eventually. Thus at most three letters occur, exactly three in each consecutive 14 positions by R15-X. Every class already occurs twice in the first 28 positions. By R16-X §1 there is **no match** starting at offset 28 or later in this window. This gives 34 consecutive changes. Label each of these edges by its *unordered* endpoints.

For normalized log gcd use $I(u,v)$. We need just the following rules:

* Different edge labels give $I(s_i,s_j)\le10^{-3}$. Indeed away from a part of squared size dividing $4V_{i+1}$, $s_i$ is supported on primes splitting $c_i c_{i+1}$ by $V_{i+1}=t_i^2 V_i-s_i^2$ and the local square test of [R14-F §2.3](../../round14/r14-closeout/revised_F.md). Different edges among three nonzero letters in rank two have independent products. Their common good primes split the whole span. Use (A)'s assumed failure and $s_i,s_j\mid M_{b+62}$. This does not require a common source and does not apply to two orientations of the same label.
* For any earlier purchase $t_i$ of the same source letter as a later change $j$, $I(t_i,s_j)=0$ by R15-X (2). For two changes of the same source at distance two, $\theta=I(s_i,s_{i+2})$ satisfies this dichotomy:
$$
 \theta\le a_i/3\quad\text{or}\quad
 \theta=a_i,\quad a_{i+2}/a_i\in\{3,5,7,\ldots\}.                     \tag{2}
$$
This is R15-X (3): positive overlap gives $\theta=a_i/k$ with odd $k$ and ratio $l/k$ with odd $l$. For $k=1$, $a_{i+2}\ge3(r_i+a_i)/4>a_i$.
* Three consecutive distinct edge labels would give ABCA, impossible by R16-X (3). Five consecutive complete runs of length two give at least ten alternating-star letters ABACABACAB, impossible by R16-X §2.2. Both cited proofs use only the bound on different-edge intersections (for the cycle one can sum three such intersections and use $a_2-1\ge1/8$).

Partition the 34 edges into maximal constant-label runs. Each run consists of alternating letters, and has length at most 12 by the 14-position test. Each **interior** run has length at least two, since an isolated edge between switches would yield three distinct labels (with three letters and no identical neighbors). Put $E=1/200$ as a loose common error allowance in each displayed ledger inequality.

## 2. Joint history ledger

At a run of length $m\ge4$, number its **last four** edges $0,1,2,3$ with sources A,B,A,B. Edge 4 has source A and a different label. Let $R$ be the normalized height at the start of this run and $d$ the mass $a$ of the last edge just **before the run**. Then $d\ge R/3$. Earlier purchases within the run before index 0 have masses $H_A,H_B$ by source, so $H_A+H_B=1-R$. Put $\alpha=d+H_A,\beta=d+H_B,\gamma=H_A$. Use $x,y,z,w=a_0,a_1,a_2,a_3$ in that order, and $\theta=I(s_0,s_2),\phi=I(s_1,s_3)$.

The ledger gives
$$
\begin{aligned}
 x&\le1-\alpha+E,& y&\le1+x-\beta+E,\\
 z&\le1+y-x-\alpha+\theta+E,&w&\le1+x+z-y-\beta+\phi+E,\\
 w&\ge 3z-1+x-y+2\gamma-2E.                                      \tag{3}
\end{aligned}
$$
Here is the divisibility justification. Start with the preceding debit of mass $d$, which divides the history at the run start. Multiply by the older purchases of source A in the run: each is an actual subsequent multiplier of the history. The result divides $M_0$ and overlaps $s_0$ only by the different-edge allowance plus zero directional charges. Take the lcm with $s_0$, multiply by $t_0$, and take the lcm with $s_2$ inside $M_2$. Only the preceding debit and $\theta$ can cost overlap at this last operation. Thus $\alpha+2x+z-\theta\le r_2+E$. The B calculation is identical, starting from the same preceding debit but not adding the two inequalities as disjoint charges. For edge 4 **discard the preceding debit**, include A purchases of mass $H_A+x$, then debit $s_2$, purchase $t_2$ and debit $s_4$. The labels at 2 and 4 differ. This gives $\gamma+x+2z+a_4\le r_4+E$; use $a_4\ge r_4/2$. No line loses more than three different-edge allowances.

## 3. No interior run of four or more

Combining the two bounds on $w$ gives
$$
 2z\le 2-\beta+\phi-2\gamma+3E,\qquad
 x\le 1-\beta-2\gamma+3E\le 2R/3+3E .
$$
Use $2z\ge1+x+y$ and $\phi\le y$. For $m>4$ we have $R\le2/3$, impossible as $x\ge1/2$.

For $m=4$, $\alpha=\beta=d\ge1/3,\gamma=0$. If $\phi\le y/3$, $x+2y/3\le1-d+3E$, impossible since $y\ge3/4$. Hence $w\ge3y$. If $\theta=x$ then $z\ge3x$ and $6x\le2-d+y+3E\le3-2d+x+4E$, impossible. So $\theta\le x/3$. From (3) and the lower bound on $z$,
$$
 y\ge 7x/3-1/3-2E,\qquad
 (5/2)y\le3/2+x+(5/2)E
$$
where the second inequality uses $3y\le1-d+x+z+E$ and $2z\le2-d+y+3E$. These are incompatible already at $x=1/2$, and the gap increases.

## 4. No interior run of three

Number a complete interior three-edge run from 0: the word with neighbors is C A B A B C. Let $d=a_{-1}$ and $x,y,z,w=a_0,a_1,a_2,a_3$. Here $d\ge1/3$. As before $x\le1-d+E$, $y\le1+x-d+E$, $z\le1+y-x-d+\theta+E$. In addition
$$
            w\le1+y-d+\theta+E,\qquad
            w\le1+x+z-y-d+E .                                      \tag{4}
$$
For the first, combine $s_{-1},s_0,s_2,s_3$ by lcm; **do not include** $t_0$. Only $s_0,s_2$ have the same label. For the second, take the lcm of $s_{-1},s_1$, then multiply by $t_1$ and combine with $s_3$. The last overlap with $t_1$ vanishes by the source rule. Each inequality needs at most five small overlaps.

Since $2w\ge1+x+y+z$,
$$
 3y-1-x+2d-2E\le z\le1+y-x-2d+2\theta+2E,
 \qquad y\le1-2d+\theta+2E .
$$
Thus $\theta\ge3/4-1/3-2E>x/3$. By (2), $\theta=x$ and $z\ge3x$. The decisive step is to reuse the **old** bound $z\le1+y-d+E$ from the preceding debit and the two A starts. Together with $z\ge3y-1-x+2d-2E$, it gives
$$
        3x-1+d-E\le y\le1+x/2-3d/2+3E/2.
$$
Hence $5x\le 4-5d+5E\le7/3+5E<5/2$, impossible. This short contradiction was isolated by the rational red-team projection, replacing a weaker attempt to bound which runs could follow a three-edge run.

## 5. Closing the word argument

There are at least $34-24=10$ interior edges. By §§2–4 the interior runs all have length two. Since the alphabet has three letters, five such consecutive runs force the repeated star forbidden by R16-X. This proves (A).

## 6. Stronger localization and boundary

The proof only needs a bound $10^{-3}$ on the normalized log gcd of two different-label debits, including for the cycle and star exclusions. For the latter use the different-label inequalities in R16-X §2.2 with the same gcd budget; its derivation only invokes those pair bounds. In fact, if the fully split part of **each** such pairwise gcd were at most $n_b^{1/1000}$, the negligible nonsplit loss in §1 would still give every limiting intersection at most $10^{-3}$. The same contradiction applies. Thus in the last 34 edges some pair with different labels has a **fully split common part** exceeding $n_b^{1/1000}$ eventually.

We have not proved the arithmetic scarcity of those simultaneous split factors. The price is for actual repeated integer layers in a bounded window, not a statistical assumption on prime distribution. A sequence changing through independent classes or a high-lift trajectory is not eliminated.

## 7. Why the price alone is not a contradiction

Here is an explicit countermodel to the *ledger-only* inference. For a fixed horizon take different primes $p_i$ for $i=-2,-1,0,\dots$ and one reserve prime, all $1\bmod136$. Alternatively the checks in [model.py](model.py) simply select primes $1\bmod4$ splitting 2 and 17. For arbitrary finite supply one elementary construction is to take a prime divisor of $\Phi_{136}(136P)$ where $P$ contains any primes to avoid, with argument as large as needed. The polynomial has constant 1, so this prime misses $136P$ and the argument has exact order 136 by the separability of $X^{136}-1$ there. Quadratic reciprocity gives the indicated splits.

Assign classes $2,17,34$ cyclically. Choose $t_i$ a positive fourth power of $p_i$ with $\log t_i=(1/2)(3/2)^i L+O(1)$ as $L\to\infty$. Start $M_0$ with $t_{-2}t_{-1}$ and a reserve power of log $(4/9)L+O(1)$. Put
$$
 s_i=t_{i-1}t_{i-2}^{3/4},\quad n_i=(M_i/s_i)t_i,\quad M_{i+1}=M_it_i.
$$
These are true LCM updates. The logs of $s_i,t_i$ are each half the log of $M_i$ up to bounded error. Same-source purchases and debits at distinct starts are supported on disjoint primes. Every adjacent pair of debits overlaps at fully split primes. Yet with the indicated representatives the actual lift equation fails already on the edge $17\to34$ modulo 8 (both factors odd). These are not prescribed greedy roots and this is **not** a counterexample to the original conjecture. The missing upper bound needs more than such local support, return disjointness and growth exponents.
