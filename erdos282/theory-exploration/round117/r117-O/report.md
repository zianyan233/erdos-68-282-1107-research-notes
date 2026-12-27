SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R117-O | Reverse dyadic transfer near reciprocal integers, at arbitrarily small scale

**A reduction, not termination.** The reverse of [R109](../../round109/r109-O/report.md)'s implication also suffices on any one arbitrarily small interval. Unlike simply folding the input into a weighted sum, the argument below needs only actual odd greedy shifts. It handles even the resonance at a power of two, where a direct multiplication would leave the fresh domain.

Use positive odd-denominator rationals below $1/3$, fresh as in [R107](../../round107/r107-O/report.md); include zero as finite. Call a nonterminating point bad. For any fixed integer $M\ge7$ consider
$$
\tag{H}
0<y<2/M,\qquad y\ \text{finite, numerator even},\qquad
0\le\lceil1/y\rceil-1/y<1/2
\quad\Longrightarrow\quad y/2\ \text{finite}.
$$
The ceiling here is **ordinary**, not odd. It suffices to prove (H) once, with M as large as desired. Conversely a positive answer to the original question implies it. No claim that (H) follows from the mere existence of a finite expansion of y is made.

## Integer descent

Suppose (H). Whenever y meets its range and reciprocal condition, $y/2$ bad implies y bad. We also always have
$$
1/n+u\ \text{bad}\quad\Longleftrightarrow\quad u\ \text{bad},
\qquad 0\le u<2/[n(n-2)]
$$
for odd $n\ge5$.

From any infinite run take arbitrarily small fresh bad tails. Choose $x=a/b<\eta=1/(4M^4)$ bad, in lowest terms, minimizing a there. Put
$$
 m=\lceil b/a\rceil=2^k c,\quad c\ \text{odd},\quad d=ma-b\in[0,a).
$$
In fact $d>0$ since a unit input with odd denominator is terminal. For every $1\le i\le k$ the reciprocal of $2^i x$ is within $d/(2^i a)<1/2$ below the integer $m/2^i$.

* If $c\ge M$, propagate badness up to $2^k x$ by (H); all inputs are below $1/(M-1)<2/M$. Its odd choice is c and the remainder is $d/(bc)<x$, with reduced numerator at most d. This contradicts minimality. The same computation with no multiplication applies for $k=0$.
* If $c<M$, choose $j<k$ such that $s=m/2^j\in[M,2M)$, possible since $m>4M^4$. Here s is **even**. Propagate by (H) to $2^j x<1/(M-1)$, then take the legal odd choice $s+1$. The reciprocal lies in $(s-1,s]$, so the positive remainder
$$
 z=2^j x-1/(s+1)
$$
is bad. The point of this intervening step is the exact identity
$$
 2^{k-j}z=\frac{1}{N}+u,\qquad N=c(s+1),\quad u=\frac{d}{bc}.
$$
Here $N\ge M$ is odd and $N<2M^2$; $u<\eta/c$ is within its automatic width. All further doubling outputs have form $y=(1/N+u)/2^l$, $0\le l<k-j$. They are below $2/M$ and meet the reciprocal hypothesis since
$$
 0<2^l N-1/y=\frac{2^l N^2u}{1+Nu}
 <s(s+1)^2\eta<2/M<1/2 .
$$
Hence $1/N+u$ is bad, and so is u. Its reduced numerator is below a and $u<x$, again a contradiction.

The second case is indispensable to this local descent: for $c=1$ the naive $2^k x$ exceeds one.

## A different check if the domain is enlarged

Without the reciprocal condition, halving closure on $[0,2/3)$ is independently sufficient. Adding $1/3$ to any $v\in[0,1/3)$ leaves termination unchanged: the first digit 3 is legal and the fresh tail is v. Thus on the circle of length $1/3$, doubling a bad point yields a bad point. For a bad $x=a/b$ of least numerator on that circle, use the same ordinary ceiling $m=2^k c$ above. When $c=1$ the point $2^k x=1+d/b$ reduces to $d/b$ directly. For $c=3$ it reduces to $d/(3b)$. For $c\ge5$ the point lies below $1/3$, and deleting its first odd choice c works as before. In every case we obtain a smaller numerator. This proof deliberately does **not** use an expansion of a small real interval under doubling to cover all the odd-denominator rationals: the unique odd-denominator inverse of a specified point need not be in that interval.

[check.py](check.py) checks membership in each required band, the literal odd choices, the final strict numerator descent, and resonant synthetic integer inputs. It tests no universal implication of termination.
