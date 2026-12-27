SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R53-O | Four- and five-level gaps before first loss

Work on a fresh reduced suffix of a hypothetical **original odd greedy** survivor, with unbounded numerators and all rises at most three. Let $a_n<P<Q$ with P,Q sufficiently large primes and $P^h Q\mid b_n$, $h\ge1$. Set $H=P^{h+1}, M=PQ,\delta=Q-2P^h$. Under exactly the assumptions of [G8, §4](../../../../math-sprint-20261215/sync-erdos282-odd-greedy-notes/docs/R2_GROWTH.md) we obtain
$$
 \boxed{\quad \delta>2Q/P,\qquad \delta^2\ge 2(1-1/P)Q.\quad}                 \tag{1}
$$
In addition if $\delta^2<4(1-1/P)Q$, then necessarily $h=1$, $\delta\equiv3\bmod4$, and either
$$
 \delta\equiv3\bmod8,\quad \delta\mid P+1,\qquad\text{or}\qquad
 \delta\equiv7\bmod8,\quad \delta\mid P-1 .                                  \tag{2}
$$
These are necessary prime-pair restrictions, not an exclusion of the unbounded case. There is no cap on cancellations.

## 1. Reach $2H$ with both primes present

G8 gives $Q>2P^h$. We use the [fresh step and loss laws](../../../../math-sprint-20261215/sync-erdos282-odd-greedy-notes/docs/THEORY_REPORT.md). Before the first crossing to at least $2H$, a loss of Q costs $\ge Q^2>2H$. A first loss of the indicated P power at input $a<2H$ requires $H\mid g<a$, hence $g=H$ and output $<4$. On the last stretch above $H/2$ up to that input, at least H in height at its end, the G8 argument forces 3 into the denominator. Namely, before loss $g_j<8$ internally so no prime disappears. Cross a multiple of P congruent to 7 modulo 15 near $3H/4$; the two consecutive rises of three forced by [R49 §2](../../round49/r49-O/report.md) insert 3. It survives $g=H$, excluding output 3; output 2 would have to go to 3 without cancellation, also impossible. Thus unboundedness gives the asserted crossing, with both primes still present. The crossing itself has unit cancellation.

More locally, for any $S\ge 200P$ with $S+4\le2H$, consider the first reach of $S+4$ and its last stretch above $S/2$. Every height there is at most $S+6$ and no prime is erased internally. A multiple of P congruent to 7 modulo 15 exists in $[3S/4,7S/8]$ and forces 3 before reaching S **on this stretch**. Consequently all heights from there through this reach avoid multiples of 3. The same argument works with the first reach of $S+2$ when only $S+2\le2H$ is known. No claim about 3 on earlier excursions is needed.

## 2. Two new crossings

Take X in $[0,3M)$ satisfying $P\mid X,Q\mid X+1,X\equiv1\bmod3$. Put $Z=\min(X,3M-1-X)$ and $y=Z-M$. By the short obstruction in G8,
$$
 -P\delta< y,\qquad 2(y+1)<P\delta.                                     \tag{3}
$$
For the second inequality when $Z\le M$, use $P\delta>2$. It suffices henceforth to consider $\delta<Q/10$: otherwise (1) holds and (2)'s premise fails for large P.

* **Gap four.** $S=M+4y=4Z-3M$ is 1 modulo 3; S and $S+4$ are forbidden multiples of the two primes. It exceeds $0.6 M$. If $S<2H$ then $S+2\le2H$ unless $S=2H-1$. In that borderline case the first crossing to $2H$ cannot land exactly at $2H$ since P divides it, so we may still use the local argument through $S+2=2H+1$ (the endpoint is the same first crossing). Before the first reach of $S+2$, the last stretch avoids 0 modulo 3 near S. The crossing cannot land at $S+2$ or $S+4$, and landing at $S+3$ would require a rise by 3 from the forbidden S or a rise by 2 from $S+1$. Rises are odd. Thus $S\ge2H$, in fact strictly since S is odd. We have $4y>-P\delta$.
* **Gap five.** $T=M-5(y+1)=6M-5Z-5$ exceeds $0.75M$, is 2 modulo 3, and T and $T+5$ are forbidden. If $T+4\le2H$, look at the last upcrossing of T before the first reach of $T+4$. The only heights strictly between T and $T+4$ available are $T+2,T+3$. Hence the crossing and exit force
$$ T-1\ \to\ T+2\ \to\ T+3\ \to\ T+6. $$
At both middle heights 3 must be square modulo the height: apply $U d_{\rm prev}^2\equiv V$ from [R42 §1](../../round42/r42-O/report.md) for successive jumps U,V; all jumps here are rises. In particular neither height is divisible by 4 or by 3. All odd prime factors are $\pm1\bmod12$ by quadratic reciprocity. The even member is twice an odd integer of residue $\pm1\bmod12$. Since $T+2\equiv1\bmod3$, if it is even then $T+2\equiv22\bmod24$; otherwise $T+3\equiv2\bmod24$. Thus
$$ T+4\le2H \ \Longrightarrow\ T\equiv20\text{ or }23\bmod24.             \tag{4} $$

## 3. Convert the asymmetric interval to a prime gap

Let $e=1$ when $Z=X$ and 0 otherwise. Write $y+e=Qv$; then $P\mid\delta v+1-2e$. In particular v is a nonzero integer. If negative, $4Q|v|<P\delta$ by gap four; if positive, $2Qv<P\delta$ by (3). Also $\delta|v|\ge P-1$: the only smaller possibility is $\delta v=2e-1$, forcing $\delta=1$, impossible from $2Q|v|<P\delta$. This proves (1).

Now suppose $\delta^2<4(1-1/P)Q$. Equation (1) precludes $h\ge2$ since then $Q>2P^2$. We must have $v>0$ and $\delta v<2(P-1)$, hence $\delta v=P+2e-1$ and v is even. Also $4Qv>P\delta$, so $T+4\le 2H$ for large P. Write $s=1-2e$. Then
$$ P=\delta v+s,\quad Q=2P+\delta,\quad T=Q(P-5v)-5(1-e). $$
When $e=1$, T is odd and (4) implies $0\equiv T+1\equiv(3-\delta)(1+v)\bmod8$. When $e=0$, T is even and (4) implies $0\equiv T-20\equiv(1+\delta)(1-v)\bmod8$. In both expansions use $v$ even and $\delta^2\equiv1\bmod8$. This proves (2).
