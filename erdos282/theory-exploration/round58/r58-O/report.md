SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R58-O | A pointwise prime gap and three residual classes

Work on an infinite fresh suffix of the original odd greedy process, with unbounded numerators and all rises at most three. Let $a_n<P<Q$ with P and Q sufficiently large primes and $P^h Q\mid b_n$, $h\ge1$. Put $\delta=Q-2P^h$. With no restriction on cancellations we obtain
$$
 \boxed{\quad\delta^2>4(1-1/P)Q.\quad}                                     \tag{1}
$$
Write $R=(1-1/P)Q$. Below $7R$ for $\delta^2$ we have $h=1$ and **only the first row** below is possible. More generally below $14R$ we have $h=1$, and either $\delta\mid P\pm1$ (with no residue assertion when $\delta^2\ge7R$), or one of the last two rows is necessary. Entries after the divisor column are residues modulo 20:

| divisor condition | P | Q | $\delta$ | quotient |
|---|---:|---:|---:|---:|
| $\delta\mid P-1$ |1|1|19|0|
| $\delta\mid 2P+1$ |9|9|11|9|
| $\delta\mid 2P+1$ |19|19|1|19|

In the last two rows $\delta^2>4(2+1/P)Q$. This excludes the residual branch below $4(1-1/P)Q$ in [R53](../../round53/r53-O/report.md), rather than just bounding its density. It does not rule out the remaining rows or general unbounded survival. All finite graph statements below are exhaustions of **necessary** conditions, not existence tests.

## 1. A long stretch with 3 present and 5 absent

Write $H=P^{h+1}$ and $M=PQ$. By R53 §1 and [G8](../../../../math-sprint-20261215/sync-erdos282-odd-greedy-notes/docs/R2_GROWTH.md) we have $\delta>2Q/P$, with both primes persisting through the first reach of $2H$. Take the last stretch above $H/2$ ending there. Its entry is at most $H/2+3$ and all heights are at most $2H+2$. No denominator prime is lost on the stretch by $g_i a_{i+1}<2a_i$ and the [loss law](../../../../math-sprint-20261215/sync-erdos282-odd-greedy-notes/docs/THEORY_REPORT.md) since $g_i<9$. By R53's forced crossing of a multiple of P congruent to 7 modulo 15, 3 is present from a height below H onwards on this stretch (take the crossing near $3H/4$).

Recall a useful extra factor of two. At height Y with signed incoming and outgoing changes U,V, no cancellation on these steps and odd choices $d_0,d_1$,
$$ V=U d_0^2+Y(d_1-1-d_0^2+d_0),\qquad V\equiv U d_0^2\bmod 2Y.             \tag{2} $$
This follows by substituting the incoming denominator $(Y-U)d_0-Y$ in the two step equations. In particular $U\equiv V\bmod\gcd(2Y,8)$.

No denominator at height $\le 2H-100$ on this stretch contains 5. Otherwise take the first crossing after that state of an integer $R\equiv10\bmod60$ between 5 and 65 levels higher. The crossing must be $R-2\to R+1$ (the other choice joins two multiples of three). The preceding jump U is $-1,1$ or 3 by first crossing, parity and the cap. Both local steps have unit cancellation by their small changes. Since $4\mid R-2$, (2) gives $U=3$, making the previous height $R-5$ a forbidden multiple of 5. This is the small-prime obstruction of [R2](../../../../math-sprint-20261215/sync-erdos282-odd-greedy-notes/docs/THEORY_REPORT_R2.md). In the interior regions used below all local denominators and choices are therefore units modulo 5.

## 2. A finite return graph in each forbidden gap

Take forbidden levels $T,T+d$ with $T\equiv d\bmod3$, $3\nmid d$, $4\le d\le16$, lying between $H+100$ and $2H-200$. Use the **last** crossing of T before the first crossing of $T+d$ on the portion after 3 has entered. No additional monotonicity is imposed. In offsets from T, with $\ell=d\bmod3$ in $\{1,2\}$, the entry is $\ell-3\to\ell$ and exit $d-\ell\to d-\ell+3$. Indeed each jump is +3, and the other possibility would meet a multiple of 3. All intermediate offsets lie strictly between 0 and d. All steps of this word have unit cancellation by size, so even returns have odd changes.

The graph state consists of the offset i, incoming signed jump U, and denominator b modulo 5. For each candidate jump V to an allowed height, try each nonzero residue f of the next odd choice modulo 5 and impose
$$ (T+i) f\equiv b+T+i+V\bmod 5,\qquad b'\equiv bf\bmod5 .$$
Initialize by the entry edge with every nonzero input denominator, and require the exit edge. At every internal center $Y=T+i$ use the mod-eight consequence of (2). If $|UV|$ has only prime factors 3 and 5, require also
$$ (UV/Y_{\rm odd})=1 $$
in Jacobi notation, since both changes are units modulo Y by adjacent coprimality, and (2) makes their product a square. These checks depend only on $T\bmod120$. Indeed if Y is odd use reciprocity; if even then $UV\equiv1\bmod4$. For $2\parallel Y$ or $4\parallel Y$ use the known power of two in calculating the odd part modulo 3 and 5. For $8\mid Y$, $UV\equiv1\bmod8$, so the factor from 2 is trivial and $(Y/|UV|)$ suffices.

The [forward closure](filter.py) and [independent reverse edge closure](../r58-redteam/odd.py) agree on all 360 tested gap/residue pairs. In particular:
* d equal to 4, 5, 8 or 11 permits no residue. At 5 this is already forced by (2): an even one of the two middle heights cannot join changes 1 and 3 modulo 4, even if a return by $-1$ is attempted.
* For $d=14$ only $T\equiv 50,110\bmod120$ survive; **both are even**.
* If $M$ is coprime to 30, $M+y\equiv1\bmod3$, and all four gaps $d=7,10,13,16$ at $T=M+d y$ pass, the possible pairs $(M,y)$ modulo 120 are
$$
 (1,39),(1,99),(41,59),(41,119),(61,39),(61,99),(101,59),(101,119).
$$
In particular $M\equiv1,\ y\equiv-1\bmod20$.

## 3. Transfer to the original prime pair

Suppose $\delta^2<14(1-1/P)Q$. Then $\delta=O(\sqrt Q)$ and $M=2H+P\delta$. As in R53, let Z be the smaller reflected CRT solution congruent to 1 modulo 3 with $Z,Z+1$ divisible by P,Q in either order. Set $e=1$ when P divides Z, 0 otherwise. By R53 §§2–3,
$$
 y=Z-M,\qquad y+e=Qv,\qquad \delta v\equiv 2e-1\bmod P,\qquad
 -P\delta<y,\quad 2(y+1)<P\delta,\quad 4y>-P\delta .
$$
Here v is nonzero, $\delta|v|\ge P-1$, and all bounded multiples of y are $o(H)$. We use the following margin fact. If $a=7$ or 14 and $\delta^2<a(1-1/P)Q$, then $a Q |v|-P\delta\to+\infty$. Indeed
$$ a Q |v|-P\delta\ge [a(P-1)Q-P\delta^2]/\delta.$$
For $h=1$, $a(1-1/P)Q=aQ-2a-a\delta/P$, where $a\delta/P=o(1)$. Its strict excess over the integer $\delta^2$ is at least $1-o(1)$, so the stated lower bound diverges. For $h\ge2$, $2Q/P<\delta<\sqrt{14Q}$ forces $h=2$ and $Q=(2+o(1))P^2$. Then $\delta>4P$ rules out the hypothesis for 7 and $14Q|v|-P\delta\gg P^2$ for 14.

For either h, if $v>0$, take $d=14$, $T=M-d(y+1)$. The endpoints are multiples of the two primes, $T\equiv d\bmod3$, and the margin puts both endpoints in §2. But T is odd, impossible.

Thus $v=-k<0$. We have $4Qk<P\delta$ and
$$ \delta k=mP+1-2e,\qquad 1\le m\le3 $$
since $\delta k<P\delta^2/(4Q)<3.5(P-1)$. This excludes $h\ge2$ as $\delta>4P$ there. It already gives $\delta^2>4(1-1/P)Q$.

The four gaps $d=7,10,13,16$ at $T=M+dy$ have forbidden endpoints and $T\equiv d\bmod3$. They fit inside §2 whenever $\delta^2<7R$ by the margin fact. They also fit if $m\ge2$ throughout $\delta^2<14R$, since
$$ 7Qk-P\delta\ge[7Q(2P-1)-P\delta^2]/\delta>7Q/\delta.$$
Thus $M\equiv1$ and $Qk+e\equiv1\bmod20$ in either case. Reduce $\delta k+2e-1=mP$ modulo 20 after multiplying by Q: $m\equiv eQ-2(1-e)P\bmod20$. Also $3\nmid m$: otherwise $\delta k\equiv 1-2e\bmod3$, hence $P\equiv Q\bmod3$ and $Qk\equiv 2e-1\bmod3$, contradicting $M-Qk-e\equiv1\bmod3$.

For $m=1$ the modulo 20 equation forces $e=1$ and the first row. For $m=2$ it forces $e=0$, $P\equiv-1\bmod10$ and $Q\equiv P^{-1}\equiv P\bmod20$, giving the last two rows. Now $4Qk<P\delta$ gives $\delta^2>4(2+1/P)Q$ for these rows, excluding them below $7R$. Finally when $m=1$ and $\delta^2\ge7R$ the bare divisibility $\delta\mid P\pm1$ follows without applying the four gaps. This proves the stated restrictions.

## 4. Boundary of the original packing idea

The [initial full-band computation](partners.py) checks the two shared-center identities in the [proposal](candidate.md). When $D^2=o(P)$ the two divisibilities there leave at most $O(D^3)$ partners per fixed Q sharing two different slopes: $0<|J|\ll D$, $|A|\ll D^2$, and each nonzero integer $3PJQ-A$ has at most two divisors that are primes in $[2P,4P]$ for large P. This does not give the desired stronger packing. The pointwise proof above does not use a packing estimate.
