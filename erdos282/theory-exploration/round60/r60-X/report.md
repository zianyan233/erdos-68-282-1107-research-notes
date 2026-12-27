SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R60-X | Ordinary pairs without an assumed tail, and their later iterates

Use the original square greedy rule and [ordinary convention](../../round38/r38-X/report.md). Count distinct reduced inputs $S=a/q$ starting with two ordinary choices $5\le n<m$:
$$ n^{-2}\le S<(n-1)^{-2},\qquad m^{-2}\le S-n^{-2}<(m-1)^{-2} . $$
They lie in the lower window; adding 1 gives the corresponding upper-window inputs after a first choice of 1. The characterization also works for states reached inside a longer word, with q then the **state** denominator. No finiteness assumption on the expansion.

Put $w=q/(q,nm)$, with parentheses denoting gcd. Write $T_w(Q)$ for the count in the lower convention with $q\le Q$ and the given w. For every $\epsilon>0$ we get
$$
 \boxed{T_w(Q)=C_w Q^{1/5}+O_\epsilon(w^{5+\epsilon}),\qquad
 w^{4/5-\epsilon}\ll_\epsilon C_w\ll_\epsilon w^{4/5+\epsilon}.} \tag{1}
$$
Moreover, along **any** $w=Q^{o(1)}$ the first k ordinary rounding offsets **after** the pair are jointly equidistributed for every fixed k (zero padding). For any fixed $B>0$ only a vanishing fraction terminate with last root $\le q^B$. This concerns a sparse arithmetic subset; an exceptional-set bound on the whole grid need not control it. It does not exhibit a single infinite expansion.

## 1. The bounded parameters

Define
$$ Z=(nm)^2(S-n^{-2}-m^{-2}),\quad A=nmS=t/w,\quad
 F=An-m,\quad J=AF-n,\quad G=AJ-F.$$
Here t is a positive integer prime to w. Direct expansion gives
$$
 mF=n^2+Z,\quad nJ=F^2+Z,\quad FG=J^2+Z,\quad
 J=n[S(n^2+Z)-1].
$$
In particular all three parameters are positive. The arguments of [R57 §2](../../round57/r57-X/report.md) and [R59 §1](../../round59/r59-X/report.md) use only the two upper gaps here: $Z/n^2<(2m-1)/(m-1)^2<3/m$, $m>n(n-1)/\sqrt{2n-1}>n^{3/2}/2$, $m\ge7$. They give
$$
 J<2+12/\sqrt n,\qquad G\le3+18/m+18n^4/m^3<100.
$$
Thus $J<7$ for $n\ge6$, and also at 5 by $J<5[(25/16)(1+3/7)-1]$. Crucially
$$ G=J^2/F+Z/F<J^2/F+2-1/m. \tag{2} $$
Indeed $Z/F=mZ/(n^2+Z)$. No rational square root of Z has been taken.

Write $X=w^2J,\ Y=w^3G$, positive integers by the recursions. Conversely
$$
 F=AJ-G,\quad n=AF-J,\quad m=An-F,\quad Z=FG-J^2,\quad S=A/(nm).
$$
The sole integrality test for the two roots is
$$
 Y\equiv \psi(t)X\bmod w^5,\qquad
 \psi(t)=(t^3-2w^2t)/(t^2-w^2)\equiv t-w^2/t-w^4/t^3\bmod w^5. \tag{3}
$$
Indeed $w^5m=(t^3-2w^2t)X-(t^2-w^2)Y$. If it vanishes modulo $w^5$, first reduce modulo $w^2$ to get $tX-Y=0\bmod w^2$. Only **then** use $w^5m=t(w^4n)-w^2(tX-Y)$ to get integral n, since $w^4n=(t^2-w^2)X-tY$ and t is a unit. For $w=1$ the congruence is vacuous. Reduction modulo t then gives
$$ g=(t,nm)=(t,XY),\qquad q=wnm/g,\quad a=t/g. \tag{4} $$
Each prime power dividing $w^5$ sees a permutation of units in (3): the difference of two images factors as the difference of the arguments times a unit congruent to 1 modulo that prime. Thus for fixed X,Y we need $(X,w^5)=(Y,w^5)=d$. When equal, t occupies one class modulo $H=w^5/d$ with the additional restriction $(t,w)=1$ (apply the permutation on each remaining prime power). This is also sufficient for integrality, not necessarily for the inequalities.

## 2. All large parameters and the endpoint at one

Suppose $A\ge200w^3$. Then $F\ge AJ/2$, $n\ge A^2J/3$, $m\ge A^3J/4$ by $w^{-2}\le J<7,\ w^{-3}\le G<100$. Hence $J<2+w^{-2}$ by the bound above and $G<2+w^{-3}$ by (2). Thus $J,G\le2$. Conversely with $0<J,G\le2$ in the same grids, (3) and this size condition suffice. Indeed $A>G/J+J/G$, so $Z>0$. We have $S=(1+J/n)/(n^2+Z)<(n-1)^{-2}$. The second upper gap is equivalent to $Z/F<2-1/m$ and holds since $J^2>F/m$ by the size bounds. The lower gaps and $m>n\ge5$ follow immediately.

For $w=1$ the complete list $(J,G;A)$ is
$$
 (1,1;\ge3),\ (1,2;\ge4),\ (2,1;\ge3),\ (2,2;\ge3),\ (2,3;3).
$$
The last entry is $S=1/42,\ (n,m)=(7,18),\ Z=5$. Below 200 the [exhaustion](../r60-redteam/pairs.py) tries $1\le J\le6,1\le G<100$ using the original gaps; above it use the preceding paragraph. Contrast the [four terminal triples](../../round55/r55-X/terminal.md), which impose another condition.

## 3. Counting with a uniform error

For $X\le2w^2,Y\le2w^3$ let $L=\operatorname{lcm}(w^5,XY)$. Take
$$ C_w=\sum_{X,Y}\frac1L\sum_{\substack{t\bmod L,\ (t,w)=1\\(3)\ {\rm holds}}}
 \left(\frac{w^8(t,XY)}{X^2}\right)^{1/5}. $$
For $A\ge200w^3$ the exact formulas give
$$ q=\frac{X^2 t^5}{w^8 g}(1+O(w^3/t)) $$
with ratio bounded away from zero (use $G/J\le 100 w^2$). Thus for each $g\mid XY$ prime to w the cutoff in t can be replaced by $(w^8gQ/X^2)^{1/5}$ up to an interval of length $O(w^3)$, by taking fifth roots. Include the initial range $t<200w^4$ separately, even for the larger box $X<7w^2,Y<100w^3$.

For clarity, the mean density of a prescribed g and (3) is at most $1/(gH)$ by CRT. On any interval of length R its count differs from R times its mean by $O_\epsilon(w^\epsilon)$: use inclusion-exclusion for $(t/g,XY/g)=1$ and $(t,w)=1$ on $g\mid t$, with the usual divisor bound. In particular the combined cost of the initial range, endpoint errors and roundings is
$$ \ll_\epsilon w^\epsilon \sum_{X,Y}(1+w^4 d/w^5)\ll_\epsilon w^{5+\epsilon} $$
where incompatible pairs are omitted. Indeed $d\mid X,Y$ so summing over common divisors of $w^5$ costs at most a divisor factor. Here and below decrease intermediate epsilons as needed.

The same sum with $X^{-2/5}$ inserted satisfies
$\sum_{X,Y}d X^{-2/5}\ll_\epsilon w^{21/5+\epsilon}$:
for each common divisor e of X,Y dividing $w^5$, sum over its multiples, at cost $O(w^{21/5}/e)$ including weight e. Summing the densities with weights $g^{1/5}$ now gives the upper bound for $C_w$. For the lower bound keep only X,Y prime to w; there are $\gg_\epsilon w^{5-\epsilon}$ such pairs by full periods and the divisor bound, with density $w^{-5}$ each and weight $\gg w^{4/5}$. This proves (1); in particular it gives relative asymptotics up to $w\le Q^{1/21-\epsilon}$.

## 4. The actual future trajectory

For $w=Q^{o(1)}$ there are only $Q^{o(1)}$ summands even when split into individual residue progressions modulo L. For each fixed admissible progression the cutoff from §3 is $Q^{1/5+o(1)}$ uniformly, and the initial and cutoff errors are negligible. On a full dyadic interval $D<t\le2D$ from successively halving that cutoff, stop before $D<Q^{1/10}$. The omitted counts are $Q^{1/10+o(1)}$ in total. Above this threshold the next inverse root on that progression is
$$ U(t)=nm/\sqrt{Z},\qquad Z=AJG-G^2-J^2. $$
As a function of the progression **index**, its absolute derivative of each fixed order i, including zero, is $D^{9/2-i+o(1)}$ uniformly. Indeed $nm$ is quintic with leading coefficient $J^2/w^5$, Z linear with leading coefficient $JG/w$, and the coefficients, reciprocal leading coefficients and $L\le4w^{10}$ are all bounded in magnitude by $D^{o(1)}$. Expand the inverse square root about infinity (the linear root has magnitude $D^{o(1)}$); the leading derivative cannot vanish because $9/2$ is not integral. There are $D^{1+o(1)}$ indices.

Apply the [R38 lifting lemma](../../round38/r38-X/lifting.md) with scale D, exponents $9/2,1$. Its sequential statement applies uniformly here: a violating sequence of blocks would itself satisfy the hypotheses. Weighted averaging gives box discrepancy $O_k(\exp[-c\log Q/\sqrt{\log\log Q}])$, including the discarded fractions. No independence after rounding is presumed. Termination in the first k later choices forces a zero offset, hence has vanishing proportion. Otherwise successive inverse roots grow by at least $x^{3/2}/2$ from $U\ge Q^{9/20-o(1)}$, so choosing k fixed sufficiently large in terms of B proves the last-root claim. This last assertion cannot take B growing arbitrarily, nor interchange the limit with infinite iteration.
