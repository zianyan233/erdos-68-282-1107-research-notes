SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R31-X | Square divisors in the two-root norm count

Use the original square greedy notation of [R30-X](../../round30/r30-X/report.md). Take consecutive strict steps with roots $n,m$ and first two reduced numerators $a,a'\le X^{o(1)}$ (a uniform cap), $X\le n<2X$. Set $P=m^2+n^2,\ s=Y^2-P$ for an integer $Y>0$, $k=Y-m,\ d=4k^2-h^2$ and $h^2=n^2-1/R$.

**Claim.** Excluding $d=0$, without any square-class hypothesis, the number of distinct possible root pairs is
$$
\begin{cases}
 \le X^{1/3+o(1)} & s=0,\\
 \le X^{\max(1/2,\delta)+o(1)} & |s|\le X^\delta,\quad 0\le\delta<1.
\end{cases}
$$
This improves the exact exponent from $1/2$, and gives a saving across the whole sublinear power band (R30 reached $\delta<3/4$). The exception is impossible on the positive side; it is absent eventually for the exact square and for $\delta<4/9$ on an infinite subpower-numerator suffix by R30 §2 (the $d=0$ argument needs no two-step return). These are counts over possible root pairs, not a time density.

## 1. Two parametrizations

By R30 (2),
$$
 0<d=\ell/a=8k^4/n^2+O(X^{-1/2}+X^{\delta-1}),\qquad k=X^{1/2+o(1)}.
$$
Indeed a nonzero $d$ has magnitude at least $1/a$, so the error is smaller, $k\ll\sqrt X$, and $\ell$ is a positive integer of subpower size. Fix $a,a',\ell$. For each $k$ this gives an interval for $n$ of length at most $X^{\lambda+o(1)}$, $\lambda=\max(1/2,\delta)$, by differentiation on $[X,2X]$. For $s=0$ take $\lambda=1/2$. Each $n$ now fixes $R$, hence $m$.

Put $K=\sqrt X$ and
$$ B=4ak^2-\ell=ah^2=f v^2,\qquad f\ \text{squarefree}. $$
Then $B=X^{1+o(1)}$, $B\mid a'n^4$ by reduction of $1/S=an^4/B-n^2$ since $(a,B)=1$. Thus $n$ is a multiple of $f/(f,a')\ge X^{1-o(1)}/v^2$, and also of the least integer $w$ whose fourth power is a multiple of $B/(B,a')$. In particular $w\ge X^{1/4-o(1)}$.

For fixed $f$ there are at most $X^{o(1)}$ choices of $(k,v)$. Indeed
$$ (4ak)^2-4af v^2=4a\ell. $$
If $4af$ is square, factor the difference of squares. Otherwise set $C=4af$, $L=4a\ell$. Group the positive solutions $(z,v)$ of $z^2-Cv^2=L$ by residues of both coordinates modulo $L$. For two in the same group the ratio of $z+v\sqrt C$ values is an integral-coefficient unit: multiply by the denominator's conjugate and divide by $L$; both coefficients are integral by the residue test. A ratio greater than one has positive integer radical coefficient (its conjugate is its reciprocal), hence exceeds two. The range up to $X^{O(1)}$ permits only $O(\log X)$ per group, and $L^2=X^{o(1)}$. This is uniform; no bound on a fundamental unit is required.

## 2. The band

For $V\le v<2V$ there are at most $X^{o(1)}\min(\sqrt X,X/V^2)$ choices of $k$, the second bound by summing the previous result over $f$. For each $k$ there are at most $1+X^{\lambda-1+o(1)}V^2$ choices of $n$. Multiply, using the first bound for the constant term and the second for the remaining term. Summing logarithmically many ranges proves the band estimate, with no count over individual offsets.

## 3. Exact squares

Here $k\mid n^2$. Write $k=r u^2$ with $r$ squarefree. Thus $k/u\mid n$. The common divisor of $k$ and $B$ divides $\ell$, so this new divisor combines with $w$ to force a multiple of size at least $K^{1-o(1)}$ ($k/u\ge\sqrt k$). Thus each $k$ costs at most $X^{o(1)}$ values of $n$. Combining instead with $f/(f,a')$ yields
$$ n\ \ge\ \frac{k}{u}\frac{B}{v^2 a'\ell},\qquad
 u v^2\ge K^{1-o(1)}. $$
It follows that $u$ or $v$ is at least $K^{1/3-o(1)}$.

* Large $u$: sum $O(K/u^2)$ over these $u$, obtaining $K^{2/3+o(1)}$ possible $k$.
* $v\ge K^{2/3}$: the fixed-$f$ bound gives the same estimate.
* Intermediate $K^{1/3-o(1)}\le v<K^{2/3}$: require $4ak^2\equiv\ell\bmod v^2$. There are at most $K^{o(1)}$ roots modulo $v^2$: divide by the common factor of $4a,v^2$ if it divides $\ell$, lift back with loss at most $4a$, and use at most $4^{\omega(v)}\sqrt{\ell}$ square roots by the prime-power count in R30. Sum $K^{o(1)}(1+K/v^2)$ over this range.

Together these prove the claimed $X^{1/3+o(1)}$ estimate. [Triangle enumeration](square.py) and [independent rational sampling](../r31-redteam/audit_x.py) check the arithmetic, not the asymptotic proof. The surviving cases are not just a rounding artifact: $n=5719,m=333720,k=49,a=5,a'=1,\ell=7$ gives a strict example. Nothing here forces a general trajectory to enter this band.
