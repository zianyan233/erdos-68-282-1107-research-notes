SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R29-X | A return after an intervening square class forces a signed split or a cancellation

Use three consecutive reduced positive remainders $R=a/b,\ S=a'/b',\ W=a''/b''$ of the original square greedy algorithm, on its strict suffix, with $S=R-1/n^2$, $W=S-1/m^2$. Put
$$
 h^2=n^2-1/R,\quad H^2=m^2-1/S,\quad
 g=(n,m),\quad N=n/g,\quad M=m/g,\quad P=N^2+M^2.
$$
As in [R28](../../round28/r28-X/report.md) let $d=(b,n^2)$, $k=\operatorname{lcm}(b,n^2)/b'$, $e=d/k$, and use primes for the next edge. The two cancellation losses $e,e'$ are positive integers. We suppose only that **$W/R$ is a rational square**; $S$ can be in a different class.

## 1. Three consequences

* **Exact test.** For every odd prime power $Q=p^j\parallel P$ set $J_p=(Q,J)$ where
$$ E=\frac{g^2}{(g^2,b)},\qquad J=(P,E). $$
Then $J\mid k'$ and
$$
 Q < 2a J_p\, T N M,\qquad
 T=\operatorname{den}\left(\frac{hH}{g^2}\right),\quad
 T^2\mid a g^2,\qquad T^2\mid a e e'. \tag{1}
$$
Large powers from a single prime cannot be divided freely between signs. All primes of $J$ are tied to both roots, with a cancellation at the second step, not just an overlap.
* **Large prime test.** If $P=pB$ with an odd prime $p>k'$, then
$$ e e'>\frac{m^2}{4a^3 n^2 B^2}. \tag{2} $$
In particular along a suffix with subpower reduced numerators, for any fixed $0\le\sigma<1/4$, if $B\le n^\sigma$ then automatically $p>k'$ eventually. Thus $e e'\ge n^{1-2\sigma-o(1)}$ at such returns. In the near-total cancellation branch $e_i=n_i^{o(1)}$ these returns eventually cannot occur, including **prime $P$**. This does not exclude composite $P$ in general.
* **Sparse roots without a loss hypothesis.** Fix $n$ and nonnegative constants $\alpha,\sigma$. Across *all* such rational starting states with $a\le n^\alpha$ and $P$ containing an odd prime power $Q\parallel P$ with $P/Q\le n^\sigma$, there are at most
$$ n^{1+3\alpha/2+\sigma+o(1)} \tag{3} $$
possible second roots $m$ as $n\to\infty$. This is a power saving even at the bottom growth scale when $3\alpha/2+\sigma<1/2$. It does not count starting fractions or multiply savings on overlapping windows.

## 2. A rational parameter and two separate signs

Put $D=hH=nm\sqrt{W/R}$, rational by hypothesis, with $0<D<nm$. Then
$$
 D^2+n^4=h^2(m^2+n^2),\qquad
 n^2m^2-D^2=(b/a)(m^2+n^2).
$$
The first identity also shows $h^2$ is the norm of $(D+i n^2)/(m+i n)$, so every prime $3\bmod4$ has even valuation in $S/R=h^2/n^2$. Indeed a sum of two integral squares has even valuation there by stripping common prime factors. For a stronger size constraint we use the **second identity**. Write $D/g^2=z/T$ in lowest terms, and put
$$ A_\pm=T N M\pm z,\quad
 A_+A_-=\frac{T^2P b}{a g^2}. \tag{4} $$
Both signs are positive and less than $2T N M$. No odd prime dividing $P$ can divide both: it is prime to $NM$, and would divide both $T$ and $z$. Every odd $p\mid P$ is $1\bmod4$ and $v_2(P)\le1$.

In particular the odd part of $P/(P,aE)$ splits into two coprime factors, one dividing each sign, uniquely by prime. Its product is at least $P/(2aJ)$, so each factor is $>M/(4aJT N)$. More locally for $Q=p^j\parallel P$ odd, (4) gives
$$ Q\mid A_+ A_-\,a J_p . $$
As only one sign can be divisible by $p$, this gives the first inequality in (1), also if $Q\mid a J_p$. No assumption that the two signs are distributed independently is made.

## 3. What pays for a missing prime power?

Since $aD^2$ is integral and $g^2$ divides it by the second identity, $T^2\mid a g^2$. To obtain the other divisibility use $h^2=d^2a'/(ae)$ and its shift. We have $g^2\mid dd'$: at a prime of $g$ write $\ell=v_p(g)$, $C=v_p(b)$. If $C\ge2\ell$, the first $d$ suffices. If $C<2\ell$, the denominator order after subtracting $1/n^2$ becomes exactly $2v_p(n)$, so $d'$ suffices. Thus $a e e'(D/g^2)^2$ is integral, proving the claim.

For $p\mid J$ we are in the latter case, and $v_p(n)=v_p(m)=\ell$ since $p\mid P$. Hence $v_p(b')=2\ell$. Now
$$ W=R-\frac{P}{g^2 N^2M^2},\qquad
 v_p(W)\ge\min(-C,v_p(P)-2\ell).
$$
Therefore $v_p(k')=2\ell-v_p(b'')\ge\min(2\ell-C,v_p(P))=v_p(J)$. This proves $J\mid k'$ for all primes. In particular $J_p=1$ when $p>k'$. Then $M/N<P/(MN)<2aBT$, which proves (2). For the automatic large-prime test, $k'^2\le d'k'=a'H^2/a''<2a'm$. Since $m\gg n^{3/2}$ and $m\ll n^{2+o(1)}$ along the subpower branch,
$$ \frac{P/B}{k'}\gg\frac{m^{3/2}}{n^{2+\sigma+o(1)}}\gg n^{1/4-\sigma-o(1)}. $$
The condition on the cofactor is essential. In particular (2) does not assert that a large **power of a small prime** is untied.

## 4. A root count uniform in the seed

Write $P=BQ$ as in (3). By (1), $m/n<2aBJ T\le2a^{3/2}B gJ$. Thus for $Y\le m<2Y$,
$$ gJ>\frac{Y}{2n^{1+3\alpha/2+\sigma}}. $$
The possible $g\mid n$, $J\mid g^2$ form $n^{o(1)}$ pairs by the elementary divisor bound. For a fixed pair, $(N,J)=1$ and
$$ (m/g)^2\equiv-N^2\pmod J. $$
There are at most $2^{\omega(J)}=n^{o(1)}$ classes for $m/g$ by simple-root lifting at odd primes and $v_2(J)\le1$. This yields at most $n^{o(1)}(1+Y/(gJ))$ roots per pair and proves (3), since $m\ll n^{2+\alpha/2}$ by $h^2\ge1/a$ and $m=\lceil n\sqrt{n^2-h^2}/h\rceil$. Only $O_\alpha(\log n)$ dyadic scales occur. The divisor estimate follows by bounding $j+1\le p^{\epsilon j}$ for large primes and absorbing the finitely many others into a constant times the same bound.

[Generated returns](skip.py) · [exact sign split](split.py) · [direct rational red team](../r29-redteam/audit_x.py). We have neither shown repeated returns nor controlled the much larger family where $P$ has no dominant prime power.
