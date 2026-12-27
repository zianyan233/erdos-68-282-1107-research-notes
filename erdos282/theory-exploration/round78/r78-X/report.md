SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R78-X | A squarefree start two roots before the 3/2 row

Use three strict-then-terminal roots $n,m,N$ of [R77](../../round77/r77-X/report.md)'s exact row, and put two earlier ordinary roots $h<k<n$ before them. Count actual words with **squarefree** denominator at the five-root entry, not just directions. We have the bounds
$$
 \#\{B\le Y\}\ll_\epsilon Y^{53/268+\epsilon},\qquad
 \#\{q_0\le Q\}\ll_\epsilon Q^{53/80+\epsilon}, \tag{1}
$$
where B is the reduced denominator of the three-term tail and $q_0$ the reduced denominator of the five-term sum. The first improves on simply counting R77's $O(Y^{1/4})$ tails even though it includes both preceding roots. The second counts a sector of genuine starts, not arbitrary prefixes. Neither is an exclusion of all five-term words.

## 1. A general inverse bound independent of the 3/2 assumption

For any fixed positive reduced $R=a/B,\ B=b^2 c$ with c squarefree, there are at most $O_\epsilon(B^\epsilon)$ pairs of positive integers $h<k$ such that $R+1/h^2+1/k^2$ has squarefree denominator. No ceiling assumption is needed.

Set $h=g u,k=g v,(u,v)=1,L=g u v$. Since R is a difference with denominator dividing $\operatorname{lcm}(q_0,L^2)$, $b\mid L$. For a prime dividing uv the two root orders differ, so their inverse squares sum with denominator order exactly twice the larger order; the squarefree input cannot change it. Thus $uv\mid b$. Put $z=L/b$, so $z\mid g$. The common numerator on denominator $cL^2$ is
$$ S=a z^2+c(u^2+v^2),\qquad L\mid S. $$
In fact $z\mid u^2+v^2$: at a prime with $e=v_p(z)>0$, squarefreeness gives $v_p(S)\ge2v_p(L)+v_p(c)-1$; also $v_p(a z^2)\ge2e$. If $v_p(c)=0$ this suffices; otherwise $2e-1\ge e$ after removing p from c. Consequently $u,v$ are divisors of b, z is a divisor of a positive integer at most $2b^2$, and then $g=bz/(uv)$ is fixed. The divisor bound proves the claim.

## 2. The smaller free factor

Use $p,r,Z,J,l,d,\lambda$ from R77. Thus $p>r,\ Z=p^2+2r^2,\ J=Z+r^2,\ d=(l,Z),\ l=d\lambda$. Put
$$ A_*=16(Z/d)^2,\quad B_*=r^{10}p^2 J^2(p^2+4r^2),\quad e=(A_*,\lambda^2 B_*) . $$
Then $e\mid16$: no odd prime of $Z/d$ divides $\lambda B_*$, and $Z/d$ is odd (when Z is even n integral forces $4\mid l$). For fixed $p,r,d,e$ we now have
$$ a=A_*/e,\qquad 16B_*/e=b_0^2 c,\qquad 4b=\lambda b_0 . $$
Here $b_0$ is the maximal square-part root and c is independent of $\lambda$. All free factors below have size polynomial in the respective cutoffs, by the bounds in §3.

In a dyadic range $M\le\lambda<2M$ count for these fixed data. First we have $O(M)$ choices times divisor losses by §1. Alternatively, let $z\le Z_0$. As $uv\mid\lambda b_0$ and $(u,v)=1$, write $u=u_1 u_2,v=v_1 v_2$ with $u_1 v_1\mid b_0$ and $u_2 v_2\mid\lambda$ by distributing prime powers. At least one of $u_2,v_2$ is at most $\sqrt{2M}$. Choose that smaller factor and its corresponding divisor of $b_0$, thus fixing one of u,v. For each z, if u is known then $v\mid a z^2+c u^2$, and conversely. Next $L\mid S$ so L too costs a divisor bound. This fixes $b=L/z$, $\lambda=4b/b_0$ and g. Hence the second count, ignoring divisor losses, is $O(\sqrt M\,Z_0)$. No divisibility modulus is being treated as independent of its variables.

## 3. Two cutoffs

Always $b\gg M r^5 p^3,\ n\ll p^4/r^4$ by R77. Ordinary growth gives $k\ll n^{2/3}$ and $h\ll n^{4/9}$, treating roots below five with absolute constants. Hence
$$ z=L/b\le hk/b\ll p^{13/9} r^{-85/9}/M . $$
The minimum of the two counts in §2 is at most
$$ \min(M,\ p^{13/9}r^{-85/9} M^{-1/2})\le p^{26/27}r^{-170/27}. \tag{2} $$
Under $B\le Y$ use also $M\ll\sqrt Y/(r^5 p^4)$ from R77. Summing over a dyadic p interval $[P,2P)$ costs at most
$$ \min(P^{53/27}r^{-170/27},\sqrt Y\,P^{-3}r^{-5}) . $$
Bound the minimum by the geometric interpolation with weight $53/134$ on its second argument. The P exponent vanishes, r is summable and the Y exponent is $53/268$.

Under $q_0\le Q$, $h\le 1+\sqrt Q$ and $k\le1+h\sqrt Q$ by the denominator after subtracting $1/h^2$. Thus $z\ll Q^{3/2}/(M r^5 p^3)$. Apply the same two counts to this alternative bound for z, obtaining $Q r^{-10/3}p^{-2}$ in place of (2), and keep the better. The dyadic p interval now costs
$$ \min(P^{53/27}r^{-170/27}, Q P^{-1}r^{-10/3}), $$
giving exponent $53/80$ on Q. Indeed $b\le hk\ll Q^{3/2}$, so $p,r,\lambda$ and then $B$ are polynomially bounded here too. The dyadic sums, choices $d\mid Z$ and all divisor losses are absorbed in the arbitrary epsilon. This proves (1).

**Boundary.** This does not give a denominator-uniform bound on the number of possible long prefixes, nor does it show that this two-root extension exists. The inverse bound in §1 applies at arbitrary later remainders but only across a pair with squarefree initial denominator.
