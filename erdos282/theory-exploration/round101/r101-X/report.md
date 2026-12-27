SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


# R101-X | Breaking 8/9 for small entering denominators

For all ordinary terminating square-greedy words with $n_0\ge5$, at least three roots, last root $N\le X$ and entering reduced denominator $B_0$, we have
$$
 \boxed{\displaystyle
 \sum \min(1,n_0^4/B_0)\ll_\epsilon X^{47/54+\epsilon}.}               \tag{1}
$$
In particular the **unweighted** count for $B_0\le n_0^4$ has this bound, strictly improving [R100-X](../../round100/r100-X/report.md) in that range. The earlier $8/9$ was sharp for a different, larger weight. Here the weight is one on the entire natural denominator range of late ordinary roots, up to an arbitrarily small power loss for $B_0\le n_0^{4+o(1)}$.

## 1. Setup

Use the scale, notation and dyadic limiting convention from [R100-X §§1–2](../../round100/r100-X/report.md). In particular the last three roots have exponents $k,m,n=1$ with $k\le4/9,m\le2/3,3k\le2m$. Their triple sum has reduced denominator of exponent $2\beta$. The number of such triples in a box has exponent T. The Venn factors have exponents
$$ k=t+u+v+a,\quad m=t+u+w+b,\quad 1=t+v+w+c,\quad l=1+u+a+b, $$
where l is the log of the LCM. Split the canceled divisor of the squared LCM into the three pair factors $F_i$ and the common factor $F_0$ as in that report, writing
$$
 g_i=\tfrac12\log_X F_i,\quad h_i=\log_X\operatorname{up}(F_i),\qquad
 A=\tfrac12\log_X F_0,\qquad
 G=g_u+g_v+g_w,\qquad \beta=l-A-G .
$$
Thus $g_i\le h_i\le i$, where i runs through $u,v,w$, and $A\le t$. For these three indices write $\ell_i=c,b,a$ respectively and define the smaller and larger exponents after removing the pair gcd:
$$ (p_i,r_i)=(v+a,w+b),\ (u+a,w+c),\ (u+b,v+c) $$
in the same order. Use $j_i=m,1,1$ for the larger root exponents.

Replace the prefix potential of [R99-X §1](../../round99/r99-X/report.md) by $\Phi_2(E)=\min(2E,E/3)$. Inequality (3) there remains valid because $\Phi_2-\Phi=\min(E,0)$ is nondecreasing and E is nondecreasing up to the permitted errors. The new input weight has exponent $\min(2E_0,0)\le\Phi_2(E_0)$. Consequently the only exponent to bound is
$$ Z=T+\Phi_2(2k-\beta).                                                \tag{2}$$

If $T>\beta$ the proof of R100-X already gives $Z\le47/54$ (the new potential is smaller). Suppose henceforth that $T\le\beta$ and, for contradiction, $Z>47/54$. Put $D=\beta-T$. Then
$$
 0\le D<1/54,\quad k>47/108,\quad
 T>31/36+D/2,\quad \beta<49/54,\quad r:=1-T<5/36-D/2 .                 \tag{3}
$$
Indeed $Z\le2k-D$, $3Z\le2T+2k-D$, and $Z\le4k-\beta-D$.

## 2. Two forms of recovery

For every i, R100-X (6) gives
$$ l-A-T=G+D\ \ge\ \min(i+\ell_i,\ h_i+2G-2g_i).                      \tag{4}$$
A second inequality, important even when the common layer shares primes with the others, is
$$ l-T=A+G+D\ \ge\ \min(i+\ell_i,\ h_i+2A+2G-2g_i).                  \tag{5}$$

For (5), take $i=u$ and fix the integers $\mathbf t,\mathbf v,\mathbf w,\mathbf a,\mathbf b$. As in R100-X all three pair factors are available at divisor cost; now $F_0\mid\mathbf t^2$ is also available. Write $\mathbf u=\operatorname{up}(F_u)U$ and set $J=F_0F_vF_w$. Dividing the canceled numerator C of R100-X by $F_u$ gives the congruence
$$
 \frac{\operatorname{up}(F_u)^2}{F_u}(\mathbf a\mathbf b)^2(U/\mathbf c)^2
 +\frac{(\mathbf w\mathbf b)^2+(\mathbf v\mathbf a)^2}{F_u}
 \equiv 0\pmod J.                                                       \tag{6}
$$
The fractions in the coefficients are integers, the singleton factors are units modulo J, and **both U and the leading coefficient are units**. In fact if a prime of J divides $\mathbf u$ it can only come from $F_0$, and then the full squared prime part of $\mathbf u$ has already been assigned to $F_u$ by definition. Thus even on overlaps (6) has at most $X^{o(1)}$ residue classes for $U/\mathbf c$ modulo the product J. The primitive real-slope spacing gives cost exponent $\max(0,u-h_u+c-\log_X J)$ for this ratio and determines the integers since $(U,\mathbf c)=1$. Together with the fixed factors this proves (5), with the other indices following by permutation.

## 3. When one pair carries almost all the cancellation

Two bounds for each i are
$$
 G+D\ \ge\ \min(r_i+p_i,2g_i),\qquad
 G+D\ \ge\ 4g_i-h_i-r_i.                                               \tag{7}
$$
Again take $i=u$ and write $R=\mathbf w\mathbf b,\ S=\mathbf v\mathbf a$. These are coprime, $R>S$, and $F_u\mid R^2+S^2$. For the first inequality fix $\mathbf u,\mathbf c$ and guess $F_u\mid\mathbf u^2$. Then $R/S$ belongs to at most $X^{o(1)}$ residue classes modulo $F_u$, so spacing saves exponent $\min(r_u+p_u,2g_u)$ compared to all pairs R,S. Their component factors are recovered at divisor cost. Afterward the common factor $\mathbf t$ costs at most $t-A$ as in R100-X (6).

For the second, put $f=F_u/\operatorname{up}(F_u)$, of exponent $q=2g_u-h_u$. Then
$$ R^2+S^2=d f^2,\qquad d\ll X^{2r_u-2q+o(1)} .$$
For fixed S,d, the ratio $R/f$ lies in $X^{o(1)}$ classes modulo $S^2$ since it squares to d there and $(R,S)=(f,S)=1$. In a dyadic f-range the spacing in each class is $\gg S^2/f^2$, whereas the real range around $\sqrt d$ has width $O(S^2/(R f))$. Since $f\le\sqrt2 R$, this gives $X^{o(1)}$ possibilities, and the ratio uniquely determines R,f at fixed S,d. Hence all R,S cost exponent at most $p_u+2r_u-2q$. Recover $F_u$ from divisors of $R^2+S^2$, then $\mathbf u$ at cost exponent at most $u-h_u$. With $\mathbf c$ unrestricted and $\mathbf t$ as above, the saving compared with $l-A$ is $h_u+2q-r_u=4g_u-h_u-r_u$, as needed.

Suppose now that for some i
$$ i+\ell_i> G+D .                                                       \tag{8}$$
Then $h_i+G-2g_i\le D$ by (4), so $G-g_i\le D$. We claim $G\le3D$. Otherwise $2g_i>G+D$ and (7) gives $r_i+p_i\le G+D$. Using the second part of (7),
$$ 2(G+D)\ge4g_i-h_i\ge2g_i+G-D,$$
so $G\le5D$. But $r_i+p_i\ge r_i-p_i\ge k/2$ by the growth of the roots; this contradicts $G+D\le6D<1/9$ and (3).

It follows that $j+\ell_j\le A+G+D$ for **every** index j. Indeed otherwise (5) implies $A+G-2g_j+h_j\le D$, in particular $A\le D$. Then $1-\beta\le A+G\le4D$, contrary to (3). Thus we have the three bounds
$$ T\le l-u-c,\qquad T\le l-v-b,\qquad T\le l-w-a.                     \tag{9}$$
We spell out their effect. The first gives $t\le k+m-T-2u$ and the sum of the first two gives $2a\ge2T-m-1$. The third gives $T+m-1\le t+2u+2b$. Meanwhile $b=T+D+A+G-1-u-a\le T+D+t+G-1-u-a$. Substituting yields
$$
 2T\le3k+2m-1+2(G+D)-2a-6u,\qquad
 4T\le3k+3m+2(G+D).
$$
Therefore $T\le5/6+2D$. Consequently $Z\le(2T+2k-D)/3\le23/27+D<47/54$ by (3). This excludes (8).

## 4. When no pair dominates

It remains that $i+\ell_i\le G+D$ for each i. Equivalently all three strengthened bounds $T\le l-A-i-\ell_i$ hold. The first, and the sums of the first with each of the other two, imply
$$
 v+a\ge T-m+u+A,\qquad
 a\ge T-(m+1)/2+A>1/36+D/2+A,\qquad
 b\ge T-(k+1)/2+A>5/36+D/2+A .                                        \tag{10}
$$
In particular every $p_i>D$ and $p_w>r$.

Recall the pair count $T\le\max(\beta,j_i+p_i-d_i)-\min(p_i,d_i)$ of R99-X (6), where $d_i\ge g_i$. If $j_i+p_i-d_i\ge\beta$ this gives H or L in R100-X (4). Otherwise $\min(p_i,d_i)\le D$ forces $d_i\le D$ and $d_i<p_i$. Hence $j_i<\beta<1$, so this exception occurs only at u and implies $g_u\le D$. Also L at u is impossible since $T>m$. At w the L bound $g_w\le r$ implies the H bound $2g_w\le r+p_w$ by (10).

If H holds at u, apply the LH or HH certificate of R100-X §3 using $3Z-3T-2k+\beta\le0$. In LH, $Z\le31/36$. In HH the previously nonpositive row $\beta-T$ is now D, so $135Z\le116+27D$. Either contradicts (3) and $Z>47/54$.

Finally suppose $g_u\le D$. Since $G+D=r+u+a+b-A$, we have $g_v+g_w\ge r+u+a+b-A-2D$. At w we have H. If v also has H then $g_v+g_w\le r+u+(a+b)/2$, which would give $a+b\le2A+4D$, impossible by (10). If v has L, then $g_v+g_w\le(3r+u+b)/2$, which would give
$$ u+2a+b\le r+2A+4D . $$
But (10) and (3) put the left side minus the right side strictly above $1/18-2D>0$. This completes the contradiction, proving (1).

## 5. Boundary

Run **python3 -B verify.py** here for an independent check of the product-modulus congruence, its overlapping-prime cases, the two square-divisor slope tests and threshold arithmetic. This theorem bounds the terminating tree by its last root. It does not bound the possible last root in terms of an input denominator or exhibit an infinite rational orbit.
