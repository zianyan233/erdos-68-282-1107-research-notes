SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


# R100-X | Optimal all-depth count with the natural inverse weight

**Theorem.** For terminating ordinary square-greedy words $n_0,\ldots,n_t=N$ with $n_0\ge5$ and $t\ge2$, and $B_0$ the reduced denominator of their initial value,
$$
 \boxed{\displaystyle X^{8/9}\ll
 \sum_{N\le X}\min(1,n_0^2/\sqrt{B_0})\ll_\epsilon X^{8/9+\epsilon}.}    \tag{1}
$$
This sharpens [R99-X](../../round99/r99-X/report.md). In particular at most $O_\epsilon(X^{8/9+\epsilon})$ inputs with $B_0\le n_0^4$ occur across all lengths at least three. At most $O_\epsilon(X^{8/9+\delta/2+\epsilon})$ distinct N occur for inputs with $B_0\le X^\delta$, power sparse for $\delta<2/9$. Sharpness is for the displayed weighted sum, **not** for these two corollaries.

The lower bound already holds at length three: take integers K, M, N in the intervals $[.1,.2]X^{4/9},[.2,.3]X^{2/3},[.6,.9]X$. Both gaps are more than sufficient for the three-term sum to be an ordinary input with these roots. There are $\gg X^{19/9}$ different words, and each contributes at least $K/(MN)\gg X^{-11/9}$ because $B_0\le(KMN)^2$.

## 1. Venn coordinates and the pair losses

For the upper bound use the dyadic boxes, $X\le N<2X$, asymptotics and prefix potential of [R99-X §§1–2](../../round99/r99-X/report.md). Write $K<M<N$ for the final three roots. Use lower-case real letters throughout for **base-X exponents**, with $k,m,n$ for K,M,N; $\beta$ is the half exponent of the reduced denominator B of the triple sum. All exponent inequalities below are on limiting subsequences of nonempty boxes, hence apply up to $o(1)$ uniformly. If T is the exponent of the number of triples in a box, we need only bound
$$ Z=T+\min(2k-\beta,(2k-\beta)/3).                                    \tag{2} $$
Here $n=1,\ 3m\le2n,\ 3k\le2m,\ \beta\ge k$. In particular if $T\le\beta$ then $Z\le2k\le8/9$, and if $T\le m$ then $Z\le m+k/3\le22/27$. We prove $Z\le47/54$ in the remaining case $T>\beta,m$.

Use bold letters for positive integers with the corresponding lower-case exponents:
$$
 K=\mathbf t\mathbf u\mathbf v\mathbf a,\quad
 M=\mathbf t\mathbf u\mathbf w\mathbf b,\quad
 N=\mathbf t\mathbf v\mathbf w\mathbf c .
$$
Here $\mathbf t$ is the triple gcd; $\mathbf u,\mathbf v,\mathbf w$ are the pair gcds divided by $\mathbf t$ in order $KM,KN,MN$. The remaining factors are thereby uniquely determined. Prime by prime the three orders are a common part, possibly an extra part shared by the two largest, and possibly a further part of the largest alone. In particular the pair factors are pairwise coprime, as are the singleton factors; each pair factor is coprime to the omitted singleton. Put
$$ L=\operatorname{lcm}(K,M,N)=\mathbf t\mathbf u\mathbf v\mathbf w\mathbf a\mathbf b\mathbf c,
 \qquad l=t+u+v+w+a+b+c,\qquad
 C=(\mathbf w\mathbf b\mathbf c)^2+(\mathbf v\mathbf a\mathbf c)^2+(\mathbf u\mathbf a\mathbf b)^2.$$
Thus $B=L^2/(L^2,C)$. Split the canceled integer $(L^2,C)$ into $F_u,F_v,F_w,F_0$ as follows:
$$ F_i=(\mathbf i^2,C)\quad(i=u,v,w),\qquad F_0=(L^2,C)/(F_u F_v F_w). $$
We have $F_0\mid\mathbf t^2$: at each prime first absorb the repeated upper layer; a strictly greatest order cannot cause cancellation. Also $F_u\mid(\mathbf w\mathbf b)^2+(\mathbf v\mathbf a)^2$, and cyclically. Let $2g_i=\log_X F_i$ and $2A=\log_X F_0$. Then
$$ 0\le A\le t,\quad 0\le g_i\le i,\quad \beta=l-A-g_u-g_v-g_w.          \tag{3}$$
For a positive integer F define $\operatorname{up}(F)=\prod_{p\mid F}p^{\lceil v_p(F)/2\rceil}$. All additional parameters can be boxed dyadically.

For each pair the cancellation exponent d of R99-X §2 is at least the corresponding $g_i$. Apply its pair bound (6) in the case $T>\beta,m$. Each pair has one of two bounds, denoted H or L:
$$
 \begin{array}{c|cc}
   & H & L\\\hline
 u & T\le m+v+a-2g_u &\text{not needed}\\
 v & T\le n+u+a-2g_v &T\le n-g_v\\
 w & T\le n+u+b-2g_w &T\le n-g_w .
 \end{array}                                                           \tag{4}
$$
Indeed if the smaller root divided by its gcd with the larger has exponent p, that larger root exponent being j, the bound is $T\le j+p-d-\min(p,d)$. Take H if $p\ge d$, L otherwise. L at u is impossible since $T>m$.

## 2. A free pair layer followed by two simultaneous congruences

We claim that in the same case $T>\beta$ one has all three inequalities
$$
 T\le l-A-u-c,\qquad T\le l-A-v-b,\qquad T\le l-A-w-a.                 \tag{5}
$$

For the first, fix $\mathbf v,\mathbf w,\mathbf a,\mathbf b$. Then $F_u$ is a divisor of the known positive integer $(\mathbf w\mathbf b)^2+(\mathbf v\mathbf a)^2$, while $F_v,F_w$ divide $\mathbf v^2,\mathbf w^2$. These choices cost only $X^{o(1)}$. Write $\mathbf u=\operatorname{up}(F_u) U$, and denote the exponent of $\operatorname{up}(F_u)$ by $h_u\ge g_u$. The remaining reduced ratio $U/\mathbf c$ is subject to
$$
 (\mathbf w\mathbf c)^2+(\mathbf u\mathbf a)^2\equiv0\bmod F_v,\qquad
 (\mathbf v\mathbf c)^2+(\mathbf u\mathbf b)^2\equiv0\bmod F_w .
$$
All factors appearing in each congruence are units for its modulus, by the prime decomposition above. As $(F_v,F_w)=1$, there are $X^{o(1)}$ allowed residue classes of the ratio modulo $F_v F_w$. The real spacing of distinct reduced ratios within each class is at least $F_vF_w$ divided by the product of their denominators. This leaves at most
$$ X^{o(1)}(1+X^{u-h_u+c-2g_v-2g_w}) $$
choices. Finally $\mathbf t/\operatorname{up}(F_0)$ costs exponent at most $t-A$, and $F_0$ is recovered from the divisors of C, now known. In all,
$$ T\le l-A-\min(u+c,h_u+2g_v+2g_w).                                 \tag{6} $$
If the second term realizes the minimum, (3) yields $T\le\beta$, contrary to the case being considered. This proves the first inequality in (5), and the two permutations prove the others.

## 3. Four short rational certificates

Here are integer certificates to verify the optimization without an external solver. Every named row is nonpositive:
$$
 \begin{array}{ll}
 K_*=3k-2m,\quad M_*=3m-2n,\quad A_*=A-t,\quad B_*=\beta-T,\\
 X_*=3Z-3T-2k+\beta,\quad U_*=g_u-u .
 \end{array}
$$
Write $P_u,P_v,P_w$ for left minus right of the three selected rows of (4), and $R_u,R_v,R_w$ for left minus right of (5). In each line take the indicated linear combination. The final column is its **exact expansion** using (3) and the root and LCM definitions.

| choices at v,w | $K_*,M_*,A_*,B_*,X_*,U_*$ | $P_u,P_v,P_w$ | $R_u,R_v,R_w$ | expansion |
|---|---|---|---|---|
| LL | 15,10,0,0,18,18 | 0,18,18 | 9,0,9 | $54Z-47n+18a$ |
| LH | 9,8,0,0,12,0 | 6,12,6 | 3,6,3 | $36Z-31n$ |
| HL | 30,23,0,0,36,0 | 18,18,36 | 9,9,18 | $108Z-91n$ |
| HH | 42,40,18,27,45,0 | 36,36,36 | 18,18,18 | $135Z-116n$ |

Since $a\ge0$ and $n=1$, these imply $Z\le47/54$. This proves (1) after summation over boxes as in R99-X.

## 4. Checks and limitation

Run **python3 -B verify.py** for an independent integer check of the decomposition, cancellation orders, modular slope classes, exact linear certificates and a three-term family. The separate **python3 -B search.py** obtains the four certificates by an exact rational simplex search. No computation is required for the proof above.

A large terminal-root height is still allowed for any given rational input. This result does not show that a single specified rational fails to terminate.
