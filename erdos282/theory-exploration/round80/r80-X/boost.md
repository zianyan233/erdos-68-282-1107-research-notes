SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R80-X | Product shifts raise the common moving height to a quarter power

**Strengthening.** In [the main theorem](report.md), [denominator retention](overlap.md) and [the private-prime theorem](joint.md), the threshold
$$ q^{(\log\log q)^{1/5}} \quad\text{can throughout be replaced by}\quad
 \boxed{q^{(\log\log q)^{1/4}}}. $$
All three exception estimates remain as stated. The modulus and total-variation exponents in the local joint law are unchanged. This appendix gives a separate proof of the needed improvement in the order dependence, and specifies all the parameter changes. It does not claim unbounded survival on a fixed grid.

## 1. A stronger oscillation estimate

In [mean.md §3](mean.md) strengthen the derivative condition to
$$
 |\alpha_m(t)|\ge 1000^{-m-1}Y R^{-m},\qquad
 D+1\le m\le 2D+2,\quad \alpha_m=X^{(m)}/m!.
$$
Then the same assertion (C) holds with $\nu=u^{-81/40}$ instead of $u^{-16/5}$. We may allow the **least-index** nonzero multiplier to have magnitude as small as $R^{-1/(1000u)}$; keep the original upper bound on every multiplier. In the case where that index is zero we may add any linear phase. We also allow the shortened intervals in [joint.md](joint.md) with its global W conditions.

Write $G=\sum_{r=0}^D m_r\alpha_r$ plus the permitted linear phase, $i=\min\{r:m_r\ne0\}$, $d=D+1-i$. At $d<100$ the original proof gives a fixed power saving uniformly: the Taylor degree used there is d, and the bounds on the leading coefficient still hold with the permitted least-index multiplier. The extra linear phase in the $i=0$ case does not affect that coefficient since $D+1\ge2$.

Let $d\ge100$, $k=2d$, $B=\lfloor R^{1/5}\rfloor$. Average translates by $xy$, $1\le x,y\le B$, losing at most $2B^2$ summands at the ends per translate. If G is defined only on the indicated neighborhood this still suffices since $B^2<R/2000$. At each integer t in the original interval replace $G(t+xy)$ by its degree-k Taylor polynomial in $xy$,
$$
 \sum_{j=0}^k \gamma_j(t)(xy)^j .
$$
Cauchy's estimate and the series for the derivatives of X give an error at most
$$
 \exp(O(D))R^{d-1/2+1/(1000u)}(B^2/R)^{k+1}\le R^{-1}.
$$
For integers $4d/3\le j\le7d/5$ we have
$$
 R^{d-1/2-j-1/100}\le|\gamma_j(t)|\le R^{d-1/2-j+1/100}. \tag{1}
$$
Indeed the leading term in $\sum_{r=i}^D m_r\binom{r+j}{j}\alpha_{r+j}$ is the one with $r=i$, and $D+1\le i+j\le 2D+2$. Subsequent terms each gain at least $R^{-1}$ before coefficient bounds, which are at most $\exp(O(D))R^{1/(1000u)}$. The strengthened lower bound and $\log R\ge u^{100}$ suffice uniformly.

### A double moment and its tensor bound

Let $s\ll k^2\log(2k)$ be given by [mean.md (A)](mean.md). Dropping the constant phase write
$$
 S=\sum_{1\le x,y\le B} e\left(\sum_{j=1}^k\gamma_j x^j y^j\right).
$$
Use $v_j=\sum_{l=1}^s y_l^j$ and let $b_v$ count the ordered s-tuples giving v. Similarly let $a_z$ be the weighted counts with $z_j=\sum x_l^j$, weights $\prod_l \xi_{x_l}$ for some numbers $|\xi_x|=1$. Two applications of Hölder give
$$
 |S|^{s^2}\le B^{2s(s-1)}
 \sum_v b_v\left|\sum_z a_z e\left(\sum_j\gamma_j z_j v_j\right)\right|. \tag{2}
$$
For clarity: first $|S|^s\le B^{s-1}\sum_x|\sum_v b_v e(\sum_j\gamma_j x^j v_j)|$. Choose $\xi_x$ to remove the absolute values, interchange x and v, and take absolute values termwise over v. Raise to s and apply Hölder with weights $b_v$ of total $B^s$, expanding the s-th power inside the modulus. This is (2).

We have $\|a\|_2\|b\|_2\le J_s(B)$ by the counting definition of the moment. Pad the vectors with zeros on $1\le z_j,v_j\le N_j=sB^j$. The matrix in (2) is a tensor product of $M_j=(e(\gamma_j z v))_{1\le z,v\le N_j}$. Its 2-norm is at most the product of their operator norms (apply them on successive coordinate fibers). For each j use the trivial bound $N_j$, except in the range of (1). There, uniformly for sufficiently large $c_0$,
$$
 |\gamma_j|N_j<1/2,\qquad |\gamma_j|N_j^2\ge R^{0.15d},\qquad N_j\ge R^{d/4}.
$$
These follow from $d-4j/5\le-d/15$, $d-3j/5\ge0.16d$ and $d\ge100$, absorbing the floor in B and the factor s. In the Gram matrix the diagonal entries are $N_j$ and entries at distance $l>0$ from the diagonal have modulus at most $1/(2l|\gamma_j|)$ by a geometric sum. The absolute row-sum bound on the largest eigenvalue gives
$$
 \|M_j\|/N_j\le
 \left(\frac{1}{N_j}+\frac{C\log(2N_j)}{|\gamma_j|N_j^2}\right)^{1/2}
 \le R^{-d/20}.
$$
The last inequality is uniform since $\log N_j\ll d\log R$.

There are at least $d/20$ such coordinates. By Cauchy in (2), $K=k(k+1)/2$, and (A),
$$
 \left(\frac{|S|}{B^2}\right)^{s^2}
 \le B^{-2s}J_s(B)\,s^k B^K R^{-d^2/400}
 \le \exp(O((k+1)^{12})) B^{1/20} R^{-d^2/400}
 \le R^{-d^2/500}.
$$
Thus the normalized saving is at least $c/(d^2\log^2(2d))$ in the exponent of R, for an absolute $c>0$. This dominates $u^{-81/40}$ with room as $u=D+c_0$ and $c_0$ is chosen sufficiently large. The translation cost $O(B^2/\#I)$ and Taylor error are much smaller, even in the shortened intervals. This proves the improvement.

## 2. Propagating the stronger hypotheses

At the initial progression $X=(a/q-B_{\rm pre})^{-1/2}$ with step $h_0$, the normalized derivatives have magnitude
$$
 4^{-m}\binom{2m}{m}(h_0/q)^m X^{2m+1}.
$$
Here $h_0/q\ge1/(2M^2 R)$, $X\ge M=Y$, so the stronger derivative bound holds. At a new phase, the disk estimate in [the main proof §2](report.md) gives the coefficient lower bound for **all** $D'+1\le m\le2D'+2$ by the same calculation: the model is at least $100^{-m-1}$, and $O(30^m/R')$ is negligible since $\log R'\ge(u')^{100}$. Converting from v to z gives precisely the required scale $Y'(R')^{-m}$.

Take
$$
 \rho=101/20,\quad u'=\lceil u^\rho\rceil,\quad D'=u'-c_0,\quad
 \nu=u^{-81/40},\quad \sigma=u^{-5}.
$$
The modified parameter comparisons are
$$
 u^{-6}\le\frac{\log R'}{\log R}\le3u^{-81/20},
 \qquad V\ge R^{-5u^{-41/20}} . \tag{3}
$$
The first follows from $\log Y'=(3/2)\log M-(1/2)\log\delta$ as before. For the second the log-volume cost divided by $\log R$ is at most $D\sigma+(D(D+1)-1)3u^{-81/20}$ up to constant-factor changes. The important strict inequalities are $2<81/40<41/20$, so the diagonal $H^{-1}$ and Fourier tails still suffice, and $5u^{-41/20}=o(\nu)$. The estimates are asymptotic with an absolute, possibly very large $c_0$. The Cauchy remainders in moving the marks still use $(D+1)(1/(10^5u^2)+3u^{-81/20})=o(1)$.

For precision, in [overlap.md](overlap.md) change the content threshold to $B_0=R^{40u^{-41/20}}$ and replace the exponents $5u^{-4},10u^{-4},20u^{-4}$ controlling the volume loss and large powers by $5u^{-41/20},10u^{-41/20},20u^{-41/20}$. The small multipliers remain above $R^{-1/(1000u)}$; the large-power primitive bound uses $B_0^{-1/(D(D+1))}\le R^{-40u^{-81/20}}$, and $L\gg R^{u^{-6}}$ at the unshortened comparison. In [joint.md](joint.md) use $V_d\ge R^{-6u^{-41/20}}$; the extra cost $D W^{0.75}$ and smoothing cost $O(D W^{0.8})$ remain negligible. All degree and log-size bounds there continue to hold by $u\le W^{1/500}$ and geometric growth of the orders. These changes preserve the same exceptions.

Finally $\log u_j\asymp \rho^j$ since $\rho\log u\le\log\lceil u^\rho\rceil\le\rho\log u+1$. The maximal stage count, allowing the extra transition in the retention proof, now has
$$
 (3/2)^r\asymp(\log\log q)^{\log(3/2)/\log\rho},
 \qquad \log(3/2)/\log\rho>1/4
$$
because $(3/2)^4=81/16>101/20$. This gives the asserted common threshold. More generally the same choices with fixed $5<\rho<101/20$ work with $\nu=u^{-(\rho-1)/2}$ and log-volume exponent $\rho-3$; one must retain $\rho-3>(\rho-1)/2>2$. We make no endpoint claim at $\rho=5$.

