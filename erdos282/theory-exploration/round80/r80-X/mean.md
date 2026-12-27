SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Uniform oscillation lemma used in R80-X

Here and in [the application](report.md), absolute constants are independent of the derivative order. This proof is included to control that dependence, not as a priority claim about exponential sums. Write $e(x)=\exp(2\pi i x)$, and use natural logs. All intervals of summation contain integers. We use Bertrand's postulate, orthogonality and Cauchy's estimates.

## 1. A coarse uniform Vinogradov mean value bound

Let $k\ge1$, $K=k(k+1)/2$, and
$$
 f(\mathbf t)=\sum_{1\le n\le X} e(t_1 n+\cdots+t_k n^k),\qquad J_s(X)=\int_{[0,1]^k}|f|^{2s}\,d\mathbf t
$$
for positive integers $X,s$. For some integer $s\ll k^2\log(2k)$,
$$
 J_s(X)\le \exp(O((k+1)^{12})) X^{2s-K+1/20}. \tag{A}
$$
The case $k=1$ is immediate with $s=1$. For $k\ge2$ start at $s=K$ with the trivial loss $\Delta=K$ in an upper bound $B X^{2s-K+\Delta}$, $B\ge1$. A step from s to $s+k$ replaces the loss by $(1-1/k)\Delta$, multiplying B by at most $\exp(O((k+1)^8))$ in the range $s\le K+k\lceil k\log(20K)\rceil$. This proves (A) by at most $\lceil k\log(20K)\rceil$ steps.

For the step, let G be the part of $f^k$ with all k indices distinct. It equals the sum over permutations $\pi$ of k letters of
$$
 \operatorname{sgn}(\pi)\prod_{\text{cycles }D\text{ of }\pi} f(|D|\mathbf t).
$$
Indeed the signed sum over permutations preserving the tuple is one for a distinct tuple and zero otherwise. If $|f|\ge\sqrt X$, the nonidentity terms total at most $k! X |f|^{k-2}$ in absolute value: on m moved letters there are at most $m/2$ nonsingleton cycles. Thus either $|f|^2\le2k!X$ or $|f|^k\le 2|G|$. The first range contributes at most $(2k!X)^{s+k}$ to $J_{s+k}$, acceptable since $s+k\ge K$.

We may take $X\ge(2k)^k$, smaller X following directly from the trivial estimate with the indicated constant. Pick $k^3+1$ distinct successive primes starting beyond $X^{1/k}$, all at most $2^{k^3+1} X^{1/k}$ by Bertrand. For each distinct tuple at least one of these primes p makes its entries distinct modulo p: otherwise their product divides the nonzero product of the pairwise differences, whose absolute value is at most $X^{k(k-1)/2}$. Assign the tuple to its first such p, giving $G=\sum_p G_p$. Cauchy reduces the large range to bounding $\int |G_p|^2 |f|^{2s}$ up to polynomial factors in k.

Write $f=\sum_{v\bmod p} f_v$ by classes. Hölder bounds that integral by $p^{2s-1}\sum_v\int |G_p|^2 |f_v|^{2s}$. By orthogonality, the two k-tuples x,y in each integral obey
$$
 \sum_i(x_i-v)^j\equiv\sum_i(y_i-v)^j\pmod{p^j}\quad(1\le j\le k),
$$
by translating the full moment equations. For fixed x there are at most $k!p^{K-k}$ possibilities for y modulo $p^k$: lift the k right hand sides from the prescribed classes modulo $p^j$ to classes modulo $p^k$ at a cost $p^{\sum(k-j)}$. Each prescribed vector has at most $k!$ solutions modulo p by Newton's identities since $p>k$. On distinct residues the Jacobian determinant is a unit (Vandermonde times $k!$), so each solution lifts uniquely at each further level by solving the linear system for the next base-p digits. Since $p^k>X$ this also bounds actual y.

For fixed x,y the remaining inhomogeneous count is bounded by $J_s(\lceil X/p\rceil)$ by taking absolute values in its Fourier integral, translating and rescaling the single progression (equivalently, the homogeneous moment equations are invariant under a common affine change). The resulting upper bound for each p is
$$
 p^{2s}X^k k!p^{K-k} B(2 X^{1-1/k})^{2s-K+\Delta}
 \le B\exp(O((k+1)^8)) X^{2(s+k)-K+(1-1/k)\Delta}.
$$
Here $2K-k=k^2$, and $\lceil X/p\rceil\le2X^{1-1/k}$ even for $p>X$. This proves the step.

## 2. Polynomial sums in a short leading-coefficient range

Take degree $d=k+1\ge2$. Let P have real leading coefficient $\alpha$, and take an integer L large enough that
$$
 L^{-k-0.56}\le |d\alpha|\le L^{-k-0.44},\qquad L\ge 100 .
$$
With s as in (A),
$$
 L^{-1}\left|\sum_{n=1}^L e(P(n))\right|
 \le \exp(O((k+1)^{12})) L^{-1/(10s)}. \tag{B}
$$

Average over translates $a=1,\ldots,A=\lfloor L^{9/10}\rfloor$, losing at most $2A$ terms per translate. Apart from a phase the translated sums are the values at points $\mathbf t(a)$ of
$$
 F(\mathbf t)=\sum_{n=1}^L e(\alpha n^d+t_1n+\cdots+t_k n^k).
$$
The last coordinates are $\beta+d\alpha a$ modulo one. Their total real range is less than one, and spacing is at least $L^{-k-0.56}$ before reduction.

For completeness, $|F|^{2s}$ is reproduced by convolution with the product over j of $2\mathcal F_{2b_j}-\mathcal F_{b_j}$, $b_j=2sL^j$, where $\mathcal F_b(t)=b^{-1}|\sum_{h=0}^{b-1}e(ht)|^2$. Its Fourier multiplier is one for frequencies of size at most $b_j$ on axis j. Each kernel is $O(b_j/(1+b_j\|t\|)^2)$, with distance to the nearest integer. Bound the first $k-1$ factors by their suprema. In the last coordinate each interval of length $1/b_k$ contains $O(1+L^{0.56})$ points even across the wrap, so summing the last kernel in a uses at most $O(b_k L^{0.56})$. Consequently
$$
 \sum_a |F(\mathbf t(a))|^{2s}
 \le (C s)^k L^{K+0.56}\int |F|^{2s}
 \le \exp(O((k+1)^{12})) L^{2s+0.61}.
$$
Indeed by orthogonality the integral is bounded by $J_s(L)$ since the top-degree weights have modulus one. Taking the mean, then the $2s$-th root and including $2A/L$ proves (B).


## 3. Uniform real phases of varying order

Choose an absolute integer $c_0$ sufficiently large throughout, let $D\ge1$ be integral, $u=D+c_0$, $R>1$ with $\log R\ge u^{100}$, $Y=R^{D+1/2}$. Call X **admissible** on a real interval I of length between $R/1000$ and $10R$ if:

* It is holomorphic on the $R/1000$-neighborhood of I with $|X|\le100Y$ there.
* On I it is real with $Y/10\le X\le10Y$ and
$$
 |X^{(D+1)}|/(D+1)!\ \ge 1000^{-D-2} R^{-1/2}.
$$

Put $\alpha_i=X^{(i)}/i!$. Uniformly in every nonzero integer vector $(m_0,\ldots,m_D)$ with $\max |m_i|\le R^{1/(1000u)}$ we claim
$$
 \frac{1}{\#(I\cap\mathbb Z)}
 \left|\sum_{a\in I\cap\mathbb Z}e\left(\sum_{j=0}^D m_j\alpha_j(a)\right)\right|
 \le R^{-\nu},\qquad \nu=u^{-16/5}. \tag{C}
$$

Let i be the **least** index with nonzero coefficient and $d=D+1-i$. On a block starting at t, the coefficient of degree d of the Taylor polynomial is
$$
 \alpha=\sum_{j=i}^D m_j {j+d\choose d}\alpha_{j+d}(t).
$$
Its first summand involves exactly $\alpha_{D+1}$. The others total at most $\exp(O(D))R^{-3/2+1/(1000u)}$ by Cauchy's estimates, and hence
$$ R^{-1/2-1/(100u)}\le|\alpha|\le R^{-1/2+1/(100u)} .$$
Here and below constants in $O(\cdot)$ are absolute; $c_0$ can absorb finitely many numerical lower thresholds. For $d\ge2$ use blocks of $L=\lfloor R^{1/(2d-1)}\rfloor$ integers, and for $d=1$ use $L=\lfloor R^{2/3}\rfloor$. On each block the Taylor error is at most
$$
 \exp(O(D))R^{-3/2+1/(1000u)}L^{d+1}\le R^{-1/8}.
$$
This follows also by summing the Cauchy series from degree $d+1$, using $\binom{j+r}{r}\le2^{j+r}$. A leftover block costs $O(L/R)$ in proportion. For $d=1$ the geometric progression gives a normalized bound $O(R^{1/2+1/(100u)}/L)$. Otherwise $d|\alpha|$ lies in the range in §2 for $k=d-1$, so use (B), unchanged by translating the polynomial argument. As $s\ll d^2\log(2d)$ and $\log R\ge u^{100}$, the logarithmic saving before absorption is at least $c\log R/(u^3\log(2u))$ for an absolute $c>0$. This dominates $\nu\log R$ when $c_0$ is sufficiently large. This proves (C).

