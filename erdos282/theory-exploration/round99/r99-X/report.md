SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


# R99-X | A sublinear all-depth terminal-root bound

**Theorem.** Consider all rational inputs to the original square greedy algorithm whose first root is an ordinary ceiling $n_0\ge5$. For a terminating input write $n_0,\ldots,n_t=N$ for its roots and $B_0$ for its reduced denominator. Then for every $\epsilon>0$
$$
 \boxed{\displaystyle
 \sum_{t\ge2,\ N\le X}\min(1,n_0^2/\sqrt{B_0})
 \ll_\epsilon X^{26/27+\epsilon}.}                                      \tag{1}
$$
The sum is over inputs, not merely over the distinct N. No squarefreeness, initial scale or upper bound on t is imposed. In particular the number of such words with $B_0\le n_0^4$ is sublinear in the last-root bound. The number of distinct last roots realizable by such inputs with $B_0\le X^\delta$ is power sparse for $\delta<2/27$, since each contributes weight at least $X^{-\delta/2}$. For ordinary entry the weight 1 is also allowed throughout $B_0\le n_0^{4+\eta}$ at the price of $X^{2\eta/9+o(1)}$ in (1).

Ordinary tails here are actual trajectories: $1/n_i^2\le R_i<(n_i-1)^{-2}$ before each subtraction. The gap to the next root is automatic, $n_{i+1}> n_i^{3/2}/2$, and all later choices are ordinary by [R80-X §1](../../round80/r80-X/report.md). Thus any portion of an original trajectory after a skip at or beyond 5 can be tested against (1) if at least three terms remain. This does not impose a uniform bound on the height of the terminal root from a given starting denominator, nor does it settle Erdős #282.

## 1. Discharging every prefix by a potential

Work on $X\le N<2X$, using $\log_X$ throughout except where indicated. All upper bounds on exponents below allow additive $o(1)$, uniformly in the boxes specified next. Decompose the roots $n_i$, the reduced denominators $B_i$ of $R_i$, and a fixed number of extra integer parameters from the last three roots into dyadic boxes. We have $B_i\mid(\prod_{j=i}^t n_j)^2\le X^{6+o(1)}$ by the growth inequality. The number of steps is $O(\log\log X)$ by applying the same inequality to $\log(n_i/4)>0$. All decompositions together cost $X^{o(1)}$; exponents of boxed quantities may be taken at any realizing point within a box, since the error per quantity is $O(1/\log X)$.

A one-step inverse count will also be used **out of order**. Fix any positive reduced fraction $A'/C$, and form $A/B=A'/C+1/n^2$ in lowest terms, $B\le U^2$. For polynomially bounded C and U, the number of n is at most
$$
 X^{o(1)}\max(1,U/\sqrt C).                                             \tag{2}
$$
Indeed let $G=(B,C),\ B=G b,\ C=G c,\ d=A c-A'b$. Then $(b,c)=(d,bc)=1$ and $n^2d=C b$, hence $d\mid G$. Given the divisor choices $G,d$ of C, put $b_0$ equal to the squarefree kernel modulo squares of $C/d$. Necessarily $b=b_0 s^2$ with $s\le U/\sqrt{G b_0}$ and
$$
 A'b_0s^2\equiv-d\pmod c.
$$
All entries of this congruence are units at solutions, giving at most $4\cdot 2^{\omega(c)}$ residue classes by prime powers. This proves (2) since $c\sqrt{G b_0}\ge\sqrt C$. For clarity, a unit quadratic congruence has at most two roots at an odd prime power and four at a power of 2: dividing by one solution reduces to $(u-1)(u+1)\equiv0$, and the factors have gcd at most 2.

For iteration of (2) its loss per step can be bounded by $\exp(O(\log X/\log\log X))$. Indeed for a divisor count on any polynomially bounded integer, primes up to $\sqrt{\log X}$ contribute log loss $O(\sqrt{\log X}\log\log X)$ and the sum of exponents above that threshold is $O(\log X/\log\log X)$. Use (2) only for the steps with $\log n_i\ge \log X/(\log\log X)^3$ (natural logs). There are $O(\log\log\log X)$ such steps. For all smaller steps the product of their root upper bounds is $X^{o(1)}$ by the same geometric growth, so even unrestricted enumeration costs $X^{o(1)}$.

Set
$$ x_i=\log_X n_i,\quad y_i=\tfrac12\log_X B_i,\quad
 E_i=2x_i-y_i,\quad D_i=(y_i-y_{i+1})_+,\qquad
 \Phi(E)=\min(E,E/3). $$
We have $y_i\ge x_i-O(1/\log X)$ by positivity, $y_{i+1}\le y_i+x_i$ by subtraction, and $x_{i+1}\ge3x_i/2-O(1/\log X)$. Consequently
$$ D_i\le\Phi(E_{i+1})-\Phi(E_i)+O(1/\log X).                            \tag{3}$$
Without a denominator drop, E cannot decrease beyond this tolerance. With a drop, $\Delta E\ge x_i+D_i-O(1/\log X)$, while $D_i\le x_i/2-E_i+O(1/\log X)$; hence $\Delta E\ge3D_i+2E_i-O(1/\log X)$. These two lower bounds on $\Delta E$ prove (3) on each side of zero and across it.

By (2), each step going back from the final three roots has cost exponent at most $D_i$ besides the total $o(1)$ loss just justified. The input weight has exponent $\min(0,E_0)\le\Phi(E_0)$. Thus, **including every earlier root and the weight**, per final triple the cost exponent is at most
$$ \Phi(E_{t-2})+o(1).                                                  \tag{4}$$

## 2. Count the last triple in three different orders

Write the roots of this triple as $K<M<N$, of exponents $z,y,1+o(1)$ with $z\le4/9+o(1), y\le2/3+o(1)$. Let B be the reduced denominator of $1/K^2+1/M^2+1/N^2$ and $b=\tfrac12\log_X B$, so (4) becomes $\Phi(2z-b)$ and $b\ge z-o(1)$. Let T be the log-count of possible triples within a nonempty box. Index the three pairs by $1=KM,\ 2=KN,\ 3=MN$.

For any pair of roots $U<V$ write $U=g s,V=g r,(r,s)=1$, and
$$
 D=(g^2,r^2+s^2),\qquad H^2=(g r s)^2/D,\qquad
 p=\log_X s,\quad m=\log_X V,\quad d=\tfrac12\log_X D,\quad h=\log_X H=m+p-d .
$$
Here $H^2$ is the reduced denominator of the pair since $(rs,r^2+s^2)=1$. Box $g,r,s,D$ for every pair. The number of pairs in these ranges is at most
$$ X^{h-\min(p,d)+o(1)}.                                                \tag{5} $$
Indeed fix g and a divisor D of $g^2$. The slopes $r/s$ corresponding to $r^2+s^2\equiv0\bmod D$ are in $X^{o(1)}$ residue classes, as in (2). Within each class distinct reduced slopes are separated on the real line by $\gg D/s^2$, by the nonzero cross determinant. Their range is $O(r/s)$, giving $O(1+rs/D)$ choices per class. After summation over g the second term has exponent $h-d$ while $\log_X g\le h-p+o(1)$ by $D\le2r^2$. This proves (5).

Now add the missing root to the pair via (2) with $C=H^2$ and $U^2$ there the upper bound on B. This gives **simultaneously**
$$ T\le \max(b,h_j)-\min(p_j,d_j)+o(1)\qquad(1\le j\le3).              \tag{6}$$
Also
$$ h_1+h_2+h_3\le z+y+1+b+o(1).                                      \tag{7}$$
To see this, sort the valuations of the three roots at a prime as $a\le e\le c$, and let $t_p=v_p(B)/2\le c$. When $t_p=c$ the sum of the three pair half-orders is at most $e+2c$. When $t_p<c$ one must have $e=c$. The pair omitting the smallest valuation has half-order at most $\max(a,t_p)$ by subtracting that term from the triple, and the other two have half-order at most c. In both cases the sum is at most $a+e+c+t_p$, proving (7).

## 3. Recover the common and one pair layer for free

The following estimate compensates for the case when all three reduced pair denominators are large. Put
$$ L=\operatorname{lcm}(K,M,N),\qquad E_U=L/U,\qquad C_*=\sum_{U=K,M,N}E_U^2.$$
At each prime with the notation of (7), assign the half-integer amount $(a-t_p)_+$ to the common layer. Any remaining amount
$$ \gamma_{j,p}=(c-\max(a,t_p))_+ $$
of the deficit $c-t_p$ belongs to the unique pair j of equal largest valuations, when positive; give the other pairs zero. Let $\gamma_j=\sum_p\gamma_{j,p}\log_X p$ and let $\alpha,\beta_j$ be the integers formed using the **ceilings at each prime** of the common and the j-th pair amounts, respectively. Thus
$$
 \log_X(L/\alpha)\le b+\textstyle\sum_j\gamma_j,\qquad
 \alpha\mid(K,M,N),\quad\alpha\mid C_* .
$$
The latter divisibility uses $v_p(C_*)\ge2(c-t_p)$.

For a positive j-amount on the pair U,V omitting W we have $v_p(E_W)=c-a\ge\gamma_{j,p}$. It follows that $v_p(E_U^2+E_V^2)\ge2\gamma_{j,p}$, so $\beta_j\mid E_U^2+E_V^2$. Because $v_p(U)=v_p(V)=c$, the half-order of the denominator of this pair is at most $c-\gamma_{j,p}$; hence
$$
 0\le\gamma_j\le d_j,\qquad \gamma_1\le p_2,\quad \gamma_1\le p_3.     \tag{8}
$$
The last two inequalities use $\gamma_{1,p}\le c-a$ on the primes with K and M both strictly higher than N.

For **any** index j, guess the integer $L/(\alpha\beta_j)$. The integers $E_U,E_V,E_W/\beta_j$ are all divisors of this guess: for U,V this uses $\alpha\beta_j\mid U,V$ since the two ceilings are bounded separately by a and $c-a$, and for W it uses $\alpha\mid W$ and $\beta_j\mid E_W$. Recover $\beta_j$ from the divisors of $E_U^2+E_V^2$, and then $\alpha$ from the divisors of $C_*$. All numbers are polynomially bounded and this specifies the three roots. Therefore
$$
 T\le b+\sum_{j=1}^3\gamma_j-\max_j\gamma_j+o(1).                       \tag{9}
$$
One can box the $\gamma_j$ by their exponentials, whose squares are integers. The ceilings are not assumed to cost a subpower: they only decrease the bound on the integer guess.

## 4. Closing the inequalities

It suffices to prove $T+\Phi(2z-b)\le26/27$ ignoring the $o(1)$ terms, formally by taking a convergent subsequence of all the bounded exponents. If $T\le b$ the expression is at most $2z\le8/9$. If $T\le y$ it is at most $y+z/3\le22/27$. Otherwise $h_j\ge T$ and $\min(p_j,d_j)\le h_j-T$ for each j by (6). Since $h_j=m_j+p_j-d_j$, we have
$$
 d_j\le\max(m_j,h_j)-T .
$$

* If $h_2,h_3\ge1$, then all $h_j\ge m_j$. By (7)–(9),
$$ 3T\le3b+2\sum_j d_j\le3b+2(1+z+y+b-3T),\qquad
 T+\Phi(2z-b)\le T+\tfrac59(2z-b)\le (2+12z+2y)/9\le26/27. $$
* If some $h_j\le1$ for $j=2$ or 3, then $d_j\le1-T$ and $p_j\le h_j-T\le1-T$. Equations (8)–(9) give $T\le b+\gamma_1+\gamma_j\le b+2(1-T)$. Hence
$$ T+\Phi(2z-b)\le T+\tfrac13(2z-b)\le(2+2z)/3\le26/27 . $$

This proves (1) on summing the boxes and then dyadic N. The extra exponent for $B_0\le n_0^{4+\eta}$ follows from $n_0\le X^{4/9+o(1)}$.

## 5. Why length two is genuinely different

For $Y$ large choose integers $2Y\le g\le2.05Y,\ Y\le s\le1.05Y,\ 1.8Y^2\le r\le1.9Y^2$ with $(r,s)=1$. Then $M=gs,\ N=gr$ give ordinary words of length two: $N>M^{3/2}$ and hence $1/N^2<(M-1)^{-2}-M^{-2}$. Also $N\le4Y^3$ and $\sqrt{B_0}\le gsr\le M^2$. There are $\gg Y^4$ such words: to bound the noncoprime proportion sum the upper counts $(L_s/d+1)(L_r/d+1)$ for common divisors $2\le d\le1.05Y$, where $L_s,L_r$ are interval lengths. The main proportion $\sum_{d\ge2}d^{-2}<1$ and the remaining errors are $o(1)$ in proportion. Thus no sublinear analogue of (1) holds with length two included.

Run **python3 -B verify.py** in this directory for independent integer, valuation, combinatorial and endpoint checks. These checks do not extrapolate the count or decide termination.
