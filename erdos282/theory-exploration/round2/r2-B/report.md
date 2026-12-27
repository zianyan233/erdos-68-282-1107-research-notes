<!-- SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude -->
<!-- Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved. -->

# R2-B · Integer escape on a prescribed odd-greedy word

**[PROVED — PAPER] Decision.** For exactly $8N$ fresh steps the **least** modulus is $Q_N=4P^N$, $P=2^{10}11^2 13^2$. The leading 16 counts one extra dyadic pair. Requiring *every* denominator through the terminal one to be a unit at all three primes is a third finite test, of least modulus $143Q_N$. The distinction disappears for infinite legality, not for finite counts. A single escaping legal tail forces $\log N/\log256+O(1)$ positive representatives for every fixed $\kappa>0$. A strict liminf deficit at **one** such $\kappa$ suffices.

**[PROVED — PAPER] Results beyond the threshold reduction.** §3 gives a coprime-modulus dispersion inequality. Combining the 13-tree with the dyadic tree beats both the minimum local dimension and the single-tree transfer with the *same* 13-adic Fourier input. §§4–5 give a jet-free extension of T-B1 to nonstationary polynomial systems and Fourier decay on actual orbit graphs, uniform even in the time separation of a pair after accounting for the consumed precision. §6 proves an exponential lower bound for the **sum of absolute contributions on the short frequency band itself**, with large conductor at **every** prime, not merely the existence of a large primitive coefficient somewhere. §7 identifies the exact dependence of overlapping orbit tests.

**[OPEN]** These results do not prove a sub-logarithmic subsequence, exclude an individual legal integer, or settle Erdős #282. The obstruction is to a specified use of absolute values, not to all signed Fourier arguments. The extensions below are relative to the supplied results; no external priority or new formal verification is claimed.

## 1. Three objects and the endpoint audit

**[PROVED — PAPER] Conventions.** Use natural logarithms, index the word $A=(8,11,16,13,16,11,8,13)$ cyclically from 0, and define $T_i(x)=x(x+A_{i+1})/A_i$, $B_0=X$, $B_{i+1}=T_i\circ B_i$, $F=B_8$. For a general row $(a,c,g)$ write $r=gc$, $q=ag$, $T(x)=x(x+r)/q$. These three questions have different predicates:

1. **[PROVED — PAPER] Raw polynomial.** $I_{\rm esc}(F)$ asks only for integer returns at all times and escape in absolute value. For this $F$ its natural density is $221/104412$ (authorized track-B report §§2.2–2.3, checked in the red-team audit §2.2). The input here from that proof is the local trap/cylinder squeeze, not a claim that closed local sets always have a product natural density. The three raw masses multiply as $(11/336)(221/1243)(4/11)$. For example $b=3533$ has an even third formal choice but enters $b_i/A_i\in2288\mathbb Z_{>0}$ at row 3. This lattice persists since $y'=y+(A_i/A_{i+1})y^2$ and $A_{i+1}\mid2288$; it escapes.
2. **[PROVED — PAPER] Restricted local objects.** For $p=2,11,13$, $E_p\subset\mathbb Z_p$ requires all intermediate denominators of $A$ to be units for all time. $E_N$ below is the simultaneous residue projection at the precision for $8N$ legal rows. It is not the unrestricted integral tree. A compatible tuple of local points need not be a diagonal ordinary integer.
3. **[PROVED — PAPER] Genuine paths.** At a fresh step from reduced $a/b$ the odd label is the least available odd $d$ with $d\ge b/a$; an infinite positive tail has strict inequality. The new reduced fraction is $c/b'$ precisely when
   $$
   ad=b+r,\qquad bd=g b',\qquad \gcd(c,b')=1.
   $$
   In particular $\gcd(r,bd)=g$. Require $b,d,b'$ odd, $\gcd(a,b)=1$, and $0<r<2a$. For a prescribed admissible row the modular tests are
   $$
   (b,2a)=1,\qquad b+r\equiv a\pmod{2a},\qquad
   T(b)\in\mathbb Z,\qquad (T(b),2c)=1.                     \tag{1}
   $$
   The inequalities and deletion rule are not consequences of polynomial integrality.

**[PROVED — PAPER] Freshness and shifting.** Write $y=b/a$, $s=r/a$. Then $d=y+s$, $y'=yd/s=y+y^2/s$. If $y>2$ and the first choice is fresh, $y'>d$ and $y'>y$, so no previously chosen label can intervene thereafter. For an infinite run with deletion, the remainders decrease to zero: otherwise all sufficiently large odd labels are eligible, and least-unused selection would subtract a divergent odd harmonic tail. Choices are increasing since smaller skipped odds remain ineligible. Once $y>2$, there must eventually be a fresh step: if every ordinary minimum is blocked, each next choice is the previous one plus two, again impossible. Thus we may shift as far as necessary, then take the next occurrence of the specified phase. For $A$ this gives $b>16$; an assertion that the *first* visit after an arbitrary start already has this bound is unnecessary.

**[PROVED — PAPER] Infinite equivalence for $A$.** On this cancellation-one word $b'=bd$; an acquired prime in $\{2,11,13\}$ persists and conflicts with oddness or a later numerator. Conversely, at an integer $b>16$ simultaneous infinite units force every intermediate rational to be integral (only these primes divide row denominators), and $d=b'/b=(b+c)/a$ is integral since $(a,b)=1$. It is odd, each next state is reduced, and the gap and real inequalities above implement the genuine greedy process starting with empty history. This proves the diagonal equivalence for this word, with the stated size convention, not a general rule for cancellations.

### 1.1 Exactly $8N$ rows

**[PROVED — PAPER] Definition.** $E_N$ is the subset of $\mathbb Z/Q_N\mathbb Z$ passing (1) at rows $0,\ldots,8N-1$. Use the local conditions in (1) prime by prime. For $b>16$ these are exactly the finite fresh greedy rows, including the terminal reduced state. Equivalently this set is the projection of $\prod E_p$ to these precisions, as proved below; *not every lift* is in $\prod E_p$.

**[EXACT COMPUTATION] Local block data.** At an odd prime group through the next division by that prime, inclusive. The initial row at 2 is followed by pairs starting at odd phases. Allowed inputs in the regular blocks are:

| prime | start phase | input | precision consumed |
|---|---|---|---|
| 2 | initial 0 | $13\bmod16$ | 4 fixed input bits, output odd |
| 2 | 1, 3 | $7,9\bmod16$ | 3 bits in odd coordinates |
| 2 | 5, 7 | $1,7\bmod8$ | 2 bits in odd coordinates |
| 11 | initial 0 | $2,9\bmod11$ | 1 digit |
| 11 | 2 | $4,5\bmod11$ | 1 digit |
| 11 | 6 | $1,3,6,8\bmod11$ | 1 digit |
| 13 | 0 | $4,11\bmod13$ | 1 digit |
| 13 | 4 | $6,9\bmod13$ | 1 digit |

**[PROVED — PAPER] Odd-prime proof.** Before a dividing row all divisions in its block are by units. The last input must be $-c\bmod p$, not zero. Enumerate that test and the derivative of $p$ times the block modulo $p$; the table lists the simple roots. The only extra candidate is 10 at $(11,6)$: all its lifts modulo 121 give 7 at phase 2, excluded by the next block, which is always present when this block is completed. For a regular root $z$, substituting $z+pt$ into the block gives an integral polynomial in $t$ with unit linear coefficient and higher coefficients divisible by $p$. It is onto $\mathbb Z_p$ and isometric in $t$ by contraction of the nonlinear part. Zero cannot occur earlier in a successful block since it would persist up to the division. At 11 the last two rows after the last phase-5 division impose no more 11-test.

**[PROVED — PAPER] Dyadic proof.** The first row requires $b+11\equiv8\bmod16$. In $z=(b-13)/16$ the output coordinate $(T_0(b)-1)/2$ is an integral quadratic with odd linear and even quadratic coefficient. For an odd-phase pair put $a=A_s$, $B=A_{s+1}=2^e$, $c=A_{s+2}$ and $w=x(x+B)/a$. The pair gives $w(w+c)/B$. For odd $x$, testing $w+c\equiv B\bmod 2B$ gives the table. The numerator derivative $(2w+c)(2x+B)/a$ has valuation 1. Substitution $x=x_*+2^e t$ and normalization to the odd output coordinate give unit linear coefficient and all higher coefficients even ($e\ge3$). Thus the pair consumes $e-1$ extra bits, not $e$, in odd coordinates.

**[PROVED — PAPER] Count and minimality.** After the initial row there are $4N-1$ pairs and a final unpaired row 7, automatically odd at 2. The pair costs are $3,3,2,2$ repeated with the final 2 omitted. Hence the total is $4+(10N-2)=10N+2$. At 11 the blocks are one initial, $N$ from phase 2 and $N-1$ from phase 6. At 13 there are $2N$ blocks. This gives
$$
\begin{array}{c|c|c}
p & m_p & H_p\\ \hline
2&2^{10N+2}&16^N/2\\
11&11^{2N}&8^N/2\\
13&13^{2N}&4^N
\end{array}
\qquad
Q_N=4P^N,\quad H_N=\#E_N=512^N/4,\quad
H_N/Q_N=40898^{-N}/16.                                      \tag{2}
$$
All final branches map onto their indicated coordinates and admit arbitrary further regular choices, proving the projection assertion. No local final digit is redundant: over each occupied penultimate digit prefix there are respectively $1,2,2$ final lifts, strictly fewer than $p$. At 2 the last pair has two choices differing already in the first bit of its block. A period of the simultaneous test induces a period of each local projection; invariance under a shift of lower valuation would imply invariance under $m_p/p$. This proves least modulus, not just sufficiency.

**[PROVED — PAPER] Why 16 also occurs.** Taking $4N$ pairs after the initial row tests through row $8N$ inclusive, giving $2^{10N+4}$ and $16^N$ dyadic classes. The archive's `INTERSECTION.md` §3.2 stops one pair earlier; track-B §§2.3,5 counts complete pairs in its dyadic check. Simply expressing the original $E_N$ at four times its modulus gives four lifts per class, whereas the extra pair retains only two. Neither the coefficient denominator of $F$ nor its derivative expansion alone specifies the endpoint.

**[PROVED — PAPER] If “unit classes” means strict units through the endpoint.** Denote this stronger finite set by $E_N^{\rm unit}$. At 11 the free phase-6 output after the final division must now stay a unit through rows 6 and 7, giving $1,2,3,6,7,8,10\bmod11$ by direct substitution. At 13 the free last output must be nonzero, giving 12 choices. There is no extra dyadic condition. Thus $E_N^{\rm unit}$ has $84H_N$ classes with least modulus $143Q_N$, by surjectivity and the same last-digit argument. For instance the least depth-two representative of (2) fails this stronger 11-test. Even $E_N^{\rm unit}$ need not extend at its finer precision: phase-6 residue 2 at 11 passes the endpoint test but not the next regular block. The threshold argument works for either convention; henceforth $E_N$ and $C_N$ always use (2).

## 2. Sharp one-orbit threshold and periodic cancellation

**[PROVED — PAPER] Return polynomial.** Fix a positive period $L$ of reduced numerators and *fixed* cancellations. Write $r_i=g_i a_{i+1}$, $q_i=a_i g_i$. With $U_0=X,C_0=1$ (here $C_i$ without a window argument is a coefficient denominator), iterate
$$
 U_{i+1}=U_i(U_i+r_i C_i),\qquad C_{i+1}=q_i C_i^2.
$$
The numerator stays monic, the degree doubles, and the return has degree $D=2^L$ and least common coefficient denominator $C=C_L=\prod_{i<L}q_i^{2^{L-1-i}}$. Its derivative at zero is $\prod r_i/q_i=1$. Reduction of *values* does not cancel a polynomial leading term. For $A$, $C=2^{550}11^{68}13^{17}$, not $P$.

**[PROVED — PAPER] Growth including the additive constant.** Restart above $b_*=\max(2a_0,\max_i q_i)$ (for $A$, 16). Write $x_i$ for successive row denominators, $b_m=x_{mL}$, and $R=\max r_i$. Even on the formal positive real trajectory above this cutoff every row increases because $x_i>q_i$. Summing the logarithmic recurrence gives
$$
 \lambda(b)=\log b-\frac{\log C}{D-1}
       +\sum_{i\ge0}2^{-i-1}\log(1+r_i/x_i)>0,
\quad
 0\le\lambda(b)-\log b+\frac{\log C}{D-1}\le R/b.
$$
Indeed $C^{1/(D-1)}\le\max q_i$. The tail starting at $mL$ equals $D^{-m}$ times the correction series at $b_m$, so
$$
 \log b_m=\lambda(b)D^m+\frac{\log C}{D-1}-\epsilon_m,
 \qquad 0\le\epsilon_m\le R/b_m.                              \tag{3}
$$
This is a real growth calculation; integrality of the orbit is a separate hypothesis. The numerical value of $\lambda$ is not word-only.

**[PROVED — PAPER] Counting implication.** For $A$ define
$$
 C_N(\kappa)=\#\{b\in\mathbb Z:16<b\le e^{\kappa N},\ b\bmod Q_N\in E_N\}.
$$
For another word use its cutoff and its full finite row tests. At every phase-zero restart of an infinite genuine path, *all* subsequent rows are legal, so each $b_m$ passes every depth, not just $N-m$. The forward integers are strictly increasing and uniquely determined by their start; uniqueness of a global inverse is neither needed nor generally true. For each fixed $\kappa>0$, (3) sandwiches the allowed indices between cutoffs $\log_D((\kappa N\pm O_b(1))/\lambda)$. Thus the number contributed by this tail is exactly
$$
 \frac{\log N}{\log D}+O_{b,\kappa}(1).
$$
These are distinct integers. Even if the full window exceeds the modulus, the same asymptotic number have distinct residues by restricting to a smaller fixed positive $\kappa'<\min(\kappa,\log P)$ for $A$.

**[PROVED — PAPER] Consequence and sharpness.** One fixed $\kappa>0$ with $\liminf C_N(\kappa)/\log N<1/\log256$ excludes every infinite legal $A$-tail from every phase, as does $o(\log N)$ on any unbounded subsequence. Bounded counts are strictly more than is needed as a numerical hypothesis; even a divergent positive multiple below threshold works. The additive $O(1)$ in (3) is also unnecessary: two-sided constant multiples of $D^m$ for $\log b_m$ give the same count up to $O(1)$, and an upper bound alone gives the needed lower count. The coefficient is exact **per orbit**, not a proved optimal threshold for all of $E_N$. No claim that such an orbit exists, or that it would be the only one, follows. A growing deficit from $\log_D N$ along a subsequence also suffices. A varying $\kappa_N$ changes the relevant numerator to $\log(\kappa_N N)$ when $\kappa_N N\to\infty$.

**[PROVED — PAPER] General finite modulus and scope.** For fixed rows satisfying the gap conditions, one sufficient modulus for $N$ turns is
$$
  M_0\left(\prod_{i<L}q_i\right)^N,\qquad
  M_0=\operatorname{lcm}_{i<L}(2a_i,2a_{i+1}).
$$
Indeed a difference divisible by $q_i m$ gives a difference divisible by $m$ after the row on integral branches; congruences in (1) are thereby preserved inductively. This need not be minimal. Exact classes can be defined directly by (1), removing redundant prime powers by testing fibers. The leading threshold is $1/(L\log2)$ for the chosen sampling period. If the period is a multiple of a shorter period the stated constant counts just that sampled subsequence. For $g_i>1$ do not replace (1) by universal units. Nor does periodicity of reduced labels imply periodicity before reduction.

**[EXACT COMPUTATION] Six applications.** Indices and rotations follow the authorized ceiling-42 status and survivor scan. All rows have the required gaps and coprimality. The table gives $C$ by prime factorization; nonlisted cancellations are 1.

| index | reduced word | $C$ | $D$ | threshold |
|---|---|---|---:|---|
|0|8,11,16,13,16,11,8,13|$2^{550}11^{68}13^{17}$|256|$1/(8\log2)$|
|1|19,20,29,20,19,34,25,34|$2^{165}5^{84}17^5 19^{136}29^{32}$|256|$1/(8\log2)$|
|2|16,19,32,29,26,23,34,29|$2^{682}13^8 17^2 19^{64}23^4 29^{17}$|256|$1/(8\log2)$|
|3|23,24,25,36,23,30,37,30|$2^{229}3^{101}5^{69}23^{136}37^2$|256|$1/(8\log2)$|
|4|24,35,36,37,40,27,32,37|$2^{482}3^{204}5^{72}7^{64}37^{17}$|256|$1/(8\log2)$|
|5|26,43; $g=(1,3)$|$26^2\cdot129$|4|$1/(2\log2)$|

**[PROVED — PAPER] Exact index-5 modulus.** The two rows give $y=x(x+43)/26$, $z=y(y+78)/129$. At 2 require $x=3\bmod4$; for odd $y$ the return is automatically $3\bmod4$. At 3 require $3\mid y$, equivalently $x=0,2\bmod3$; then $3\mid z$ and the condition persists. The common unreduced scale triples per turn because the gcd removed is exactly 3 on the second row. This affects $C$ and local domains, not the degree. At 43 each two-row block has simple inputs $\pm6$ since $x^2/26=-78\bmod43$, with free output. At 13 the initial input is $9\bmod13$; between successive first-row divisions the simple phase-1 inputs are $\pm2$ since $y^2/129=-43\bmod13$. The **last** $y$ must be nonzero modulo 13 for $(z,26)=1$, leaving 12 lifts. Consequently the least modulus and count for (1) are
$$
 Q^{(5)}_N=4\cdot3\cdot13^{N+1}43^N=156\cdot559^N,\qquad
 H^{(5)}_N=1\cdot2\cdot12\cdot2^{N-1}2^N=12\cdot4^N.           \tag{4}
$$
Simple lifts are onto as in §1; each final restriction is proper, proving minimality. In particular neither a $3^N$ legality cost nor omission of the last 13-digit is correct.

## 3. A simultaneous counting theorem by dispersion across the second modulus

**[PROVED — PAPER] Theorem 1 (coprime thinning).** Let $M=p^k$, $S\subset\mathbb Z/M$ have $H$ elements and normalized transform $\widehat\mu(h)=H^{-1}\sum_{x\in S}e_M(hx)$, where $e_m(t)=\exp(2\pi i t/m)$, using the residue for a local integer at a prime-power modulus. Suppose for every nonzero frequency of conductor $d=M/(h,M)$,
$$
 |\widehat\mu(h)|\le A d^{-\delta},\qquad A\ge1,\quad 0<\delta<1/2.
$$
For any interval $I$ of at most $M$ consecutive integers, any $R\ge2$ coprime to $M$, and any $T\subset\mathbb Z/R$ of size $J$, one has
$$
 \#\{x\in I:x\bmod M\in S,\ x\bmod R\in T\}
 =H\left(\frac{|I|J}{MR}
   +O_{p,\delta}\big(A\log(2M)\,M^{-\delta}\sqrt J\big)\right). \tag{5}
$$
The second sieve can itself be an arbitrary CRT product. No digit model or Fourier hypothesis on it is used. The square-root cost rather than $J$ is essential.

**[PROVED — PAPER] Proof.** Put $D(a)=H^{-1}\sum_{x\in I}1_S(x\bmod M)e_R(ax)$. Complete in $M$. A frequency $h/M=b/d$ has kernel bounded by
$$
 \left|M^{-1}\sum_{x\in I}e^{2\pi i x(a/R-b/d)}\right|
 \le\min\{1,(M\|a/R-b/d\|)^{-1}\}.
$$
For $a=0$, isolate $h=0$; summing the other kernels at conductor $d$ costs $O((d/M)\log(2M))$. Thus $D(0)=|I|/M+O(A M^{-\delta}\log(2M))$.

**[PROVED — PAPER]** For $1\le a<R$ include $d=1$ and majorize the conductor-$d$ kernels by the full $d$-grid. Their sum at $a$ is at most
$$
 O\big((d/M)\log(2M)\big)+
 \min\{1,d/(M\|da/R\|)\}.
$$
All but the nearest grid point give the harmonic term. Multiplication by $d$ permutes the nonzero residues mod $R$. With $u=Rd/M$, the sum of squares of the last term over $a$ is $\le 2\sum_{j\ge1}\min(1,u/j)^2\le6u$ by splitting at $u$ (or using $\sum j^{-2}\le2$ when $u<1$). Thus the $\ell^2$ norm of $D$ off zero is
$$
 \ll A\sqrt R\log(2M)\sum_{d\mid M}d^{-\delta}(d/M)^{1/2}
 \ll_{p,\delta} A\sqrt R\log(2M) M^{-\delta}.
$$
Here the prime-power divisors are a geometric sequence. Fourier inversion on $R$ and Cauchy–Schwarz use $\sum_{a\bmod R}|\sum_{t\in T}e_R(at)|^2=RJ$. The zero-mode error is absorbed since $J/R\le\sqrt J$. This proves (5), uniformly in the actual center. Bounding every near-resonance by the worst possible $a$ instead loses this dispersion estimate.

**[PROVED — PAPER] Optimized consequence.** Suppose $M\asymp X$ can be taken above the interval length, $H\ll M^\alpha$, $A\ll(\log(2M))^c$, and one can impose an auxiliary sieve at $R\asymp X^\rho$ with $J\ll R^\beta$, $0\le\beta<1$. Balancing the two terms gives
$$
 \rho=\frac{\delta}{1-\beta/2},\qquad
 \gamma_{\rm mix}=\alpha-\delta\frac{1-\beta}{1-\beta/2},
 \qquad \#\ll X^{\gamma_{\rm mix}}\log^{c+1}(2X).              \tag{6}
$$
The usual single-tree transfer, taking $M\asymp X^{1/(1-\delta)}$, gives $\gamma_{\rm solo}=(\alpha-\delta)/(1-\delta)$. The mixed exponent is strictly better exactly when $(1-\beta)/(1-\beta/2)>(1-\alpha)/(1-\delta)$, equivalently $\beta<2(\alpha-\delta)/(1+\alpha-2\delta)$ for $0<\delta<\alpha<1$. This is not a universal strict comparison to *every* possible single-prime bound. It is a criterion for an additional saving from an independent prime with a given input estimate.

**[PROVED — PAPER] Application to $A$.** Use the proved two-digit 13 estimate of track-B §4.2, without changing the moment or optimizing any one-prime exponent. In that estimate $M=13^k$, $H=2^k$ for the first $k$ four-row blocks, $A\ll(k+1)^{1/66}$, and
$$
 \alpha=\log_{13}2,\quad
 B=\frac{13^2}{16^{33}}\!\!\sum_{\substack{|i|,|j|\le33\\13i+2j\equiv0\ (169)}}
 {66\choose33+i}{66\choose33+j},
 \qquad \delta=\frac{\log(4/B)}{396\log13}.
$$
The input applies to all conductors by truncation of the uniform binary tree. For clarity, its ingredients are reflection of each pair, nonzero relative slope digits $7,11$ at the two types, slope collision $O((m+1)2^{-m})$ and the paired moment $B^{m/2}$ up to a bounded edge cost. These give $|\widehat\mu|^{66}\ll(m+1)(B/4)^{m/2}$ at $k=3m+O(1)$. The input is a paper result, not a numerical inference.

**[PROVED — PAPER]** Take $X=e^{\kappa N}$, $0<\kappa\le2\log13$, $k=\lceil\log_{13}X\rceil\le2N$. At 2 truncate to $j$ complete legal turns with $R=2^{10j+2}\asymp X^\rho$; (2) gives $J=16^j/2\asymp R^{2/5}$. Such $1\le j\le N$ exist for large $N$ by (6). Dropping the 11-test is an upper bound. Consequently
$$
 C_N(\kappa)\ll X^{\alpha-3\delta/4}\log^{1+1/66}(2X).          \tag{7}
$$
This is a joint restriction on representatives, not multiplication of three densities. It also applies to translated intervals at these scales. For larger $\kappa$ the available depths must be checked separately.

**[EXACT COMPUTATION]** Rational log enclosures give
$\alpha-3\delta/4<269586/10^6<269602/10^6<(\alpha-\delta)/(1-\delta)$.
The minimum of the three unit dimensions is $\alpha$ (the others are $2/5$ and $\log_{11}\sqrt8$). The strict comparison uses exactly the same $B$ on both sides.

**[PROVED — PAPER] Limit of this transfer.** With only this input and the $J^{1/2}$ cost, the optimized right side remains a positive power of $X$. Even square-root Fourier decay $\delta=\alpha/2$ would leave at least $\alpha/2$ in (6). This limitation of the estimate is not a lower bound on the actual count.

## 4. Uniform nonstationary extension of T-B1

**[PROVED — PAPER] Theorem 2 (arbitrary schedules).** Fix a prime $p$ and a finite alphabet of types. Each type consists of a polynomial $f\in\mathbb Q_p[X]$ and $s\ge2$ selected inverse branches on $\mathbb Z_p$,
$$
 b_i(x)=c_i+p^e J_i(x),\qquad f(b_i(x))=x,\quad e\ge1,
$$
with disjoint image balls. Here $c_i\in\mathbb Z_p$, and $J_i$ is an integral restricted series (coefficients tend to zero) whose reduction as a polynomial is affine of unit slope. The integer $e$ is common **within** a type; $e,s,f$ may change arbitrarily between levels. No simple-root hypothesis on unselected branches, jet separation, stationarity, or separation of siblings modulo $p$ is required. A schedule is fixed independently of the random letters; choose branches uniformly and independently at each level, composed outermost first. Let $\mu$ be the law of the limiting point. There are $C,\delta_0>0$ depending only on the alphabet such that for every schedule and every $p\nmid h$,
$$
 \left|\int e_{p^n}(hx)\,d\mu(x)\right|\le C p^{-\delta_0 n}.  \tag{8}
$$
At a complete boundary of precision $k=\sum e_i$ the projection is uniform on $\prod s_i$ classes, and the same bound holds at every smaller conductor. If $\prod s_i\ll p^{\alpha k}$ at these boundaries with $\alpha<1$, this gives a strict interval saving by the solo transfer (take $0<\delta<\min(\delta_0,\alpha,1/2)$), and (5) applies as well. The finite-depth assertion only needs the schedule through the measured precision.

**[PROVED — PAPER] What changes from T-B1.** A repeated fixed branch and its fixed-point linearizer are not available for an arbitrary schedule. We use *all normalized past histories*, their entire inverses, and a finite bound on affine symmetries. In particular the two separating words need not be siblings. The remainder of the proof supplies the uniformity needed for this replacement.

### 4.1 Compact histories and entire inverse functions

**[PROVED — PAPER]** Use the coefficient sup norm on restricted series over $\mathbb Q_p$. Substitution of an integral series has norm at most one as an operator; differentiation and forming divided differences do not increase the norm, by the monomial formulas. An integral series reducing to an affine unit has an inverse of the same kind by solving for its linear term by contracting substitution. It preserves distances. A word $J$ of precision $t$ is a constant plus $p^t$ times such an isometry by composition. Put
$$
 H_J(x)=\frac{J(x)-J(0)}{J'(0)},\qquad \Lambda_J=J'/p^t .
$$
Then $H_J$ reduces to $x$, $\Lambda_J$ is a unit series with constant reduction, and for **any** older outer history $B$,
$$
 \|H_{B\circ J}-H_J\|\le p^{-t}.                              \tag{9}
$$
Indeed expand the normalized isometry of $B$ at $J(0)$; after division by the linear term the nonlinear terms contain at least one additional factor $p^t$. These statements include the empty word.

**[PROVED — PAPER]** The family of histories has compact closure: in an unbounded-length sequence pass diagonally to common innermost suffixes, then use (9). Every limit $H$ has an inverse $L$ on the unit disk which extends to an **entire** series. For a finite word, the inverse is just the forward polynomial with an affine change of input. For an infinite past, fix its inner suffix $J$ of precision $t$ and take a limit $K$ of the older normalized histories. Then
$$
 H(x)=\frac{K(J(x))-K(J(0))}{K'(J(0))J'(0)}.
$$
Writing $P_J$ for the polynomial undoing $J$, extend $L$ to $|z|_p\le p^t$ by
$$
 P_J\!\left(K^{-1}\!\left(K(J(0))+K'(J(0))J'(0)z\right)\right).
$$
The argument of $K^{-1}$ has norm at most one there. These power series agree on the unit disk and hence have identical Taylor coefficients; $t$ is unbounded. No global analytic continuation of an inverse branch itself is assumed.

### 4.2 A uniform separating slot

**[PROVED — PAPER]** For a nonconstant entire series $G$ over $\mathbb Q_p$, the group of affine symmetries $G(A+Bz)=G(z)$, $B\ne0$, has order at most $w_p=p-1$ for odd $p$ and $w_2=2$. A nonzero translation period would give periods tending to zero by multiplication by $p^j$, forcing $G'=0$. Hence the slope homomorphism is injective. For $B\ne1$ expand about the fixed point: some nonconstant term forces $B$ to be a root of unity. Reduction injects roots of unity into $\mathbb F_p^\times$ for odd $p$, or into $(\mathbb Z/4)^\times$ at 2: on $1+p\mathbb Z_p$ (respectively $1+4\mathbb Z_2$) binomial expansion gives $v_p(u^n-1)=v_p(u-1)+v_p(n)$ for $u\ne1$. This proves the bound.

**[PROVED — PAPER]** Choose $k$ with $2^k>w_p$. Fix any history limit $H$ and any next $k$ types, with common forward polynomial composition $P_0$ undoing their words $W$. Among the $W$ some two, $W_1,W_2$, have nonconstant ratio
$$
 R(x)=(H\circ W_1)'(x)/(H\circ W_2)'(x).
$$
Otherwise all $H\circ W$ are affine functions of one of them by characteristic zero. The corresponding affine maps are distinct by disjointness, and are symmetries of $P_0\circ L$: on the reference image ball this follows by undoing the words, and then everywhere by the entire series identity principle. This contradicts the bound. Dividing the derivatives by their common $p$-power before inversion makes $R$ an integral unit series.

**[PROVED — PAPER]** For any continuation schedule its attractor is infinite by disjointness. The nonzero restricted series $R'$ cannot vanish on all of it: an infinite subset of $\mathbb Z_p$ has an accumulation point and a first nonzero Taylor term isolates a zero. Choose a finite continuation $T$ whose image is so small that the divided difference of $R$ on it has a constant finite valuation $b$. This condition is open in the history norm and in the schedule (only finitely many types have been specified). Indeed the divided difference extends across the diagonal; norm errors $<p^{-b}$ preserve its valuation. Compactness of histories and of the finite-alphabet schedule space gives uniform upper bounds on $b$ and $|T|$. Pad $T$ by arbitrary further letters to a common length.

**[PROVED — PAPER]** Install a fixed guard of $D$ letters before the $k$-word choice, choosing any one permitted guard for those types. Use its normalized history as $H$ above, and take $D$ larger than the uniform bound on $b$. By (9) even *different* older histories change the two normalized derivatives by errors strictly below $p^{-b}$, after division by the common precision of the $W$'s. The omitted normalization constants are units in the ratio of the $\Lambda$'s. Thus a slot with this guard, choice $W_1$ or $W_2$, and fixed $T$ has the following property. If two histories differ at that choice and agree on the full following suffix of precision $\ell$ including $T$, their normalized derivative ratio $\mathcal R$ satisfies
$$
 v_p(\mathcal R(y)-\mathcal R(z))=b+\ell+v_p(y-z),\qquad y\ne z. \tag{10}
$$
The suffix derivative cancels and the suffix scales distances by $p^{-\ell}$. Reversing the two histories takes the reciprocal and preserves the valuation. The selected words depend on the schedule and the designated guard, not on the random older histories.

### 4.3 From separation to decay

**[PROVED — PAPER]** Let $E=\max e_i$ in the alphabet. Truncate at the first complete precision $n'\ge n$, $n'-n<E$, representing the character at modulus $p^{n'}$ by multiplying $h$ by $p^{n'-n}$. Split into consecutive independent parts $U,V,W$ of precisions $u,v,w=n'/3+O(E)$ each, with $v\ge w$ (take a suffix just below one third and a middle part just reaching its precision). Bounded small $n$ are harmless. For fixed $V$ let $\nu_V$ be the law modulo $p^w$ of $c=\Lambda_U(V(0))\Lambda_V(0)$. Then for some $\sigma<1$,
$$
 \mathbb E_V\sum_c\nu_V(c)^2\ll\sigma^w.                       \tag{11}
$$

**[PROVED — PAPER]** Fit $\gg w$ disjoint complete slots in the last at most $w/2$ digits of $U$. Reveal whether each is one of its two designated words; reveal all letters except the binary choices in successful slots. The slots have independent success probabilities bounded below by a fixed positive constant, and a hidden choice is fair. By convexity the squared norm of the mixture is bounded by the mean conditional squared norm. Within one reveal the chance of identical independent histories is $2^{-\#\mathrm{successes}}$, exponentially small on averaging. Otherwise use their last differing slot. By (10), collision forces all eligible $V(0)$ into one ball of depth at least $w/2-O(1)$. Every ball of depth $a\le v$ has mass at most $2^{-\lfloor a/E\rfloor}$ because its complete prefixes are fixed. This proves (11); the reveals were independent of $V$.

**[PROVED — PAPER]** Taylor expansion gives, modulo $p^{n'}$,
$$
 U(V(W(0)))=U(V(0))+p^{u+v} cY,\qquad
 Y=\frac{V(W(0))-V(0)}{p^v\Lambda_V(0)} .
$$
The error has valuation at least $u+2v$. For fixed $V$, $Y$ is an isometric image of the suffix tree. Its law $\eta_V$ satisfies for integers $r\ge1$
$$
 \sum_{a\bmod p^w}|\widehat\eta_V(a)|^{2r}\le
 p^E(1+(p^{2E}-1)\theta^{2r})^w,\qquad 0\le\theta<1.           \tag{12}
$$

**[PROVED — PAPER] Delayed splits.** To justify (12) even when siblings agree modulo $p$, put $d_i=\min_{j\ne k}v_p(c_{ij}-c_{ik})<e_i$ in suffix level $i$, and $d_{\rm end+1}=0$. Skip the first $d_1$ fixed digits. Use successive digit widths $e_i-d_i+d_{i+1}$. At the beginning of each such digit all preceding choices are recovered, and the next $d_i$ digits of $p$-adic precision relative to the old boundary were common. Its end determines the current choice and includes only fixed digits of the next level. These assertions follow by exact distance scaling of prefixes and the isometry defining $Y$. Thus conditional on previous digits there are uniform distinct digit values, at least two differing by a unit. The width is between 1 and $2E$. All nontrivial characters on these finitely many digit laws have modulus at most some $\theta<1$. Orthogonality identifies the left side with $p^w$ times the probability that two sums of $r$ independent samples match. Given all lower digits, carries are fixed; inversion gives match probability at most $(1+(p^{2E}-1)\theta^{2r})/p^{\rm width}$ per digit. Multiplication proves (12).

**[PROVED — PAPER]** Average first in $W$, use Jensen to power $r$, then Cauchy–Schwarz in $(V,c)$. The $2r$-th power of the original transform is at most the product of (11) and (12) times $p^E$, since the frequency multiplier has multiplicity at most $p^{n'-n}$. Take $r$ large enough that $\sigma(1+(p^{2E}-1)\theta^{2r})<1$. This gives (8). Completing an interval as for $D(0)$ above yields $H(|I|/M+O(M^{-\delta}\log(2M)))$ at a complete boundary, proving the stated transfer. This proof uses the collision/moment architecture of track-B §4.1 but replaces repeated-letter linearization and the original sibling restriction.

## 5. Fourier rigidity of nonlinear orbit graphs

**[PROVED — PAPER] Theorem 3 (resonant pairs and chains).** In Theorem 2 let $X_i$ be the random point after $i$ forward maps along the selected branches. For a polynomial return system this includes $(x,f^m(x))$; a return can also consist of several different types. Fix any endpoint $m$. Index observations **backwards**: $t_j$ is the total precision of the last $j$ maps, $t_0=0$. Give $X_{m-j}$ a character of conductor $p^{n_j}$ with unit numerator $h_j$, or the trivial character with $n_j=0,h_j=0$. Set
$$
 R=\max_j(n_j-t_j)>0,\qquad a_j=h_j p^{R+t_j-n_j}.
$$
For any fixed $K$, if some $j\le K$ has $v_p(a_j)\le K$, then, uniformly in the schedule, $m$, and all the frequencies,
$$
 \left|\mathbb E\prod_{j=0}^m e_{p^{n_j}}(h_j X_{m-j})\right|
 \ll_K p^{-\epsilon_K R},\qquad \epsilon_K>0.                 \tag{13}
$$
For a **pair** consisting of the two endpoints the conclusion holds *without* the $K$ condition, with constants independent of the gap. In particular the resonant case $n_m-t_m=n_0$ is included: the two normalized linear terms can cancel. If $R\le0$ the trivial bound is intended. No independence of the two coordinates is asserted.

**[PROVED — PAPER] Proof, reduction to analytic phases.** Condition on the specific first $m$ letters; $y=X_m$ has the independent continuation law. Let $J_j=b_j\circ\cdots\circ b_1$ undo the last $j$ maps, numbered in reverse time here, $J_0(y)=y$. Up to a constant character the phase modulo $p^R$ is
$$
 \Phi(y)=\sum_{j=0}^m a_j\frac{J_j(y)-J_j(0)}{p^{t_j}}.         \tag{14}
$$
Each summand without $a_j$ is a unit multiple of a normalized history. All such sums have compact closure in the integral restricted-series algebra: modulo $p^l$ the histories form a finite set by §4.1, and their additive span over $\mathbb Z/p^l$ is finite. This proves total boundedness for every $l$, and the algebra is complete. The coefficient norm is at most one.

**[PROVED — PAPER] The non-flattening step.** No limit of (14) under the $K$ hypothesis is constant. Otherwise the limit is zero since the phases vanish at zero. Pad by zero coefficients and arbitrary older maps if necessary. Pass to a subsequence with each finite reverse history fixed eventually and coefficients tending coordinatewise to $a_j^*$. Some finite $a_j^*$ is nonzero. Write $q_i=p^{t_i-t_{i-1}}$ in this paragraph and $f_i$ for the forward map undoing $b_i$. Define polynomials
$$
 P_0(z)=a_0^* z,\qquad P_i(z)=q_i P_{i-1}(f_i(z))+a_i^*z .
$$
For each fixed $i$, multiply (14) by $p^{t_i}$ and substitute $z=J_i(y)$ as the new variable on its image ball. The terms $j\le i$ give $P_i(z)$ in the limit, up to constants. Terms $j>i$ have exactly the form of an older sum (14) in $z$, up to constants. By compactness pass to a limit for that tail. Hence $P_i$ plus an integral restricted series is constant on the image ball, therefore on the unit disk by the power series identity principle. In particular all nonconstant coefficients of **every** $P_i$ have norm at most one. This argument uses equality on a ball before extending it, not an estimate extrapolated off a small ball.

**[PROVED — PAPER]** For any type $f$ put $r=\|f\|$. Its derivative at a branch point has norm $p^e$, so $r\ge p^e$. The reduction after dividing by a coefficient of norm $r$ has degree at least two: a constant nonzero reduction has no integral zero, and a linear unit reduction is injective, whereas $f$ has at least two distinct integral zeros $b_i(0)$. For any nonconstant polynomial $P=\sum c_l z^l$, the norm of the coefficients of degrees at least two of $P(f)$ is exactly $\max_{l\ge1}|c_l|_p r^l$. To see equality, omit $c_0$, normalize by that maximum and reduce; the highest maximizing power of the nonconstant reduction of $f$ has unique highest degree, at least two. Thus after the first nonzero $a_j^*$ the next strip creates a nonzero degree-$\ge2$ part, and every subsequent strip increases its norm by at least $r^2/p^e\ge p$. The linear addition cannot remove it. This contradicts the uniform bound just obtained.

**[PROVED — PAPER]** For pairs, if the terminal coefficient $a_0$ is a unit, use the preceding argument with $K=0$. Otherwise the older coefficient is a unit, and its normalized inverse history in (14) reduces to an affine unit; adding $a_0y$ preserves this property. This yields a compact family with no constant limit also in this case. The case of a single observation at the endpoint is immediate from (8).

**[PROVED — PAPER] Uniform oscillation lemma.** For a compact family of integral restricted phases with no constant member, the continuation measures satisfy
$$
 \mu\{y:v_p(\Phi'(y))\ge l\}\ll p^{-\eta l}
$$
uniformly for some $\eta>0$. At any phase and center, the Taylor expansion of $\Phi'$ has a nonzero coefficient of some order $d\ge0$. On a small ball and a neighborhood in the family, the order-$d$ divided difference has a fixed finite valuation $c$ for all nodes there, including coincidences: this follows from the monomial formula (at coincident nodes it is the Taylor coefficient). Take a finite cover of the product of the compact family and $\mathbb Z_p$. For $d=0$ large $l$ are impossible there. For $d>0$ the sublevel set in that ball occupies at most $d$ balls of depth $a=\lfloor(l-c-1)/d\rfloor$ for large $l$. Otherwise choose $d+1$ distinct nodes separated modulo $p^a$; each summand of the interpolation formula for the divided difference has valuation at least $l-d(a-1)>c$. This contradicts $c$. The prefix mass bound in §4.3 gives the assertion.

**[PROVED — PAPER]** Condition now on a continuation prefix of precision $s=\lceil R/2\rceil+O(E)$ just reaching $R/2$. Its map is $z+p^s U(y')$, with $U$ an integral isometry. Here $U$ need not be affine to high precision. The following uniform version of (8) is what allows us to keep this distortion.

**[PROVED — PAPER] Uniform isometric output version of (8).** The proof of (8) works for the image of the entire tree by **any** integral affine-reduction isometry $U$, with the same alphabet-dependent constants. In §4.3 replace the outer word by $U$ composed with it. At each separating slot the normalized outer histories after adjoining $U$ are still within the bound (9) of the designated finite guard: (9) used only the integral isometry property of the normalized outer map. The selected pair, continuation, and collision bound are unchanged; the Taylor remainder, derivative units, and digit moment are unchanged as estimates. This proves the asserted uniformity without requiring an entire inverse for the extra map. Entire inverses were used to *select* slots for the polynomial alphabet alone.

**[PROVED — PAPER]** Returning to the prefix of precision $s$, modulo $p^R$ the phase is $\Phi(z)+p^s\Phi'(z)U(y')$. Prefixes with $v_p(\Phi'(z))\ge\lfloor R/4\rfloor$ have exponentially small total mass by the lemma, since $\Phi'$ is 1-Lipschitz and $s\ge R/2$. Otherwise the residual conductor exponent is at least $R/4-O(E)$; apply the isometric output version of (8). Averaging over the two conditionings proves (13).

**[PROVED — PAPER] Polynomial tests on a fixed graph.** The oscillation argument also proves (8), with possibly smaller exponent, for any integral polynomial phase of bounded degree with a unit nonconstant coefficient: after deleting its constant, these polynomials form a compact family with no constant limit. In particular for a fixed time pattern and polynomial observable $G$ of the graph, substitute the forward polynomials first. If the result $g(x)$ is nonconstant, put $v=\min_{i>0}v_p([x^i]g)$. Subtract $g(0)$ and divide by $p^v$; for an integral-valued test on the support the original character at depth $n>v$ is, up to a constant phase, the normalized one at depth $n-v$ (equivalently use the additive character on $\mathbb Q_p$ trivial on $\mathbb Z_p$). This gives power decay depending on the substituted degree. A graph relation that becomes constant gives no such decay. Unlike this fixed-degree argument, (13) for pairs is uniform in the time gap.

**[PROVED — PAPER] A counting form.** For $l\ge1$ look at the graph coordinates modulo $p^{t_m+l}$ for $X_0$ and $p^l$ for $X_m$. On the first coordinate the depth-$t_m+l$ cylinder law is used (truncate at the next complete boundary if needed). For any two cyclic intervals $I,J$ at these moduli the probability of the box is
$$
 \frac{|I|}{p^{t_m+l}}\frac{|J|}{p^l}
       +O\big((1+t_m+l)^2 p^{-c l}\big)                       \tag{15}
$$
for an alphabet-dependent $c>0$. Indeed if $R\ge l/2$ use (13) for pairs and the $O(1+t_m+l)$ and $O(1+l)$ normalized interval Fourier $\ell^1$ norms. Otherwise both frequency indices are multiples of $p^{\lfloor l/2\rfloor}$, by the definition of $R$. Off the zero pair at least one index is nonzero, and summing its geometric-series bound $O(1/|h|)$ over those multiples saves $p^{-\lfloor l/2\rfloor}$. At a complete boundary multiply (15) by the number of starting classes to count them. This controls linked boxes with both coordinates shorter than their moduli, but gives no relative estimate at exponentially tiny volume below its error.

### 5.1 Coverage

**[EXACT COMPUTATION]** At a selected odd prime the following table gives the simple input residues for blocks through the next division by $p$, computed by multiplying the actual forward derivatives of $p$ times the block. “Initial” means a single transient block; the other starts repeat. These are necessary covers, with unrestricted last block output, not complete global legality tests.

| index | $p$ | start phase : roots |
|---|---:|---|
|0|13|0 : 4,11; 4 : 6,9|
|1|29|initial 0 : 11,12,26,27; 3 : 14,25|
|2|29|0 : 14,25; 4 : 9,26|
|3|37|initial 0 : 3,10,16,23,27,34; 7 : 1,3,11,13,19,21,25,26,30,32|
|4|37|0 : 17,22; 4 : 4,6,13,34|
|5|43|0 : 6,37|

**[PROVED — PAPER]** For index 2 the extra critical candidate 5 mod 29 always produces 14 at phase 4, impossible in the next block of that same turn. All other entries lift by the simple-block argument in §1. These selected blocks satisfy Theorems 2–3; for indices 1 and 3 the repeating block boundary is not phase zero, so use the indicated initial block for counting starts and align graph observations to the repeating boundary. At index 5 the displayed block includes $g=3$; the 3-adic ideal is not a simple 43-tree. For index 0 the analogous 11 schedules and normalized dyadic pairs also satisfy Theorem 2, with the initial dyadic isometry handled as above. The coupled strict comparison (7) is asserted for index 0, not for all six.

**[CONDITIONAL]** For an arbitrary period the threshold needs only (1)–(3). The analytic theorems apply if one can select and group regular expanding blocks from a finite alphabet with full inverse balls, at least two choices, and the stated uniform scales. A single forced digit per bounded group can be absorbed into a branching group if the composition has this form. Critical or neutral branches with arbitrarily long residence, nonuniform depths within a level, and state-dependent pruning are not automatically covered. A uniform result over unbounded periods would additionally require quantitative control of these data, the guard lengths, the entropy and the available depths. Support by several primes alone supplies none of this.

## 6. An absolute-value obstruction on the actual short band

**[PROVED — PAPER] Signed target.** Write $Q=Q_N,H=H_N$, $\mu=H^{-1}1_{E_N}$ as a probability on the cyclic group, and $I=\{17,\ldots,\lfloor e^{\kappa N}\rfloor\}$ with $X=|I|$. For the short scales below $X<Q$. With $D_I(h)=\sum_{x\in I}e_Q(hx)$,
$$
 C_N(\kappa)=HX/Q+
 \frac H Q\sum_{h\ne0}\widehat\mu(h)\overline{D_I(h)}.          \tag{16}
$$
The mean over translations is $HX/Q=X/(16\cdot40898^N)$; this is not the value at the required center. In writing $e^{\kappa N}$ as a power of $Q$, the exact factor is $(Q/4)^{\kappa/\log P}$. No independence heuristic is needed.

**[PROVED — PAPER] Baseline Parseval obstruction.** Locally the projections one digit earlier are uniform on $H'_p$ elements. Subtracting the imprimitive energy from the full energy gives $m_p/H_p-(m_p/p)/H'_p$ on primitive frequencies. Since $H_p/H'_p=1,2,2$ respectively, CRT gives a primitive coefficient of size $\gg H^{-1/2}$. This is the limitation from `INTERSECTION.md` §3.3. It does **not** locate that coefficient in the useful band. The next result uses a fourth moment and does not assume uniform Fourier decay.

**[PROVED — PAPER] Theorem 4 (short-band cost).** Fix $0<\kappa<9\log(4/3)$. Let $B=\lfloor Q/(4X)\rfloor$, $u=\lfloor N/32\rfloor$, and $\mathcal B$ consist of $0<|h|<B$ for which the local conductor at **each** prime exceeds the corresponding modulus $m_p(u)$ of (2). For sufficiently large $N$,
$$
 \mathcal A_N:=\frac H Q\sum_{h\in\mathcal B}
       |\widehat\mu(h)D_I(h)|
 \ \ge\ \frac1{128}\left(\frac{(4/3)^{9N-2}}{X}\right)^{1/2}.  \tag{17}
$$
In particular the sum of actual magnitudes is exponential even after discarding all small-local-conductor frequencies. The same bound holds at every center. This does not require every frequency in $\mathcal B$ to be primitive.

**[PROVED — PAPER] Proof, collision energy.** The local digit laws have conditional two-sum match probabilities at most $6/16$ for each binary split and $36/256$ for a four-way split. Indeed for a uniform digit set $D$ of size $s$ modulo its block modulus, the fourth Fourier moment divided by that modulus equals
$$
 s^{-4}\#\{a+b=c+d:\ a,b,c,d\in D\},
$$
with equality of residues. Translates and unit dilates have the same moment. Given the lower digits of four independent samples, offsets and carries are fixed and the four next digit sets can differ; Fourier inversion and Hölder use the *geometric mean* of their moment bounds. The binary sets have unit difference at modulus $4,8,11$ or $13$, giving six ordered matches. At phase 6 mod 11 the four-way set is an affine unit image of $\{1,3,6,8\}$, with 36 matches. Affine reduction of the normalized prefix gives this assertion; the initial four fixed bits cost no probability factor. Binary splits number $(4N-1)+(N+1)+2N=7N$, four-way splits $N-1$. As $6/16=(3/4)/2$ and $36/256=(3/4)^2/4$, orthogonality and CRT give
$$
 \sum_{h\bmod Q}|\widehat\mu(h)|^4
 \le \frac Q H (3/4)^{9N-2}.                                  \tag{18}
$$

**[PROVED — PAPER] Proof, locating the energy.** The Fejér kernel $\sum_{|h|<B}(1-|h|/B)e_Q(hz)=B^{-1}|\sum_{t=0}^{B-1}e_Q(tz)|^2$ is nonnegative and equals $B$ at zero. Keeping just the diagonal pairs in its expectation under $\mu\times\mu$ gives band second moment at least $B/H$. The full unweighted energy on frequencies with conductor at $p$ at most $m_p(u)$ (meaning a divisor of that power) is exactly
$$
 \frac Q H\,\frac{m_p(u)/H_p(u)}{m_p(N)/H_p(N)}
 =\frac Q H\, r_p^{\,N-u},\qquad
 (r_2,r_{11},r_{13})=(1/64,8/121,4/169).
$$
This uses the uniform projections from (2) and unrestricted energy at the other primes. Since $(121/8)^{31}>(4/3)^{288}$, the sum of these three losses is $o(B/H)$ throughout the claimed range. The zero mode is among the discarded modes. Thus $\sum_{\mathcal B}|\widehat\mu|^2\ge B/(2H)$ eventually.

**[PROVED — PAPER] Proof, interpolation.** On this band $|D_I(h)|\ge X/2$ by centering the $X$ consecutive phases on an arc of length at most $\pi/2$. Hölder gives $\sum|z|\ge(\sum|z|^2)^{3/2}/(\sum|z|^4)^{1/2}$. Use (18), the band second moment and $B\ge Q/(8X)$:
$$
 \mathcal A_N\ge
 \frac{HX}{2Q}\frac{(B/(2H))^{3/2}}{((Q/H)(3/4)^{9N-2})^{1/2}},
$$
which is (17). The general mechanism is independent of these digits: for a uniform set of size $H$ with fourth moment $\le (Q/H)\omega$, the same argument gives $1/(128\sqrt{X\omega})$ wherever the discarded second moment is $\le B/(2H)$.

**[PROVED — PAPER] A complementary obstruction from decay alone.** For any modulus and uniform law as above, suppose $|\widehat\mu(h)|\le A\,\operatorname{cond}(h)^{-\delta}$ for $h\ne0$. There are at most $\tau(Q)D$ characters of conductor $\le D$, where $\tau(Q)$ counts divisors. Set $D=B/(2H\tau(Q))\ge1$. Removing those characters costs at most $B/(2H)$ in the second moment. On the remainder $|z|\ge |z|^2 D^\delta/A$ for $z=\widehat\mu(h)$, hence the absolute contribution of the short band is at least $D^\delta/(32A)$. By CRT the three local estimates (8) for $A$ give this decay with an alphabet-dependent implied constant and a common positive $\delta$ (the four fixed dyadic digits cost a constant). Thus for every fixed $0<\kappa<\log40898$ there is an exponential absolute cost on the full short band; (17) gives an explicit stronger localization for small $\kappa$. Here the use of $A$ as a Fourier constant does not denote the word.

**[PROVED — PAPER] What the obstruction rules out.** In the small-$\kappa$ range the mean in (16) tends to zero. A sub-logarithmic bound would require the *signed* nonzero-mode sum after multiplication by $H/Q$ to be $o(\log N)$ along the specified subsequence. Replacing those terms individually by absolute values cannot establish it, even with their exact magnitudes in the central band. This includes a proof that first factors into local transforms and then discards all phases. Neither (17) nor Parseval precludes cancellation between the band and its complement, sign-sensitive majorants, a different truncation as in (5), or an arithmetic exclusion of the diagonal.

## 7. Orbit overlap, the archimedean cutoff, and the remaining gap

**[PROVED — PAPER] Theorem 5 (overlap identity).** For any prescribed periodic row system of §2 above its restart cutoff, let $L_N(x)$ denote passing $N$ complete turns of (1). For $m\ge0$,
$$
 \{x:L_N(F^j(x))\ \text{for }0\le j\le m\}
 =\{x:L_{N+m}(x)\}.                                           \tag{19}
$$
Require integer inputs to every test, using the word's own return map. The windows cover exactly the rows of the longer test; conversely the longer path is completely determined by its first state. The size and freshness conditions persist. For the unrestricted local tree with a specified branch domain the analogous identity follows by the same concatenation, not by assuming global integrality. In particular a pair constraint on the graph of a forward-invariant set is not two independent membership events.

**[PROVED — PAPER]** For $A$, under uniform input modulo $Q_{N+m}$ the conditional probability of these $m$ extra windows given $E_N$ is **exactly** $40898^{-m}$ by (2), not $(40898^{-N}/16)^m$. This is a finite CRT statement, not a conditional density assertion in a short interval. At infinite depth graph membership adds nothing to $x\in\prod E_p$. In particular, applying an independent product estimate to a graph could predict a spurious exponential saving.

**[PROVED — PAPER]** Let $Z_{N,m}(\kappa)$ count those starts for which all $m+1$ linked integers also lie in $(16,e^{\kappa N}]$. Since the trajectory is increasing, only the last upper cutoff matters. The real polynomial $F^m$ is increasing on the positive axis. With $V_m$ its positive inverse,
$$
 Z_{N,m}(\kappa)
 =\#\{16<x\le V_m(e^{\kappa N}):x\in\mathbb Z,\ L_{N+m}(x)\},
 \qquad
 \log V_m(e^{\kappa N})=\kappa N/256^m+O_A(1)                 \tag{20}
$$
whenever the real cutoff is at least 16. Indeed $\log T_i(x)-2\log x$ is bounded uniformly along these real trajectories, and the divided geometric sum is bounded independently of $m$. The identical proof works with the other $D$ and cutoffs. Thus a fixed extra number of links changes the real exponent of the window but not the one-orbit leading coefficient. At $m=\lfloor\log_D N\rfloor+O(1)$ the possible starts lie in a bounded set; if the cutoff falls below the required lower endpoint there are none. This is not a uniform bound for $m=0$.

**[PROVED — PAPER]** More precisely, along any sequence with $N/D^m\to\infty$, the contribution of one infinite tail to the linked count is
$$
 \log_D N-m+O_{b,\kappa}(1)
$$
by applying (3) at index $j+m$. A strict deficit when normalized by $\log_D N-m$ would suffice even with a slowly diverging number of eligible starts. Formula (20) explains why that alternative still requires resolving a moving *shorter* interval, not just adding independent coordinates.

**[OPEN]** The unresolved step is to beat the signed threshold at the diagonal, or otherwise exclude the exceptional positive integer. The coupled improvement (7), graph decay (13), and absolute lower bound (17) are compatible with one sparse surviving orbit. Finite survival, local lifting and terminal examples do not address that step. Even exclusion of the six specified words would not by itself settle arbitrary nonperiodic or unbounded paths.

## 8. Reproduction and evidence boundaries

Run from the lab root:

```sh
python3 -B theory-exploration/round2/r2-B/verify_r2_b.py
```

**[EXACT COMPUTATION]** The self-contained verifier uses only integer arithmetic and `fractions.Fraction`, assertions enabled. It reads no project files and performs no network or bytecode writes. It constructs the coefficient arrays; checks independent evaluations, exact least-unused greedy replays and gcds on all six words; encloses the formal real $\lambda$ using (3) at two successive scales; and checks rational logarithm comparisons via the positive atanh series with a geometric tail. The sample seeds certify one turn each, not an infinite path. For index 5 it separately replays **every** class in (4) at depths 1–3 on a sufficiently large lift.

**[EXACT COMPUTATION]** At $N=1,2,3$ the local size triples in (2) are $(8,4,4),(128,32,16),(2048,256,64)$; the CRT sizes are $128,65536,33554432$. The first two full CRT lists have minima $121229$ and $24292165005$. The first returns to $5\bmod16$, not $13\bmod16$. At depth 3 only the local lists and CRT product are needed. The script tests last-digit minimality, strict endpoint lifts, one-more-pair fibers, uniform projections and sampled linked returns. For (4) it obtains $48,192,768$ classes.

**[EXACT COMPUTATION]** The additional checks enumerate regular and exceptional block residues, sample a nonstationary 3-adic alphabet with delayed splits, compare guarded normalized slopes, test weighted graph phases and growth of stripped polynomial norms, check finite secondary dispersion by Parseval, evaluate the 13 moment, compute additive fourth energies, and check the high-conductor loss and interpolation budgets at $N=64,128$ using $X=10^N$. The primitive mean squares for the resonant mixed-schedule graph tests at gaps $1,3,5$ are $1/32,37/4096,141/65536$ by finite orthogonality. At modulus 169 the script checks the actual signed inversion for $I=\{17,18\}$, the Fejér lower bound and the retained primitive second moment using rational intervals for cosine (Machin's identity, alternating arctangent bounds and a Taylor remainder). No complex floating-point character evaluation is used. These are finite checks of the identities and inequalities, not machine proofs of the analytic theorems.

**Sources and scope.** Authorized lab readings: `theory-exploration/track-B/report.md` §§2,4,5 and `theory-exploration/redteam-audit/report.md` §§2.2,4. Within the read-only odd archive: `docs/THEORY_REPORT.md` §§1,6,8 for the domain conventions, endpoint table and earlier one-prime signed criterion; `docs/R2_ADELIC.md` §1 for the raw/unit distinction; `updates/2026-12-19/main-r1-r3/INTERSECTION.md` §§1,3 for the reflected method and Parseval boundary; `updates/2026-12-21/ceiling42-and-prime-support/STATUS.md` and its `experiments/survivors.log` for rotations, cancellations and seed balls; the authorized `atg-witt-jets-and-carries/README.md` and `periodic-irrationality-and-cycles/STATUS.md` for scope of earlier jet, critical and finite-window work. No archived code is imported or modified.
