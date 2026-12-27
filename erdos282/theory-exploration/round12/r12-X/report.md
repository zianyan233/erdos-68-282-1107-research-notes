SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R12-X · What can survive a locked square-greedy prefix?

## 1. Result

**[OPEN]** No strictly legal infinite rational word is produced, and universal termination is not proved. The construction tries to keep a positive integer remainder numerator small by absorbing factors into the history LCM. With one fixed rule and entry root it gives an infinite strict real word with unit cost on a density-one set of cuts. The rational lifts break at explicit separators (§4.4). There is an obstruction for **every fixed entry** in this whole bounded-lift branch, not just for the particular doubling rule. The argument below also gives a quantitative alternative for unbounded lifts.

The skip-one proposal is valid with a qualification about onset. Longer jumps by the proposed spacing test are impossible. Once a link succeeds there is no freedom to repair an intervening expensive cut by changing the numerator. These facts narrow the construction problem; they do not manufacture an infinite path.

## 2. Notation and domain — read before the claims

**Notation lock.** R11-X calls the removed numerator $c_i$; here it is **$\beta_i$**. R11-F calls the minimum residual denominator $c_i$; **only that meaning of $c_i$ is used below**. Also $P_i$ is the **sum** as in R11-F, not the R11-X product. The product here is $B_i$.

$$
 P_i=\sum_{h<i}n_h^{-2},\quad B_i=\prod_{h<i}n_h,\quad L_i=\log n_i,\quad
 \xi=\sum_{h\ge0}n_h^{-2},\quad R_i=\xi-P_i.
$$

The target is an infinite word, $n_0\ge8$, with **all** the strict inequalities
$$
 P_{i+1}<\xi<P_i+(n_i-1)^{-2}.
 \tag{1}
$$
For the outer computations only, put
$$
 I_t=[P_{t+1},\ \min_{0\le h\le t}(P_h+(n_h-1)^{-2})],\quad
 \Delta(n)=(n-1)^{-2}-n^{-2}.
$$
Fix an integer $D\ge1$ once. Unless explicitly discussing a general scale, use
$$
 M_i=\operatorname{lcm}(D,n_0,\ldots,n_{i-1}),\quad W_i=M_i^2,\quad
 m_i=W_{i+1}/W_i,\quad \beta_i=W_{i+1}/n_i^2.
$$
Write $g_i=\gcd(M_i,n_i)$, $t_i=n_i/g_i$, so $m_i=t_i^2$ and $\beta_i=(M_i/g_i)^2$. With the smaller numerator breaking minimum-denominator ties, define
$$
 c_i=\min_{z\in W_i I_{i+2}\cap\mathbb Q}\operatorname{den}(z),\quad
 z_i\ \text{a chosen minimizer},\quad y_i=z_i/W_i,\qquad
 U_i=\left\lceil W_i(n_i^{-2}+n_{i+1}^{-2})\right\rceil .
 \tag{2}
$$
The ceiling is not a rounding of $z_i$. On a rational orbit of reduced denominator $q$, when an **integral** true lift is needed we say explicitly whether $q\mid D^2$ and $V_i=W_iR_i$, or use $qW_iR_i$ with arbitrary $D$. Choosing a proof scale containing $q$ after assuming rationality does not change any construction scale: replacing $D$ by $\operatorname{lcm}(D,q)$ enlarges $M_i$ by at most $q$.

Internal inputs: [R11-X §§2–5, (1)–(20)](../../round11/r11-X/report.md), [R11-F §§4–5, (6)–(11) and correction F1](../../round11/r11-F/report.md), [R10-X B3–B5](../../round10/r10-X/report.md). In particular, B3's formal numerator is not a genuine entry, and B5's irrational selection is optional. No argument below promotes a projection to a path.

### 2.1. Reduction and sizes [PROVED — PAPER]

The [square declaration, lines 97–107](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/282.lean#L97-L107) uses the least unused affordable square and the rational windows $[0,\pi^2/6-1)\cup[1,\pi^2/6)$. Remove 1 first in the upper window. Taking all roots from 2 would overspend. A last skipped $m\ge2$ would leave less than $m^{-2}$ while requiring at least $1/(m+1)$ by integration. Thus on an infinite orbit one can restart just after a late skip, when the ordinary ceiling applies. It persists since
$$
 0<R_{i+1}<\Delta(n_i)<4n_i^{-3}<n_i^{-2}.
$$
Remainders tend to zero. Conversely (1) makes every prescribed step greedy and nonterminal and gives $\xi<1/49$ in the lower window. No finite prefix changes rationality.

In particular
$$
 L_{i+1}>\tfrac32 L_i-\log2,\quad L_i-\log4\ge(3/2)^i\log(n_0/4),\quad
 B_i\ll 2^i n_i^2,\quad W_i\le D^2 B_i^2\le n_i^{4+o(1)}.       \tag{3}
$$
For the product, multiply $n_h^3/n_{h+1}^2< n_h^3\Delta(n_h)=2(1+O(1/n_h))$ over $h<i$; the left side is $n_0^2 B_i/n_i^2$ and the errors are summable. If $q\mid D^2$, then $V_i$ is a positive integer, $n_i-1<M_i$, hence $n_i\le M_i$ and $L_{i+1}\le(3+o(1))L_i$. None of these bounds assumes a power-law asymptotic for the roots.

## 3. Direction B — which edges can actually lock?

### 3.1. Skip one, with an effective onset [PROVED — PAPER]

For $i<j$, put $m=W_j/W_i$, $a=c_i$, $b=c_j$. In R11-F (7) the exact clearing factor is
$$
 \Lambda_{ij}=\operatorname{lcm}(a/\gcd(a,m),b)
             =\frac{ab}{\gcd(a,mb)} .
$$
The identity follows prime by prime. Both $W_jy_i$ and $W_jy_j$ are cleared by this factor. By nesting, a change implies
$$
 1\le\Lambda_{ij} W_j |y_i-y_j|
 \le\Lambda_{ij} W_j |I_{i+2}|.                              \tag{4}
$$
Call a pair with the last quantity **strictly less than 1** a certified edge. The same proof works with actual denominators of other lifts. Always $M_i\mid M_j$ by the maximum-of-orders rule, even on plateaus, so $W_i\mid W_j$. Neither $W_j\mid n_j^2$ nor $W_j\mid W_i$ is required or generally true. For example $D=1$, roots $8,16,47$ give $W_2=256\nmid47^2$ and $W_2\nmid W_0$.

Take $j=i+2$, $N=n_j$. Fix $\eta>0$ and $0\le\delta<9\eta/13$ (negative $\delta$ is vacuous). **At any such pair**, assume $W_j\le N^{3-\eta}$, $a\le n_i^\delta$, $b\le N^\delta$. Twice rearranging the first inequality of (3) gives the **upper** bound
$$
 L_i<\tfrac49\log N+\tfrac59\log4.
$$
Also $|I_{i+2}|\le\Delta(N)<4N^{-3}$ even when older constraints clip the top. Thus
$$
 \Lambda_{ij}W_j|I_{i+2}|<
 4^{1+5\delta/9} N^{-\sigma},\qquad \sigma=\eta-13\delta/9>0.
$$
Consequently **$y_i=y_j$** whenever
$$
 N\ge N_*=\left\lceil 4^{(1+5\delta/9)/\sigma}\right\rceil.     \tag{5}
$$
An index-only sufficient onset is the first $i\ge0$ with $4(n_0/4)^{(3/2)^{i+2}}\ge N_*$. No uniform assertion for smaller heights or $\sigma=0$ follows from this estimate. Equality of the **totals** means $z_j=m z_i$, not generally $z_j=z_i$.

**Exact regime.** The height premise at $j$ holds precisely when
$$
 \sum_{h<j}\log g_h\ \ge\ \log D+\sum_{h<j} L_h
                                  -\tfrac{3-\eta}{2}L_j,             \tag{6}
$$
since $M_j=DB_j/\prod_{h<j}g_h$. If $L_{h+1}/L_h\to g>1$, backward geometric summation using (3) gives $\log B_j/L_j\to1/(g-1)$. Thus $g>5/3$ suffices for **some** positive slack, specifically any $\eta<3-2/(g-1)$. With negligible repeats there is no fixed positive slack at equality or below. At $g=3/2$, for instance, the required normalized log saving is $(1+\eta)/2+o(1)$; use (6) at the boundary. Large repeated layers can supply it. On a rational orbit $\eta>1$ cannot recur at unbounded heights, since $n_j\le q M_j$ even before enlarging the seed.

If $L_i\le r L_j+C$ use $4e^{C\delta}N^{(1+r)\delta-\eta}$ instead. In the limiting growth regime this permits $\delta<\eta/(1+g^{-2})$. For an actual edge divide the crude bound by $\gcd(a,mb)$: a saving $\ge N^\theta$ adds $\theta$ to the slack. If $a\mid mb$ then $\Lambda=b$, so $\delta<\eta$ suffices with $N^{\eta-\delta}\ge4$. These are improvements in sufficient estimates, not optimality claims. The R10-X B3 scale $b_j^2\sim16n_j^3$ does **not** meet (5)'s height premise.

### 3.2. Maximum jump and no hidden expensive middle [PROVED — PAPER]

**[REFUTED]** Arbitrarily long jumps by the strict test (4), even with perfect absorption. In fact **every $j\ge i+3$ fails**. The left endpoint $P_{i+3}$ is cleared by $W_j$, whereas $y_j\ge P_{j+3}>P_{i+3}$. Therefore
$$
 1\le c_j W_j(y_j-P_{i+3})\le c_j W_j|I_{i+2}|
 \le\Lambda_{ij}W_j|I_{i+2}|.
 \tag{7}
$$
This uses only prefix clearing, not LCM structure. It does not say that two minimizers cannot be equal by other evidence.

For any equal pair $y_i=y_j$ the **exact** update is
$$
 c_j=c_i/\gcd(c_i,W_j/W_i),\qquad
 c_h\le d_h^*:=c_i/\gcd(c_i,W_h/W_i)\quad(i\le h\le j).         \tag{8}
$$
Indeed the common point belongs to every intermediate box. If $(d_h^*)^2 W_h |I_{h+2}|<1$, cross multiplication gives $y_h=y_i$ as well. For $c_i\le n_i^{3/10}$ this last test holds uniformly for all sufficiently late $h\ge i$ **where the point is still in the box**: its left side is at most $n_h^{\,3/5+4-27/4+o(1)}$. In particular a cheap locked skip cannot straddle a cut above the same nondecreasing cost budget, even finitely. It may bypass a failed *spacing bound*. It cannot bypass a real cost violation.

On a connected increasing infinite chain all totals are one rational point by (4), hence $\xi$ by shrinking intervals. By (8) strict denominator drops can occur only finitely often, at most the number of prime factors with multiplicity of the first cost. Absorption does not pay a fresh cost at every link. One must still check (1); a closed upper endpoint could persist in a formal construction.

**[EXACT COMPUTATION]** From $1/50$ with $D=1$ the first seven roots are $8,16,47,250,4209,194807,190509154$. Ten roots give costs $(50,25,25,25,1,1,1,1)$ and the farthest-certified path $0,2,4,5,6,7$. At $2\to4$ the actual bound is $290518015625/1225375939089<1$; the product and even the unabsorbed LCM give $7262950390625/1225375939089>1$. This is a finite path, not a claim about the fate of $1/50$.

## 4. Directions A and C — the extension gate

### 4.1. Rigidity after the first cheap cut [PROVED — PAPER]

Fix the chain before growing the prefix. Take $0<\varepsilon\le3/10$ and $\delta=3/10-\varepsilon$; $\varepsilon=0$ gives no decay in this argument. Then, if adjacent costs meet $c_h\le n_h^\delta$ at both ends, their bound in (4) has logarithm at most
$$
 (6+\delta)L_i-(9/2-\delta)L_{i+1}+O_D(i+1)
 \le -(5/2)\varepsilon L_i+O_D(i+1).
$$
This is the R11-F (8) argument using (3). Thus every sufficiently late such pair locks. It is not necessary to know which future cuts will be cheap to perform the following finite test.

Freeze the first vertex of a proposed locked continuation, including its roots through $i+2$ and its minimizer $y$. Reject unless $y$ satisfies (1) for **every** root already in the prefix. For each further step at cut $h$ compute $r=y-P_h$. If $r\le0$ there is no step. Otherwise take $n=\lceil r^{-1/2}\rceil$ and require $n^{-2}<r<(n-1)^{-2}$. Equality on the left is termination. This is the **only** next root of a strict continuation locked to $y$, since the open cells are disjoint. The test is necessary at all intervening roots even if the link scheduler skips a vertex. If the test succeeds, the residual denominator of this point propagates by (8); at late cheap cuts uniqueness as in §3.2 identifies the minimizer. Hence no choice among rounded siblings can rescue a stopped seed while retaining the lock. This describes the obstruction to a branching construction, not a proof that each deterministic path stops.

**[EXACT COMPUTATION]** For $8,16,47$ and $D=16\cdot47$ the closed minimizer is $P_3$, lost on appending 250. For $8,16,481$ and $D=480$ it is the **upper** endpoint $P_2+480^{-2}$, whose actual third root is 480. Both costs are 1 and both strict interiors are nonempty. Testing membership only in the closed boxes would admit the wrong states.

### 4.2. A finite look-ahead for the signed carry [PROVED — PAPER]

Let $h_i=U_{i+1}-m_i U_i+\beta_i$, $v_i=W_iR_i-U_i$. The requested arrival test at $i$ is
$$
                    U_i\equiv-\beta_{i-1}\pmod {m_{i-1}}.       \tag{9}
$$
If
$$
 W_i\big((n_{i+2}-1)^{-2}+n_{i+2}^{-2}\big)<1,                \tag{10}
$$
then just the **three** tests at $i+1,i+2,i+3$ force $h_i=0$. Condition (10) holds eventually by (3). Indeed with $e_i^{\rm ceil}=U_i-W_i(n_i^{-2}+n_{i+1}^{-2})\in[0,1)$,
$$
 h_i=m_i v_i-v_{i+1}
    =W_{i+1}/n_{i+2}^2-m_i e_i^{\rm ceil}+e_{i+1}^{\rm ceil}>-m_i.
$$
Each tested defect is a multiple of its $m$ and hence nonnegative. Telescope just three steps:
$$
 0\le h_i/m_i\le v_i-W_i v_{i+3}/W_{i+3}
 <W_i(n_{i+2}-1)^{-2}+W_i/W_{i+3}<1,
$$
where $v_{i+3}>-1$ and $W_{i+3}\ge n_{i+2}^2$. This integer vanishes. Only a strict finite realization through $i+4$ is needed for the calculation. The same proof works for the R11-X product scale $D B_i^2$ with its own $m,\beta$.

**[EXACT COMPUTATION]** Two checks do not suffice under (10): $D=24$, roots $8,24,125,1500,60000$ give two plateaus, $h_0=1$, and failure at 3. They extend as a real word by repeatedly squaring the last root: the suffix starting there is bounded by $1/(60000^2-1)$, fitting the previous caps, and similarly thereafter.

### 4.3. Trial inductive class: the Pell doubling rule

**[PROVED — PAPER]** Try cleared states $(M,V)$, $V=M^2R\in\mathbb Z_{>0}$. Their transition, if strict, is
$$
 n=\lceil M/\sqrt V\rceil,\qquad M'=Mt,\quad V'=t^2 V-(M/g)^2,
 \qquad g=\gcd(n,M),\quad t=n/g.                                \tag{11}
$$
This is the zero-carry update. For $V=2$, take $s^2-2b^2=1$, $s,b>0$, $M=2bg$ and $g<s+b\sqrt2$. Then $n=gs$ since the gap is $g/(s+b\sqrt2)\in(0,1)$. As $s$ is odd and coprime to $b$, the gcd really is $g$. Equation (11) gives $V'=2$. Doubling the Pell parameter gives $s'=2s^2-1$, $b'=2bs$ and **forces $g'=g/2$** to represent $M'$. This works while $g$ is even, with the strict gap preserved. For arbitrarily long runs take $g=2^l$ and start with a sufficiently large Pell solution (repeated squaring from $3+2\sqrt2$ suffices). The entry $2/M^2$ and seed $D=M$ are then fixed for that run, not across $l$.

**[REFUTED]** Closure by perpetual doubling: the required $g'$ ceases to be integral. This alone would not exclude a switch of Pell parameter. For $D=192$, $b=12,s=17,g=8$ the actual lift even stays at 2 after the proposed doubling fails, by repeating a parameter. The next section rules out **every** bounded-lift replacement, including switches among different positive values and nonperiodic schedules.

**[EXACT COMPUTATION]** At this fixed entry the first seven lifts are $2,2,2,2,2,2,3145168096063177073439746$. The computation also checks nine variable-entry doubling prefixes; none is passed off as an infinite path.

### 4.4. One fixed infinite strict word: density one still fails [PROVED — PAPER]

Here is a stronger test of the extension gate than changing the Pell entry with the horizon. It gives **one infinite word** with $D=192$, $n_0=136$, $c_i=1$ on a set of natural density one, and arbitrarily long runs of linked, strictly interior unit-cost lifts. Nevertheless
$$
                 \limsup_i\frac{\log c_i}{L_i}=6.
$$
It is an irrational control, not a solution. In particular density one cannot replace “all sufficiently late” even at cost 1.

Start with $(s_0,b_0,\ell_0)=(17,12,3)$. At **every** step put
$s_{i+1}=2s_i^2-1$, $b_{i+1}=2s_i b_i$. Choose the root and the next auxiliary exponent by
$$
 (n_i,\ell_{i+1})=
 \begin{cases}
 (2^{\ell_i}s_i,\ell_i-1),&\ell_i>0,\\
 (2^{2i+5}s_i,i+1),&\ell_i=0.
 \end{cases}
$$
Call the second kind of index a separator. These are $3,8,18,\ldots$, with the next after $t$ equal to $2t+2$. **There is no change of scale:** $M_i=2b_i2^{\ell_i}$ by induction from the LCM. Indeed $v_2(b_i)=i+2$ and $s_i$ is odd and prime to $b_i$. The LCM ratio is $s_i$ on the first row, $2^{i+2}s_i$ on the second. This gives exactly the claimed $M_{i+1}$ in both cases.

We have $s_i\ge17^{2^i}$ and $\ell_i\le i+3$. On the first row $n_{i+1}/n_i^{3/2}\ge (3/2)\sqrt{s_i}\,2^{-1-\ell_i/2}>1$, using $s_{i+1}\ge(3/2)s_i^2$ and the bounds just given (the smallest lower bound is at 0). At a separator $i\ge3$ the ratio is at least $\sqrt{s_i}\,2^{-2i-13/2}>1$. Thus $(n_{i+1}-1)^{-2}<2n_i^{-3}<\Delta(n_i)$ throughout. Each entire next cell fits strictly below the preceding upper cap. Backwards induction on finite tails and passage to the limit give (1), with strictness from this margin and positive continuation. In particular $|I_h|=\Delta(n_h)$. The total is fixed by this single rule. Also $L_{i+1}/L_i\to2$, since all auxiliary powers contribute $O(i+1)$ to the logs.

At $\ell_i>0$, $2/M_i^2$ gives the strict cell and the update to $2/M_{i+1}^2$ by §4.3. Consequently for $\ell_i\ge3$ the point $P_i+2/M_i^2$ is strictly interior through $i+2$, including all prior caps. Its scaled value is integral and is the unique minimizer eventually by (3). This covers all but $O(\log(H+2))$ of the first $H$ cuts. Adjacent and skip-one edges within each such run eventually certify by (4), since $M_h=O(n_h)$ throughout. The proposed rational values in different runs are **not** the same. Thus even testing linked runs of lengths tending to infinity on a single word is insufficient.

To price a separator $t$, let $i=t-2$ or $t-1$. The reference integer $W_i(P_i+2/W_i)=W_i(P_t+2/W_t)$ lies strictly **above** the box $W_i I_{i+2}$, since $(n_t-1)^{-2}<2/W_t$. Every point in that box lies at a positive distance less than $2W_i/W_t$ from this integer. Hence
$$
 c_{t-1}>s_{t-1}^2/2=n_{t-1}^2/8,\qquad
 c_{t-2}>(s_{t-2}s_{t-1})^2/2.
$$
The value jumps downward relative to the extrapolated integer on every separator, since the new run starts in the next cell below that extrapolation. In particular rationality is impossible by the bounded costs of a rational point.

For $i=t-2$ the **largest** distance to that integer is
$$
 r=2/(s_i s_{i+1})^2-W_i/n_t^2=n_i^{-6+o(1)},
$$
because $W_t/n_t^2\to0$ at separators. The distance interval has width $W_i\Delta(n_t)=n_i^{-10+o(1)}>r^2$ eventually. Thus it contains $1/\lceil1/r\rceil$, which lies between $r/(1+r)$ and $r$. No smaller denominator can work. This proves $c_i=\lceil1/r\rceil$ eventually at those cuts. For $i=t-1,t$ the next run's point $P_{t+1}+2/W_{t+1}$ fits through $i+2$ and gives $c_i\le W_{t+1}/W_i$. These bounds are $n_i^{6+o(1)}$ and $n_i^{2+o(1)}$, respectively. This proves the stated limsup and pinpoints the unavoidable cost of this way of restoring powers of 2.

**[EXACT COMPUTATION]** The first 13 roots verify the two LCM updates, the interior unit-cost cuts $0,4,5,9,10$, and both separator lower bounds. The reciprocal-width formula is **not** exact at $t=3$ (the interval is too short); it is exact at $t=8$.

## 5. A wall for small lifts, without a growth constant, markers or root restrictions

### 5.1. Statements [PROVED — PAPER]

On an infinite rational orbit put
$$
 \frac{d_i}{f_i}=n_i^2R_i-1=n_i^2R_{i+1},\qquad
 d_i,f_i>0,\quad (d_i,f_i)=1.
$$
For a finite set of rational primes $\mathcal P$ containing 2 let $a^\circ$ be the part of $a$ outside $\mathcal P$. A square class is in $\mathbb Q_{>0}/\mathbb Q_{>0}^2$. Set $\tau=10^{-10}$.

**Escape theorem.** For **every** finite menu of square classes $\mathcal C$ and every such $\mathcal P$, infinitely often
$$
 [R_i]\notin\mathcal C \qquad\text{or}\qquad d_i^\circ>n_i^\tau.   \tag{12}
$$
In particular no finite menu suffices when the reduced numerator $d_i$ is everywhere subpower outside a fixed prime set. There is no requirement that the roots avoid or use the primes of $\mathcal P$. The small explicit exponent is for transparency, not an optimization. The onset is ineffective.

**Consequences.** On taking $q\mid D^2$, $d_i\mid V_{i+1}$ by $V_{i+1}=(M_{i+1}/n_i)^2 d_i/f_i$, and $[R_i]=[V_i]$. Thus:

* Every infinite rational word must have $\limsup M_i/n_i=\infty$ for **every fixed $D$**. Otherwise at a cleared scale $V_i<(M_i/(n_i-1))^2$ would be bounded, contradicting (12). This also rules out the whole bounded positive true-lift branch of (11).
* Even $M_i\le n_i^{1+10^{-11}}$ eventually forces escape from every finite menu of classes. Indeed after the constant enlargement, $V_{i+1}\ll n_{i+1}^{2\cdot10^{-11}}\le n_i^{(6+o(1))10^{-11}}$. The conclusion for $d_i$ follows with room to spare.
* On **all** strict real words with $M_i=O(n_i)$ the total is irrational. For each fixed seed the R11-X (5) congruence therefore fails infinitely often (for either row); R11-F (8) also forces the cost limsup at least $3/10$. In particular neither an infinite linked subsequence nor an eventually cheap path can exist there. In fact the limsup here is at least **$3/2$**: at the infinitely many adjacent changes, (4) gives $\log c_i+\log c_{i+1}\ge 3L_{i+2}-2L_{i+1}-O(1)\ge(5/2)L_{i+1}-O(1)$; divide by $L_i+L_{i+1}\le(5/3)L_{i+1}+O(1)$. This exclusion does not assume that any crowded cuts occur.

The proof has two steps: a large forced gcd puts consecutive algebraic numbers on the same power sequence, and the prime divisors of that sequence cannot be supplied by earlier roots. We give the details because a gcd theorem with an unspecified exceptional variety would not by itself prove (12).

### 5.2. The forced common divisor [PROVED — PAPER]

Suppose to the contrary the two alternatives in (12) both fail from some point on. Use a cleared scale. Write
$$
 x_i=R_i^{-1/2},\qquad u_i=\frac{n_i+x_i}{n_i-x_i}>1,\qquad
 u_i+u_i^{-1}=2+\frac{4f_i}{d_i}.                              \tag{13}
$$
Thus $x_i\in(n_i-1,n_i)$, $u_i>2n_i-1$. All these late numbers belong to **one fixed totally real number field** $K$ obtained by adjoining the square roots of representatives of $\mathcal C$. Every conjugate of $u_i$ is $u_i$ or its reciprocal. This is where a finite class hypothesis in the contradiction is essential.

Use normalized absolute values with the product formula, $|p|_v=p^{-[K_v:\mathbb Q_p]/[K:\mathbb Q]}$ at $v\mid p$, and corresponding local-degree weights at infinity. Write $h(z)=\sum_v\log^+ |z|_v$, $h(\mathbf z)=\sum_v\log\|\mathbf z\|_v$ for **projective** vectors with local maximum norm. Let $S$ consist of infinity and the places over $\mathcal P$. Define $\mathcal B(z)=\sum_{v\notin S}|\log |z|_v|$.

The only deep input in the proof is the number-field Subspace Theorem in [Evertse–Ferretti, (1.1), p. 2](https://math.leidenuniv.nl/reports/files/2010-17.pdf#page=2). In dimension $r\ge2$ and for a fixed basis of forms at each place of $S$, the vectors with
$$
 \mathcal L(\mathbf z):=
 \sum_{v\in S}\sum_{a=1}^r \log |L_{av}(\mathbf z)|_v+
 r\sum_{v\notin S}\log\|\mathbf z\|_v
 \le -\epsilon h(\mathbf z)                                     \tag{14}
$$
lie in finitely many proper linear subspaces for each $\epsilon>0$. This follows by multiplying the normalized inequality by the common height factors. A finite menu of bases is harmless. Related gcd methods appear in [Corvaja–Zannier, Proposition 2](https://arxiv.org/pdf/math/0311030#page=7) and [Xiao, Theorem 3.3](https://arxiv.org/pdf/2110.01751#page=13); we derive the needed exceptional-set conclusion directly from (14).

Since $f_i\mid W_i$ and $0<d_i/f_i<4/n_i$, (13) gives
$$
 2h(u_i)\le h(2+4f_i/d_i)+\log2\le (4+o(1))L_i,\qquad
 \mathcal B(u_i)=\log d_i^\circ\le\tau L_i.                       \tag{15}
$$
Indeed $2h$ sums absolute log sizes; at a finite place of nonunit size the trace has size $\max(|u_i|_v,|u_i|_v^{-1})$, and at infinity the two summands are positive. Outside $S$ the trace poles are exactly those of $1/d_i$.

For either sign write $L=L_i$, $\mathcal B=\mathcal B(u_i)$ and
$$
 A_\pm=\sum_{v\in S}\log^-|u_i\pm1|_v,\qquad \log^- t=\max(0,-\log t).
$$
At each $v\in S$ with $|u_i\pm1|_v<1$, take $Z_1\pm Z_0$ together with the coordinate of **smaller** absolute value at $(1,u_i)$ (either in a tie). Else take both coordinates. These independent pairs form a finite menu at the fixed places. At a switched place the local log change is
$$
 \log|u_i\pm1|_v-\log\max(1,|u_i|_v)\le-\log^-|u_i\pm1|_v.
$$
By the product formula the original coordinate sum on $S$ is $-\sum_{v\notin S}\log|u_i|_v\le\mathcal B$, so the new sum is at most $\mathcal B-A_\pm$. The outside term is at most $2\mathcal B$. If $A_\pm>4\tau L$, then $\mathcal L\le3\mathcal B-A_\pm<-\tau L\le-(\tau/3)h(1,u_i)$ eventually by (15). By (14) this would put the exceptional vectors on finitely many proper lines, impossible infinitely often since $u_i\to\infty$. Thus $A_\pm\le4\tau L$ eventually for each sign, including at reciprocal real embeddings. Now
$$
 (u_i-1)^2/u_i=4f_i/d_i,\qquad
 (u_i+1)^2/u_i=4(f_i+d_i)/d_i.
$$
Write $F_-=f_i$, $F_+=f_i+d_i$. For $p\mid F_\pm$, coprimality with $d_i$ makes the corresponding quotient integral at every $v\mid p$, so $u_i$ is a unit there (a nonunit would give a pole). With $w_v(p)=1$ we get $2w_v(u_i\pm1)=v_p(F_\pm)+v_p(4)$. At 2 this **adds 2**, never subtracts 2. Weighting by local degrees and summing over $p\in\mathcal P$ dividing $F_\pm$ bounds the log of each $\mathcal P$-part by $2A_\pm\le8\tau L$.

Now the real size and the exact subtraction give
$$
 f_i>n_i d_i/4,\qquad
 f_{i+1}\mid n_i^2 f_i,\qquad f_i+d_i\mid n_i^2 d_{i-1}.
 \tag{16}
$$
The second divisibility uses $R_{i+1}=d_i/(n_i^2 f_i)$; the third uses the two expressions for $R_i$ and $(f_i+d_i,f_i)=1$. Hence both $f_i(f_i+d_i)$ and $f_{i+1}$ divide $n_i^2 f_i d_{i-1}$. Their gcd $G$ satisfies
$$
 \log G^\circ\ge
 \log(f_i+d_i)^\circ+\log f_{i+1}^\circ-2L_i-\log d_{i-1}^\circ
 \ge (1/2-41\tau)L_i-O(1)
$$
by (3), $L_{i+1}\le4L_i$ eventually and the preceding estimates. The notation $\log a^\circ$ means $\log(a^\circ)$.

Set $X=u_i^2,\ Y=u_{i+1},\ L=L_i$. Define
$$
 \mathcal G=-\sum_{v\notin S}\min(0,\log\max(|X-1|_v,|Y-1|_v)).
$$
Outside $S$ each prime in $G^\circ$ contributes at least half its weighted log multiplicity: use the two square identities for $u_i\pm1$, the minus identity at $i+1$, and $X-1=(u_i-1)(u_i+1)$. Thus eventually
$$
 \mathcal G\ge L/5,\qquad h(X)+h(Y)\le16 L,\qquad
 \mathcal B:=\mathcal B(X)+\mathcal B(Y)\le6\tau L.             \tag{17}
$$

### 5.3. Resolving the exceptional set [PROVED — PAPER]

We show that all sufficiently late pairs in (17) satisfy
$$
                       X^a=Y^b,\qquad 1\le a,b\le128.          \tag{18}
$$
Suppose an infinite subsequence avoids all such equalities. Put $N=128$, list the $(N+1)^2$ monomials $T=X^jY^k$, $0\le j,k\le N$, including $T_0=1$, and set $r=(N+1)^2-1$. All monomial values are distinct since $X,Y>1$ and (18) fails. Use $\mathbf z=(T-1)_{T\ne1}$.

At a place in $S$ choose a smallest monomial in local absolute value, say $T_*$. The $r$ differences $T-T_*$ for $T\ne T_*$ form a basis of linear forms in $\mathbf z$ (the omitted coordinate $T_0-1$ is zero). Their log product summed on $S$ is at most
$$
 (r+1)N\mathcal B+N(h(X)+h(Y))+O(r).
$$
Indeed summing all $\log|T|_v$ on $S$ costs at most $(r+1)N\mathcal B$ by the product formula. Removing a minimum costs at most the sum of the negative parts for $X,Y$ times $N$; the archimedean triangle factors cost at most $r\log2$. Outside $S$, $\sum\log\|\mathbf z\|_v\le N\mathcal B-\mathcal G$: where $X,Y$ both reduce to 1 use the common closeness for every difference by factoring powers, and elsewhere bound the positive parts. Consequently
$$
 \mathcal L(\mathbf z)\le
 \big(16N+(2r+1)N\cdot6\tau-r/5\big)L+O(r)<-L
$$
eventually. The height is $\le16NL+\log2$. By (14) a fixed nonzero linear relation in the differences holds infinitely often. Expanding gives a nonzero polynomial relation among the grid monomials.

Take a relation $\sum_{l=1}^s A_l T_l=0$ with nonzero fixed coefficients in $K$ and **fewest terms** holding on an infinite further subsequence. For distinct terms
$$
 h(T_l/T_m)\ \ge\ h(T_l/T_m-1)-\log2\ \ge\ \mathcal G-\log2.
$$
Indeed the ratio is not 1, and wherever both bases reduce to 1, negative powers also preserve their common closeness. Apply the product formula to the difference. Hence $s=2$ is impossible. For $s\ge3$ apply (14) to $(A_lT_l)_{l<s}$. At each $v\in S$ take as forms all but the largest of the $s$ terms, expressing the last as the negative sum. They are independent. Writing $H=h((A_l T_l)_{l\le s})$, this gives
$$
 \mathcal L\le -H+3sN\mathcal B+O(1),\qquad
 H\ge\mathcal G-O(1).
$$
In detail the full log product on $S$ costs at most $sN\mathcal B+O(1)$; deleting the largest subtracts $H$ up to an outside contribution at most $N\mathcal B+O(1)$, and the outside norm term costs at most $(s-1)N\mathcal B+O(1)$. The lower bound follows from the height of a ratio of two coordinates. As $3(r+1)N\cdot6\tau<1/10$, the result is at most $-L/10$ eventually. The vector height is $O(L)$, so (14) supplies a shorter fixed relation infinitely often, a contradiction. This proves (18) without treating a general exceptional curve as a subgroup.

### 5.4. The power sequence runs out of dyadic divisibility [PROVED — PAPER]

Equation (18) makes all late $u_i$ positive rational powers of a single $u_b>1$. In fact
$$
                        u_i=\gamma^{k_i},\qquad
 \gamma>1\text{ in }K,\quad k_i\in\mathbb Z_{>0},\quad k_i\to\infty .
$$
To see this, if the exponent is $a/d$ reduced, Bézout puts $u_b^{1/d}$ in $K$ by using $u_i$ and $u_b$. There are only finitely many possible $d$: the degrees are bounded and the heights at most $h(u_b)$ (equivalently bound the integer minimal-polynomial coefficients by the degree and multiplicative height). Bézout again gives the positive root for the LCM of these denominators using the available roots. All conjugates of $\gamma$ have modulus $\gamma$ or $\gamma^{-1}$ by taking this power. The following two identities are exact:
$$
 n_i=x_i\,\frac{u_i+1}{u_i-1},\qquad
 x_{i+1}^2=x_i^2\,\frac{(u_i+1)^2}{4u_i}.                      \tag{19}
$$

First, $v_2(k_i)\to\infty$. If not, choose the least $s$ attained infinitely often, and a base cut $b'$ so late that $v_2(k_h)\ge s$ for $h\ge b'$. Exclude the finite places over 2 and those where $\gamma$ or $x_{b'}$ is not a unit. At any other finite place dividing $\gamma^{k_i}-1$ for one of these $i$ with $v_2(k_i)=s$, the first identity and integral $n_i$ require $x_i$ to have positive order. By the second identity some $b'\le h<i$ must have $\gamma^{k_h}=-1$ in the residue field. The multiplicative order of $\gamma$ there divides $k_i$ but has dyadic order $v_2(k_h)+1>s$, impossible.

Such an outside place really exists for all sufficiently large $k_i$. For a fixed excluded finite place with $\gamma$ a unit, the positive valuation of $\gamma^k-1$ is $O(1+\log k)$. After taking the residue order, further powers prime to the residue characteristic $p$ do not change positive order by binomial expansion; successive $p$-th powers strictly increase it and, once above $\operatorname{ord}(p)/(p-1)$, increase it by precisely $\operatorname{ord}(p)$ each time. Nonunits have no positive contribution. At infinity the identity embedding gives positive log size $\gg k$ and none of the other embeddings gives a negative log of unbounded size. The product formula now proves the assertion, without a uniform primitive-divisor theorem.

Finally fix a place above 2 and denote its additive valuation by $w$, $w(2)=1$. If $w(\gamma)\ne0$, (19) gives $w(n_i)=w(x_i)$ and
$w(x_{i+1})=w(x_i)-1-|w(u_i)|/2$, impossible indefinitely. Otherwise let $e$ be the odd residue order of $\gamma$. On indices with $e\nmid k_i$ both $u_i\pm1$ are units, so $w(x_i)=w(n_i)\ge0$ and $w(x_{i+1})=w(x_i)-1$. On indices with $e\mid k_i$, $w(u_i-1)\to\infty$ by the just-proved dyadic growth and the same binomial argument. Eventually $w(u_i+1)=1$, so $w(x_{i+1})=w(x_i)$, but $w(x_i)\ge w(u_i-1)-1$ by integrality of $n_i$. Thus $w(x_i)$ is eventually nonincreasing, cannot drop by 1 infinitely often, and cannot meet the resulting divergent lower bounds either. This proves (12).

**Scope.** The argument uses the same number field in (14) throughout. It gives no uniform finite list of subspaces for a sequence of varying quadratic fields. Conversely, it never assumes bounded prime support of the history, nor that the remainders are squares at preselected times. In particular it is not a claim that all finite-class paths, regardless of $d_i$, have been excluded.

## 6. Direction D — removing hypotheses at returns

### 6.1. Intrinsic returns and a square exclusion at spacing three [PROVED — PAPER]

Use $H_j$ for the runner-up prime powers in the multiset of **two** copies of $D$ and the past roots. Write
$$
 E_j=M_j/H_j,\quad K_j=D^2 B_j/(M_jH_j),\quad
 M_j^2=D^2 B_j E_j/K_j .
$$
Here $K_j$ charges all but the first two occurrences of each prime-power layer and increases in divisibility. R11-X crowding at $j$ is $H_j^2\Delta(n_{j-1})>1+(1-\{H_j^2P_j\})$. In particular it gives $H_j^2>n_{j-1}^3/4$, hence $E_jK_j=D^2B_j/H_j^2\ll_D 2^j$ by (3). Thus each crowded arrival satisfies $M_j\le n_j^{1+o(1)}$. By §3, fixed $\eta<1$, $\eta>0$, works eventually for the height part of a skip **into** these cuts. Crowding need not recur.

**Return theorem.** On a rational word, along any sequence of $j\to\infty$ with
$$
 E_jK_j=n_j^{o(1)},\qquad E_{j+3}K_{j+3}=n_{j+3}^{o(1)},
 \tag{20}
$$
$R_j$ is **not a rational square** eventually. In particular this applies to every sufficiently late pair of crowded arrivals three apart. No hypothesis on other gaps, a fixed $\kappa$, a square at the successor, or primes in the history is made. This forbids a square at a dynamically identified position; it does not require one there.

**Proof.** Keep the original $D$. Put $n=n_j$. At either boundary $h=j,j+3$ the integer $qM_h^2R_h$ is at most $n^{o(1)}$ by (3), (20) and $L_{j+3}=O(L_j)$ for a rational word. Also $B_h/n_h^2=n^{o(1)}$ in the two-sided log sense, by $n_h\le q M_h$ and the identity for $M_h^2$. The product of $n_l^3/n_{l+1}^2$ over the three steps is the ratio of these two normalized products, and each factor is below 4. Hence each is $n^{o(1)}$, without a prescribed leading constant. The three log sizes in units $\log n$ are $1,3/2+o(1),9/4+o(1)$.

Factor the three roots as
$$
                 (abx,\ acy,\ bcz),\qquad xyz=n^{o(1)}.
$$
Indeed at each prime pair the two highest block orders up to their common minimum, assigning that power to the appropriate one of $a,b,c$. A layer present three times in the block has its unpaired copy charged to $K_{j+3}$. A layer present just once has zero, one or at least two past copies: charge it respectively to $E_{j+3},E_j,K_{j+3}$. Thus $xyz\mid E_{j+3} E_j K_{j+3}$; no mutual coprimality is needed. The sizes force $a=n^{1/8+o(1)}$.

If $R_j$ is square, put $B=qM_j$ (local letter, not the product $B_j$), $r=B\sqrt{R_j}\in\mathbb Z_{>0}$ and $Z=(Babcxyz)^2R_{j+3}$. Then $r=n^{o(1)}$, $B=n^{1+o(1)}$ and $Z$ is a positive integer. Moreover $Z=n^{o(1)}$ since $(abcxyz)^2=n_j n_{j+1}n_{j+2}xyz$, $B_j/n_j^2$ and $B_{j+3}/n_{j+3}^2$ have subpower size, and $R_{j+3}\asymp n_{j+3}^{-2}$. Now $0<k=rn-B<r$, $H=rn+B$ and
$$
 Z=kH(cyz)^2-B^2x^2(b^2z^2+a^2y^2).
$$
Modulo $H$, $2B\equiv-k$ and $2rxab\equiv k$. Multiply by $16r^2a^2$ without dividing in the residue ring:
$$
 H\ \mid\ 16r^2a^2 Z+k^2\big(z^2k^2+4r^2x^2a^4 y^2\big).      \tag{21}
$$
The right side is positive and at most $n^{1/2+o(1)}$, whereas $H\ge n$. Contradiction. In particular the proof does not transplant the B3 labels to a different history.

### 6.2. Unbounded gaps and measured growth instead of a fixed rate [PROVED — PAPER]

Here is a version of R11-X B6 allowing sparse returns. The $\kappa$ hypothesis referred to below as R11-X (19) is $n_{i+1}=\kappa n_i^{3/2}(1+O(n_i^{-\epsilon}))$, with fixed $2^{-1/2}<\kappa<1$ and $\epsilon>0$. Select cuts $j_k$ with $E_{j_k}K_{j_k}\le C^{j_k}$, $C$ fixed; actual crowded arrivals suffice. For three successive selected cuts $i<j<l$ put $d=j-i$, $e=l-j$ and
$$
 A(i,j)=\frac{B_j/n_j^2}{B_i/n_i^2},\qquad
 \mathcal D(i,j,l)= e\log A(i,j)-d\log A(j,l).
$$
Suppose $l^2=o(L_i)$ and $\liminf_k j_k/2^k<\infty$. These allow, for example, polynomially spaced cuts $j_k=k^2$ and geometric cuts $j_k=2^k$. If the word is rational, then one of the following holds:

1. For some fixed $C_1>0$, $|\mathcal D(i,j,l)|\ge\exp(-C_1 l^2)$ infinitely often.
2. From some cut on, for **one** $\alpha>0$ all the actual ratios
$$
   \frac{T(j)}{T(i)}=\alpha^d\in\mathbb Z_{>0},\qquad T(h)=q B_h R_h     \tag{22}
$$
hold exactly, including for gaps occurring just once on that tail. In particular $A(i,j)=\alpha^d(1+O(1/n_i))$.

**Proof.** At selected cuts $T(h)=K_h(qM_h^2R_h)/(D^2 E_h)$ has denominator $\le D^2 E_h$ and $T(h)\ll q2^h$. Numerator and denominator are at most $\exp(O(h))$. Also $R_h n_h^2=1+O(1/n_h)$ by the strict inequalities. The log of the quotient
$$
           \big(T(j)/T(i)\big)^e\big/\big(T(l)/T(j)\big)^d
$$
differs from $\mathcal D$ by $O(l/n_i)$. Unless the quotient is 1 its log has magnitude at least $\exp(-O(l^2))$ by integer spacing of numerator and denominator. The error is smaller than every fixed such exponential by $l^2=o(L_i)$. Thus if alternative 1 fails, all successive positive per-step roots of the $T$ ratios agree exactly. This defines $\alpha$ without fitting a real growth constant.

If any late ratio has negative order at $p$, all ratios have order $-\lambda d$ with the same $\lambda>0$, by comparing powers. Thus $v_p(T(j))=-\lambda j+O(1)$. Let $b_k=v_p(B_i)$ for $i=j_k$, $u=v_p(B_j/B_i)$ and $a=\max_{i\le h<j}v_p(n_h)$. In
$$
 T(j)=(B_j/B_i)T(i)-q B_j\sum_{i\le h<j}n_h^{-2}
$$
the last term must have the new strictly smaller order. Hence
$2a\ge b_k+u+\lambda j-O(1)$, and $u\ge a$ implies
$$
 b_{k+1}\ge 2b_k+\lambda j_{k+1}-O(1).
$$
Eventually each block maximum exceeds the entire preceding order and $v_p(D)$. After two further blocks all the earlier root orders counted by $b_k$ are charged to $K_{j_{k+2}}$, so $b_k=O(j_{k+2})$. But the recurrence first gives $b_k\gg2^k$, then $j_k\gg2^k$, then $b_k/2^k\to\infty$ by summing the positive increments after division by $2^{k+1}$. This contradicts the assumed liminf using $b_k=O(j_{k+2})$. Thus no denominator prime occurs in (22).

**[CONDITIONAL]** Under R11-X (19), $\log A(i,j)=d\log(\kappa^{-2})+O(n_i^{-\epsilon})$ uniformly in $j>i$ by summability using (3). Therefore alternative 1 fails, and comparing successive per-step roots gives $\alpha=\kappa^{-2}$. This removes bounded gaps in the stated range. The measured-drift version above needs no $\kappa$. It does not force small drift, nor does it control arbitrary gaps with $l^2$ comparable to $L_i$.

### 6.3. A varying integer menu on paired triples [PROVED — PAPER]

For the bounded $E_jK_j$ branch at all successive triple boundaries of R11-X B5, consider the actual block factors $A(j,j+3)$. If their distance to $\{1,\ldots,8\}$ is $O(n_j^{-\epsilon})$ for some fixed $\epsilon>0$, then on a rational word the nearest integers must eventually be **all 1 or strictly alternating 3 and 7**. In the alternating case $(a^2,b^2,c^2)$ in every sufficiently late fresh triple must be a permutation of $(1,2,4)$ modulo 7. No constant rate, even per block, is assumed.

Indeed $K$ stabilizes by divisibility, so each fixed prime occurs only finitely often. At late boundaries, primes larger than the bound on $EK$ have each occupied layer exactly twice, and the finitely many smaller primes and seed primes have stopped occurring. Hence the triples are fresh $(ab,ac,bc)$ and $E,K$ are constant at the boundaries, as in R11-X B5. With $F_j=q M_j^2R_j$ the positive integers $F_j$ are $O(2^j)$ there and proportional to $T(j)$. Subpower versus power accuracy forces $F_{j+3}=m_j F_j$ exactly for the indicated choices $m_j$. Then
$$
 ((abc)^2-m_j)F_j=q M_j^2(a^2+b^2+c^2).                      \tag{23}
$$
If an even rate occurs infinitely often, $v_2(F_j)\to\infty$, impossible since the right side has fixed dyadic order. Infinite occurrences of 5 are similarly impossible: a sum of three nonzero squares modulo 5 is never zero. For the remaining odd rates $v_2(F_j)$ is constant. A 1 and a 3 or 7 cannot both recur since the coefficient has order at least 3 versus exactly 1. For 3 or 7, after stripping powers of 2, the coefficient modulo 4 is $(1-m_j)/2$, while the unit on the right is constant since the three factors are odd. The unit of $F_j$ changes sign modulo 4 each time, forcing alternation. Recurrent 7 forces $v_7(F_j)\to\infty$, so the three unit squares must sum to zero modulo 7, which requires one of each residue. These are necessary restrictions only.

This also recovers the B5 exclusion: under (19) the ratios tend with power accuracy to $\lambda=\kappa^{-6}\in(1,8)$. The integer $F_jF_{j+6}-F_{j+3}^2$ is $O(4^j n_j^{-\min(1,\epsilon)})$ and vanishes eventually. A constant rational ratio on positive integers must be integral by iteration, and neither option above allows a constant integer in $(1,8)$.

### 6.4. X4 with no predetermined flags [PROVED — PAPER]

For an arbitrary finite block $[a,b)$ choose $e=\max_{a\le h<b}v_3(n_h)$ and scale **all** states by $3^{2e}$. Each debit is integral at 3; it is 1 modulo 3 at a maximum and 0 otherwise. If the scaled entry is integral at 3, the successive post-states at maxima cycle through the three residues. Among $m$ maxima at least $\lfloor m/3\rfloor$ post-states are nonsquares, without any supplied markers. On an actual rational trajectory an incoming/outgoing square pair at a maximum requires the scaled post-state in $9\{z^2:z\in\mathbb Z_3\}$. Thus for any dynamically detected subset of such pairs the R11-F (11) intersection uses the **scaled** skipped sums, and the number of maxima between their post-states must be a multiple of 3. This tests one common state, not pairwise existence.

If the scaled entry is nonintegral at 3, all scaled states retain its negative order and leading unit residue: either all are local squares (even order and leading unit 1 modulo 3) or none are. The square assertion follows by lifting a nonzero square root one digit at a time. Thus the integrality premise cannot be silently discarded. In particular a denominator hiding a higher 3-power than the block sees can defeat a universal marker veto.

There is also an unflagged consequence with no block assumption: at any $p\equiv3\bmod4$, if $v_p(n_i)$ exceeds all earlier root orders and $2v_p(n_i)>v_p(q)$, then $R_{i+1}$ is nonsquare. After scaling by $p^{2v_p(n_i)}$ it is the negative of a unit square modulo $p$. Thus unbounded orders at any such prime force infinitely many nonsquares. The order threshold is not guaranteed. These statements and (21) do not assume that a rational lift must supply marked pairs, or that passing local tests realizes the B3 projection.

## 7. Progress classification and remaining decision

|Tier|Status|Precise scope|
|---|---|---|
|1. Full resolution of Erdős #282 Square Greedy|[OPEN]|Neither an infinite rational counterexample nor universal termination.|
|2. Closing a complete logical branch|[PROVED — PAPER]|In the exhaustive split $M_i/n_i$ bounded on a tail versus unbounded, the entire bounded branch is impossible for a rational orbit, for every fixed seed. No claim that the other branch closes.|
|3. Excluding an orbit family / genuine construction|[PROVED — PAPER] / [REFUTED]|All bounded true-LCM-lift inductions fail, including switched Pell states. Near-minimal LCM growth with finitely many classes is also excluded. The infinite word in §4.4 refutes sufficiency of density-one unit cost. No genuine infinite rational construction.|
|4. New necessary condition|[PROVED — PAPER]|Escape (12), no square at sufficiently late (20) returns, the drift alternative, variable-rate restrictions and marker-free local losses. [CONDITIONAL] The sparse integral-rate conclusion uses the stated accuracy and spacing hypotheses.|
|5. New equivalence / reformulation|Not claimed|No additional rationality criterion. (4) and (9) are used as inherited tools.|
|6. Finite verification / witness only|[EXACT COMPUTATION]|Strict and fake endpoints, adaptive absorption, signed carries, the Pell prefix and arithmetic controls below. No infinite inference from them.|

**[OPEN] Assessment.** The bounded-lift construction is blocked by a proved wall. For a fixed entry the only remaining strict locked extension is its actual greedy orbit. At unbounded lifts there is still no argument forcing that orbit to avoid zero, or forcing a failure of (9) on every strict infinite word. In particular (12) leaves open large $d_i$ on varying primes and escape of the square classes. No new counting argument, finite marker expansion, or global priority claim is made.

## 8. Reproduction [EXACT COMPUTATION]

From the laboratory root, with assertions enabled:

~~~sh
python3 -B theory-exploration/round12/r12-X/verify_r12_x.py
~~~

Observed exit 0. Output:

~~~text
minimum intervals 4371
adaptive [0, 2, 4, 5, 6, 7] costs [50, 25, 25, 25, 1, 1, 1, 1] 2->4 290518015625/1225375939089 7262950390625/1225375939089
edges/changes/cutoff/long/ceilings/divisibilities 1188 16 10 693 142 144
three-check runs/nonzero defects/plateau defects 114 130 1
Pell lift prefix [2, 2, 2, 2, 2, 2, 3145168096063177073439746]
separators [3, 8] certified unit-cost cuts [0, 4, 5, 9, 10]
triple congruences 158 odd-rate controls 512
[EXACT COMPUTATION] R12-X PASS
~~~

The changes are from separate last-root perturbations, not changes on the rational controls. The cutoff controls use $\eta=1/2,\delta=1/4$, so (5) is $N^5\ge4^{41}$. The verifier checks integer and fraction identities, not the Subspace Theorem, the asymptotic steps or infinite trajectories. No formal proof certification is asserted.

## Revision history (post-R12-RT-X)

* **Defective pre-revision L265.** Always replacing the second coordinate lost $\tfrac12\log u$ at the reciprocal real embedding in R12-RT-X's example $R=9/512$, $n=8$, $D=32$, $x=16\sqrt2/3$, $u=17+12\sqrt2$, $K=\mathbb Q(\sqrt2)$, $\mathcal P=\{2\}$. The squared product was $(u-1)/32>1$, not bounded by $(1-u^{-1})/32<1$.
* **Repair.** Keeping the smaller coordinate restores the estimate for both signs. The dyadic factor contributes $+2$; $\tau=10^{-10}$, (12), and the Tier-2 bounded-$M_i/n_i$ branch closure are unchanged.
* **L127.** The adjacent cheap-lock argument requires $0<\varepsilon\le3/10$.
