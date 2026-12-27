SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude  
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R11-O · What a single ordinary denominator must retain

## 1. Executive summary

[PROVED — PAPER] **A · Reuse after the first deadline.** On any hypothetical infinite ordinary orbit, split $D_i=2b_i+r_i$ into layers $(p,h)$, $1\le h\le v_p(D_i)$, of weight $\log p$. All but $O(2^{5i/6})$ of its $\asymp 2^i$ log weight obey a spacing law **through row $\lfloor 2^{i/4}\rfloor$**. At a surviving depth, derivative returns are separated by more than $\lfloor i/3\rfloor$ rows. A label taking that depth ends the sequence of returns and locks the depth into every subsequent denominator in range. On a finite alphabet a spacing law lasts forever, with nearly $i$ spacing for periodic words. This controls repeated use, not the first use after the R10 deadline. There is also an all-future, shorter spacing result for actual prime bases.

[PROVED — PAPER] **A · Permanent nonuse.** Outside the support of a periodic word the post-hit state modulo $p$ decides permanent nonuse in finite time. On a growing orbit a dormant prime $p\ge5$ imposes an exact cost on simultaneous future returns: beyond its initial return precision, each extra digit costs a factor $p$ in the common time lag. These factors multiply across primes. With the finite data in §5, one legal profinite path on $O$ exhibits permanent nonuse, delayed absorption and recurrent derivative hits simultaneously. None is inferred from a run stopped before the relevant event.

[PROVED — PAPER] **B · Separation.** For one prescribed word, ordinary prefixes of every length and an infinite profinite path are **equivalent**. A strict implication between these two existence assertions would be false. A new test for the third level uses only pairs of places. Let $k_m(u)$ be the smallest positive shift making both divisibilities hold. Unless the coordinates come from the same rational, for every threshold $K$ there exists a fixed offset $h=h(K)$ such that $m_{n,h}/k_{m_{n,h}}(u)>K$ for infinitely many $n$. It is false that **every** fixed offset works: for $u=\sum_{i\ge0}6^{i^2}$ in $\mathbb Z_2\times\mathbb Z_3$, at $h=0$ we have $R_{6^n}/6^n<1/5$ and $m/k_m(u)<5/4$ for $m=6^n$ and all $n$. A second, cross-time test removes rational denominators. The combined test is necessary and sufficient for L4, with no head cap. A separate all-prime theorem gives at least logarithmic excess in shifted content for every nondiagonal point. On bounded words with a common rational model outside the recurrent support, the single asymptotic ratio $a_jC(n_j)/C(b_j)\to1$ already forces an ordinary tail (§4, B4).

[PROVED — PAPER] **C · CycleExclusion.** I test the one residual word $O=(8,11,16,13,16,11,8,13)$, with all fees one. Its L3 exclusion is old. The L4 attempt reduces all its active paths to a dichotomy: an ordinary tail, or **at least one fixed pair** among $(2,11),(2,13)$ whose shift ratios tend to infinity in the sense of §5. This includes paths with no long symbolic matches. A second test shows that for any rational exterior comparison, either it becomes an ordinary tail or $a_j C(n_j)/C(b_j)>11$ infinitely often on one of six fixed phases. The finite-content example agrees with ordinary $b,n,D$ contents for 15 rows and fails at the next label. It excludes that point, not the word.

[OPEN] **HighExclusion** concerns heads at least 43 arbitrarily late, including bounded high words and unbounded heads; both are covered by the necessary conditions, not excluded. **L3** is survival of a nonempty progression of sufficiently large admissible starts, **L4** one ordinary infinite start, **L5** universal termination. No general L3 exclusion, no L4 witness or full exclusion of $O$, and no solution of L5. The low-cycle/high split and the tests are internal problems. The literature question is termination of odd greedy. The transfer results in §4 are independent arithmetic statements, not claims of external novelty.

## 2. Model and quantifiers

[PROVED — PAPER] Start in $(0,1)$ with odd reduced denominator and subtract at each step the largest eligible unused odd unit fraction. Selected labels increase: smaller unused labels cannot become eligible as the remainder decreases. On an infinite run infinitely many odd labels are skipped, by divergence of the odd harmonic series. At a sufficiently late skip the threshold exceeds the skipped label and all previously used labels. Thus we may restart at a fresh $a/b$ with $x=b/a>3$.

For each nonterminal fresh row write
$$
 n=\min\{m\ge x:m\ {\rm odd}\},\quad r=an-b,\quad
 g=(r,bn)=(r,b^2),\quad a'=r/g,\quad
 b'=bn/g=F(b)=\frac{b(b+r)}{ag},\qquad D=2b+r.                 \tag{1}
$$
Here $(\, ,\,)$ denotes gcd. Indeed $(a,r)=1$ and $abn\equiv b^2\bmod r$. On a positive row the gap is in $(0,2a)$ with $r\equiv a-b\bmod 2a$. A zero gap terminates, as does head one. The fee $g$ is odd. With $s=r/a$, $x'=x+x^2/s>n=x+s$; freshness persists. Write $i$ for the row index, starting at zero. A word specifies $a_i>1,g_i,r_i=g_i a_{i+1}$ with these numerical, parity and coprimality conditions.

On a profinite path $b_i$ is a tuple in $\prod_p\mathbb Z_p$. Require (1) componentwise, i.e. integral $n,b'$, the same gap congruence, odd $b,n$, reduced heads and exact fee valuations $\min(v_p(r),2v_p(b))=v_p(g)$; $v_p(0)=\infty$. There is no archimedean order condition on these tuples. Only 2 and the prime divisors of the heads and fees are **active**, since all gap primes are included. Other coordinates can affect observations but not legality.

At an odd prime a denominator-unit critical hit means $p\mid D$ and $p\nmid b$. In that case $p$ divides none of $a,r,g,n$. This is a statement at one prime, not a requirement that $g=1$. An unpaid prefix hit further requires that this prime divide none of the fees of that prefix.

**Prefix lemma.** The initial tuples passing $N$ rows are clopen: only finitely many primes and digits are tested, and each division pulls back a precision requirement with at most the valuation of its divisor added. They are nested. If nonempty at every level, choose a subsequence successively constant modulo each successive factorial and take the compatible limit. Conversely each finite legal cylinder contains arbitrarily large positive reduced odd integers by simultaneous congruences, and (1) makes the replay greedy. The same compactness argument works for a closed family of words at a fixed head, by adjoining the finitely branching prefix tree. This does not identify a common ordinary start. A single finite prefix alone need not extend: $3/11$ has gaps $4,5$, fees $1,5$, and reaches head one.

**Height.** On an ordinary infinite orbit,
$$
 \prod_{j<t}g_j<2^t a_0/a_t\quad(t>0),\qquad
 \log b_i,\ \log n_i,\ \log D_i=\lambda 2^i+O(i+1)
 \quad\text{each},\qquad\lambda>0.                            \tag{2}
$$
Multiply $g_j a_{j+1}<2a_j$; thus $\log(a_i g_i)=O(i+1)$. The errors in $\log b_{i+1}-2\log b_i$ are $O(i+1)$ by (1); summing after division by $2^{i+1}$ gives the limit and bounding the tail gives the error. Positivity follows from $x_i\ge2(x_0/2)^{2^i}$. Constants below may depend on this fixed start.

## 3. Direction A · What a hit can do later

### A1. A packing law over a much longer time interval

[PROVED — PAPER] For $T\ge i$ and $L\ge1$ build the following integer $M=M(T,L)$ by lcm. Include $2b_0$ and $a_jg_jr_j$ for $0\le j\le T$. From each $j$ initialize at $t=j+1$
$$
 U=-r_j^2,\qquad V=4a_jg_j.
$$
At each $j<t\le\min(j+L,T)$ include the absolute values
$$
 2U+r_tV,\qquad g_t X,\qquad
 X=U(U+r_t V),\qquad Y=a_tg_t V^2,                            \tag{3}
$$
where the two entries included are $|2U+r_tV|,|g_t X|$. Replace $(U,V)$ by $(X,Y)$. For the infinite bounded-alphabet version include each distinct block only once. Define
$$
 K_i=\operatorname{lcm}(M,D_0,\ldots,D_{i-1}),\qquad
 Q_i=D_i/(D_i,K_i).
$$
Retain layer $(p,h)$ iff $v_p(K_i)<h\le v_p(D_i)$. Its weight is $\log p$; the retained weight is $\log Q_i$. Retaining a high layer need **not** retain the first layer at that prime.

For each retained layer:

1. It occurs in no earlier $D$, in no $b$ through $i$, and in no $n$ through $i$. No head or fee through $T$ reaches it.
2. Mark all rows $j\ge i$ through $T$ with $p^h\mid D_j$ or $p^h\mid n_j$, including $i$. Distinct marks have distance **greater than $L$**. A label mark is the last mark and $p^h\mid b_t$ at every subsequent cut through $T+1$.
3. Thus for every window $I\subset[i,T]$ of at most $L+1$ consecutive rows, with $R_i(z)=(D_i,z)/((D_i,z),K_i)$,
$$
                  \prod_{j\in I}R_i(D_j)R_i(n_j)\mid Q_i .    \tag{4}
$$
Over the whole interval at most $1+\lfloor(T-i)/(L+1)\rfloor$ copies of the weight can be used, counting the initial mark. Repeated denominator occupancy is not another acquisition.

**Proof.** This reuses the R10 squared comparison but charges short collisions *anywhere*, not just pairs involving $i$. At $t=j+1$, $Vb_t-U=D_j^2$. At the next cut
$$
 Yb_{t+1}-X=(Vb_t-U)(Vb_t+U+r_tV).
$$
Consequently $(D_j^2,D_t)\mid2U+r_tV$ and $(D_j^2,n_t)\mid g_tX$, the latter since $n_t\mid g_tb_{t+1}$. All entries in (3) are nonzero. At any prime dividing $a_j$, the rational $U/V$ starts with negative order, at most $-3$ if that prime is 2. Under $F_t$ a negative order $w$ becomes $2w-v_p(a_tg_t)$. It cannot be zero as a rational number or equal $-r_t$ or $-r_t/2$. This also covers heads that are powers of two.

At a surviving depth, $v_p(r_t)<h$ everywhere. If $v_p(b_t)\ge h$, then $v_p(n_t)=v_p(g_t)=v_p(r_t)<h$ by reducedness and (1), $v_p(D_t)=v_p(r_t)$, and the denominator order persists. If $v_p(n_t)\ge h$ but $v_p(b_t)<h$, the next order is $v_p(n_t)$: in subtracting the two fractions the larger denominator order survives when the orders differ. A simultaneous label and derivative mark would give $p^h\mid 2a_t n_t-D_t=r_t$. These facts prove the past exclusions and absorption. Formula (3) forbids any short gap starting with a derivative mark. Counting the remaining layers at each prime proves (4).

**Quantitative loss.** At distance $d=t-j$ the log size of each entry in (3) is $O((j+1)2^d)$: $\log\max(2,|U|,V)$ at most doubles plus $O(t+1)$ each row, and $\sum_{k\ge1}k2^{-k}$ converges. Hence
$$
 \log(D_i/Q_i)\ll (i+1)2^{i/2}+(T+1)^2 2^L.                  \tag{5}
$$
Indeed sum over $j,d$ for $M$. For old $D_j$ use $\log D_j$ if $j<i/2$ and the comparison from $j$ to $i$ otherwise, independently of $L$. The gcd with an lcm costs at most the sum of the individual log gcds. With $T=\lfloor2^{i/4}\rfloor$, $L=\lfloor i/3\rfloor$, this is $O(2^{5i/6})$. For large $i$, $T>2i$ by an unbounded factor. A single large use just after $2i$ is not contradicted. A second large use within the next $L$ rows cannot charge the same surviving layers.

**All future time.** On a finite alphabet let $P(k)$ count distinct length-$k$ row blocks in the infinite word. Replace the second term of (5) by
$$
                   O\left(1+\sum_{d=1}^L P(d+1)2^d\right).    \tag{6}
$$
Indeed the entries now have log size $O(2^d)$ uniformly and depend only on that block. Thus if $P(k)\le C\gamma^k$, $\gamma\ge1$, any $L=\lfloor(1-\epsilon)i/\log_2(2\gamma)\rfloor$, $0<\epsilon<1$, loses $o(2^i)$ for $T=\infty$. For period $m$ take $P(k)\le m$ and $L=i-\lceil3\log_2(i+2)\rceil$ at large $i$. This excludes, for example, any fixed positive fraction of $\log D_i$ being spent **twice on the same layers** in a window of that length arbitrarily late, for infinitely many $i$. It does not bound the total number of isolated returns over infinite time.

### A2. True prime bases and a permanent-use alternative

[PROVED — PAPER] On the same finite alphabet, in the final part of every sufficiently large prefix of length $N$ one can take the R10 dominant derivative tags, discard $o(N)$ of them, and obtain distinct odd primes **outside all active support**. For each such prime every derivative-to-derivative or derivative-to-label gap anywhere in the infinite word exceeds
$$
                      L_N=\left\lfloor \frac{\log_2 N}{2\log_2(2\gamma)}\right\rfloor .
$$
This assertion concerns $p$ itself, not a high layer. Each tag has one of these fates after its selected hit: no further use; finitely many derivative marks followed by permanent nonuse; a label and then permanent denominator absorption, possibly after more derivative marks; or infinitely many derivative returns. In the last case the first $k$ future returns need at least $k(L_N+1)$ rows. A head or fee never takes the prime.

**Proof.** For clarity, the needed part of the dominant-tag argument is as follows. For $J=\lceil N/2+3\log_2(N+2)\rceil$ and $J\le i<N$, remove from $D_i$ its gcd with the product of all other $D_j$ and all $n_j$ in the prefix. The past derivatives cost $O((i+1)2^{i/2})$ as above; future slots cost $O((i+1)2^{N-i})$ using (3). For $j<i$, $n_j\mid b_i\prod_{t<i}g_t$, and $(D_i,b_i)\mid r_i$, costing $O(N^2)$ altogether. The current label costs at most $\log r_i$. The loss is uniformly $o(2^i)$, so choose a prime of each quotient. Its order exceeds the sum at all other slots, so choices are distinct. Equation (6) gives $\log M(\infty,L_N)=O(\sqrt N)$; remove tags dividing this integer. At most $O(\sqrt N)$ are removed. At a remaining prime the entire support is invertible, the hit is a denominator-unit hit and the proof of A1 applies to depth one for the spacing conclusion, without needing the old-$D$ exclusion. This is a lifetime property of the tags, not a claim that they were all born at the selected rows.

### A3. Dormancy is detectable and has an exact return cost

[PROVED — PAPER] On a periodic word of $m$ rows take an odd prime $p$ outside the active set. After a hit at phase $s$, start at $b=-r_s/2\bmod p$ and iterate the **phase and residue together**. A zero residue is absorbing in the denominator and was entered through a label. Otherwise stop at the first repeated state. There are at most $mp$ states. Mark every $D=0\bmod p$ before the repeat and repeat just the cycle marks forever. This proves an exact test, independent of higher digits, for whether the hit is the last use of $p$ by any of $a,b,g,n,D$. We call this **dormancy**. A hit on the cycle is never dormant.

There is also a cost to hiding a hit late. Start the trace at row zero, let $\mu$ be the first cycle index, $\ell$ its length, and suppose no zero occurs. If $c$ of the $\mu+\ell$ visited states are critical, then
$$
                  2(\mu+\ell)-c-2\le m(p-1),\qquad c\le m.   \tag{7}
$$
At each phase pair $x$ with $-r-x$. Both give the same successor. Neither member is zero for a visited state or its reflection since the next state is nonzero. Only the cycle entrance can have two distinct visited predecessors. Thus at most one two-element pair was counted from both sides; fixed states are the critical ones. This proves (7). Dormancy at $i$ forces $\mu>i$; in particular it cannot hide indefinitely late first hits at a fixed small prime.

**Exact extra-digit law.** For $p\ge5$ dormant, take a time $t\ge\mu$ on the unramified cycle. Write $P$ for the next $\ell$-row composition, $\lambda=P'(b_t)\bmod p\ne0$, $d=\operatorname{ord}(\lambda)$ in the nonzero residue group, and
$$
       f=v_p(P(b_t)-b_t),\qquad e=v_p(P^d(b_t)-b_t).
$$
Assume the two differences nonzero, as on an ordinary growing orbit. For a positive phase-preserving lag $h$, the following is exact:
$$
 v_p(b_{t+h}-b_t)=
 \begin{cases}
 0 & \ell\nmid h,\\
 f & \ell\mid h,\ \ell d\nmid h,\\
 e+v_p(h/(\ell d)) & \ell d\mid h .
 \end{cases}                                                 \tag{8}
$$
Both $e,f$ are constant as $t$ moves around or beyond the cycle entrance: transport of either difference uses a secant $(x+y+r)/(ag)$ which is a unit for congruent inputs on the cycle. The multiplier product is unchanged by rotation. A later derivative hit on the cycle would invalidate this argument.

For the proof, distinct states before the cycle repeats give the first case. Modulo $p^{f+1}$ the $k$-iterate displacement is $(P(b_t)-b_t)(1+\lambda+\cdots+\lambda^{k-1})$, giving the second case and $e\ge f$. Set $Q=P^d$, $x=b_t$, $\delta=Q(x)-x$, $v_p(\delta)=e\ge1$. The polynomial is integral at $p$ and $Q'(x)=1\bmod p$. For $z_j=Q^j(x)-x$, $z_j\equiv j\delta\bmod p^{e+1}$. Summing
$$
 z_{j+1}-z_j=\delta+(Q'(x)-1)z_j+c_2z_j^2+O_p(z_j^3)
$$
over $0\le j<p$ gives $p\delta\bmod p^{e+2}$: the linear correction uses $p\mid\sum j$, the quadratic at $e=1$ uses $p\mid\sum j^2$, and the omitted terms are integral multiples of $z_j^3$. Apply this again to $Q^p$ and iterate; a prime-to-$p$ number of iterates preserves the leading order. This proves (8).

In particular for a finite set of dormant primes satisfying these hypotheses, after all entrances a common phase-preserving lag returning at least $e_p+k_p$ digits, $k_p\ge1$, must be a multiple of
$$
                   \operatorname{lcm}_p(\ell_p d_p p^{k_p}),
 \qquad\text{hence}\qquad h\ge\prod_p p^{k_p}.               \tag{9}
$$
Conversely that lcm works. Taking $k_p$ equal to the original hit depths costs at least the whole corresponding prime-power product in **time**, not in fees. The price is real but the request for these extra digits is not forced. For a trace that becomes dormant only after a final derivative use, apply (8) after that use. The finite-state test includes 3; the displayed lift law deliberately excludes it.

[OPEN] No contradiction to fixed initial height follows here just from a dormant inventory. Nor does the profinite example below show that an infinite ordinary seed exists with such an inventory. The remaining issue is whether the ordinary branches force a particular distribution of these fates, or force simultaneous returns faster than (9).

## 4. Direction B · Separation by shifted divisibility

[PROVED — PAPER] For $u\in\widehat{\mathbb Z}$ write $C(u)=\prod_p p^{v_p(u_p)}$, possibly infinite. Equivalently it is the supremum of integers dividing $u$. For $m\ge1$ let
$$
 R_m(u)\in[0,m-1],\quad R_m(u)\equiv u\bmod m,\qquad
 k_m(u)=m-R_m(u).
$$
Thus $k_m$ is the **least positive** shift with $m\mid u+k_m$. We use this also on tuples defined only at the primes of $m$. In particular $m/k_m$ is a lower bound for the shifted content divided by the shift. These are tests on one point, not a choice of new coordinates at each precision.

### B1. A logarithmic excess theorem for all places

[PROVED — PAPER] If $u$ is not a diagonal integer, then for arbitrarily large positive $k$,
$$
                      C(u+k)\ \ge\ \frac{k\log_2 k}{21}.       \tag{10}
$$
A diagonal negative integer has an infinite content at one positive shift. Thus $u$ is a nonnegative ordinary integer iff **every** positive shift has finite content and $C(u+k)=o(k\log k)$. A positive ordinary integer even has $C(u+k)=u+k$. This works independently of the word, the valuation support of $u$, or any growth law for future rows.

**Proof.** Suppose a nondiagonal $u$ fails (10) for all $k>k_0$. Choose a fixed integer $D\ge1$ divisible by a witness modulus for each $1\le k\le k_0$ at which $u\not\equiv-k$. Such witnesses exist by nondiagonality. Put $F_n=\operatorname{lcm}(1,\ldots,n)$ and $M_n=D\,2^{3n}F_n^2\le D\,2^{7n}$. To see $F_n\le4^n$, $F_n/F_{\lceil n/2\rceil}$ divides $\binom n{\lfloor n/2\rfloor}$: for each new prime power the corresponding floor difference in the factorial valuations is one. The binomial is at most $2^n$, or $2^{n-1}$ for odd $n$ by the two equal central terms. Induction gives the bound.

At level $n$ test only $m=M_n/j$ with $j=ab2^l$, $1\le a,b\le n$, $0\le l\le n$. These are integers and $m\ge2^{2n}/n^2$. Each $m$ is divisible by $D$, so $k_m>k_0$. For all sufficiently large $n$,
$$
 m/k_m\le C(u+k_m)/k_m<(\log_2 k_m)/21\le(7n+\log_2 D)/21<2n/5.
$$
Write $\alpha_n=R_{M_n}(u)/M_n$. Then
$$
                        \{j\alpha_n\}<1-5/(2n)
$$
for all these $j$. Among the $n+1$ fractional parts at multiples $0,\ldots,n$, two share one of $n$ equal subintervals. Subtract to obtain $1\le q\le n$ with distance from $q\alpha_n$ to an integer less than $1/n$. The approach cannot be from below by the test at $j=q$. Hence $\delta=\{q\alpha_n\}<1/n$. If $\delta\ge1/(n2^n)$, double it until $1/n\le y=2^l\delta<2/n$. Then $b=\lceil1/y\rceil-1$ lies in $[1,n]$ and $by\in[1-2/n,1)$, a contradiction at $j=qb2^l$.

We have $\alpha_n=A_n/q_n+\epsilon_n$ with $q_n\le n$ and $0\le\epsilon_n<1/(n2^n)$, taking $A_n=\lfloor q_n\alpha_n\rfloor$. Compatibility gives $\alpha_n\equiv t_n\alpha_{n+1}\bmod1$, $t_n=M_{n+1}/M_n\le8(n+1)^2$. The rational parts must agree modulo one for large $n$: any nonzero circle distance is at least $1/(n(n+1))$, more than the combined error. Thus $\epsilon_n=t_n\epsilon_{n+1}$. The nonnegative integers $M_n\epsilon_n$ stabilize at some $B$ since $q_n\mid F_n$. Now $u\equiv B\bmod M_n/q_n$, and every fixed modulus eventually divides $M_n/q_n$. So $u=B$, a contradiction. This argument does not assume the contents of any bounded shifts are finite.

### B2. Two-place rationality, even on thin sets of exponents

[PROVED — PAPER] Let $p,q$ be different primes and $u=(u_p,u_q)\in\mathbb Z_p\times\mathbb Z_q$. For each **fixed** $h\in\mathbb Z$ set $m_{n,h}=p^{n+h}q^n$ for $n$ sufficiently large. Define
$$
 \Gamma_{p,q}(u)=\sup_{h\in\mathbb Z}\ \limsup_{n\to\infty}
                     \frac{m_{n,h}}{k_{m_{n,h}}(u)}.          \tag{11}
$$
The order of operations matters. The onset may depend on $h$. The observations can even be confined to $|h|\le w(n)$ for any $w(n)\to\infty$, using the fixed offsets inside that strip.

* Unless $u_p,u_q$ are the **same rational number**, $\Gamma=\infty$. More precisely the closure of the union of the circle limit sets of $R_{m_{n,h}}/m_{n,h}$ over fixed $h$ is the whole circle.
* For a common reduced $A/d$, necessarily $(d,pq)=1$. For $d=1$ the ratio limit is 1 for $A\ge0$ and infinite for $A<0$. For $d>1$ write $G=\langle p,q\rangle$ in $(\mathbb Z/d\mathbb Z)^\times$, and $c$ for the smallest positive representative of $AG$. Then $\Gamma=d/c$. For fixed $p,q$, these ratios tend to infinity **uniformly in $A$** as $d\to\infty$ through admissible denominators.
* For $d>1$ one can recover $d$ exactly as $\sup_{t\ge1}\Gamma_{p,q}(tu)$ when $A>0$: the reduced denominators divide $d$ and $tA\equiv1\bmod d$ achieves $d$. No such multipliers are required in (11).

**Circle input, with proof.** We use the classical topological multiplication theorem of Furstenberg, not a measure-rigidity conjecture. Here is the elementary difference-set argument. Multiplication by two multiplicatively independent integers $P,Q>1$ has the property that any infinite closed forward-invariant subset $E$ of the circle is the entire circle.

First the numbers $P^aQ^b$, $a,b\ge0$, have successive ratios tending to one. Indeed the nonnegative multiples of $\log P/\log Q$ modulo one form arbitrarily fine finite nets: by pigeonholing find a nonzero step arbitrarily close to zero on either side and take enough multiples to go around the circle. For all sufficiently large target logarithms, use a net point and a nonnegative integer multiple of $\log Q$ to approximate from below with arbitrarily small error. This proves the assertion. Consequently $E-E$ is the circle: it is invariant and contains positive representatives tending to zero; dilate these up to any chosen point using the ratio property.

If $E$ has a rational accumulation point, first multiply to remove denominator factors supported on $PQ$. This preserves accumulation since each map is locally injective. Take powers of $P,Q$ fixing the resulting rational. Dilating differences from that fixed point on either one side now fills the circle by the same argument. Otherwise the nonempty closed set $E'$ of accumulation points consists entirely of irrationals and is forward invariant. For arbitrarily large $s$ coprime to $PQ$ take powers of $P,Q$ equal to 1 modulo $s$. Put $X_0=E'$ and $X_{j+1}=X_j\cap(X_j-1/s)$. Whenever $X_j$ is nonempty it is infinite, since it contains an irrational and is invariant under those powers. Thus $X_j-X_j$ is the whole circle, making $X_{j+1}$ nonempty, closed and invariant under the same powers. A point in $X_{s-1}$ gives a full translate of the mesh $1/s$ in $E$. Arbitrarily fine meshes prove the assertion.

**Application to (11).** Denote the closed union of limit sets (closure taken after union) by $E$. Multiplication by $p$ takes a limit at offset $h$ to one at $h-1$; multiplication by $q$ takes it to offset $h+1$ with $n$ decreased by one. This is just compatibility. If $E$ is infinite, the circle result applies; an open interval just below 1 contains limit points from some fixed offset, so (11) is infinite.

If $E$ is finite its points are rational by forward invariance. Take a common denominator $D$. Along $m=(pq)^n$, let $y_n$ be the centered representative of $D R_m(u)/m\bmod1$. Then $y_n\to0$ and $y_n\equiv pq\,y_{n+1}\bmod1$, hence equality holds eventually. The integers $(pq)^n y_n$ are eventually constant, say $B$. Therefore $Du=B$ at both places, proving rational agreement. No inference about the status of a single prime was used.

For a common rational with $d>1$, $k_m=(s m-A)/d$ for large $m$, with $s$ the positive representative of $A m^{-1}\bmod d$. Over all fixed offsets and recurrent $n$ the residues of $m$ fill $G$: vary $h$ and $n$ in $p^h(pq)^n$. This proves the formula. For uniform divergence, a sequence with $d\to\infty$ and bounded ratios would give a union of finite orbits $(-AG)/d$ on the circle, all missing the same open interval just below 1. Its closure is invariant and infinite since the reduced denominators are unbounded. This contradicts the circle result. The integer case follows directly from $k_m$.

### B3. An ordinary-start criterion on a whole word

[PROVED — PAPER] Let $S$ include 2 and all active primes, adding an odd prime if needed. It can be infinite. At cut $j$ of a legal path test
$$
 u_j=\widehat b_j-3a_j-1,\qquad
 H_q(j)=\Gamma_{2,q}(u_j),\qquad q\in S\setminus\{2\}.        \tag{12}
$$
A word has a fresh L4 start at its stated origin **iff** some legal path has

* $H_q(0)<\infty$ for every such $q$;
* $\liminf_{j\to\infty} H_{q_*}(j)<\infty$ for just **one** fixed such $q_*$.

No uniform bound in the first bullet is required. Testing all primes certifies the point itself. Testing only active primes certifies the word and the tested projection, not the other coordinates.

**Proof.** For an ordinary path all tests give 1. Conversely B2 and the shared 2-coordinate identify the same rational $z_0$ for $\widehat b_0$ throughout $S$. The coordinates continue by the rational recurrence $z_{j+1}=F_j(z_j)$ because each equality is in a field. If any prime has negative order $w$ on $z_0$, its order becomes $2w-v_p(a_jg_j)$ at each step. Thus reduced denominators grow at least as $d_0^{2^j}$, and translation in (12) does not change them. They are coprime to $2q_*$ by integrality there. Uniform divergence in B2 contradicts the second bullet. So $z_0$ is an integer and the translation with the negative-integer exception forces $z_0\ge3a_0+1$. Outside $S$ integer inputs have integral outputs and labels and no head, parity or fee condition. The active coordinates supply all remaining tests, so (1) gives an ordinary greedy path.

For **finite** $S$ there is a tail version: it suffices that each pair separately have finite liminf, even along different subsequences. Once any pair agrees on a rational, agreement persists under the common forward maps. After the last first agreement all coordinates agree on one rational. The same growth argument eliminates its denominator, and at a later finite test the threshold is met. This certifies a fresh tail, not a prescribed backwards extension. For infinite $S$ there need not be a last first agreement.

**Why one-point tests need care.** In the nonpositive model $\widehat b_i=-1$, $a_i=a_0+i$, $g_i=1$, $n_i=1$, $r_i=a_i+1$, every local equation holds. All finite prefixes replay. No positive ordinary start realizes this word: each prime of the first label would persist to a multiple of that prime among later heads. This familiar climb illustrates the sign condition and the strict separation of existence levels (2) and (3). Conversely on any hypothetical ordinary unit-fee periodic path a prime dividing $b_0$ is inactive, and perturbing just that coordinate by a multiple of $p^{v_p(b_0)+1}$ preserves its denominator order forever. All later labels and derivative numerators are units there because $p\nmid r_j$. Thus even exact unshifted $b,n,D$ contents could not identify the **point**. This last observation is conditional on the stated path, not evidence of one.

### B4. A single asymptotic ratio that suffices for a class of paths

[PROVED — PAPER] Consider a bounded row alphabet after discarding any finite transient. Let $S$ consist of 2 and the primes in heads or fees, each occurring there infinitely often. This is automatic on a periodic word with its exact support; 2 occurs on alternate heads. Use a legal path with **finite** $w_{p,j}=v_p(\widehat b_j)$ for $p\in S$. Outside $S$ require the coordinates of one positive rational $z_0>3a_0$ with denominator supported on $S$, propagated as $z_{j+1}=F_j(z_j)$ without reselecting the gaps. This hypothesis constrains only the exterior coordinates, not the active decisions. Put
$$
 B_j=C(\widehat b_j),\quad N_j=C(\widehat n_j),\quad
 h_{p,j}=v_p(z_j),\quad \eta_{p,j}=w_{p,j}-h_{p,j}.
$$
These contents are finite: active labels cannot be zero at a place without producing a zero next denominator; the exterior factors come from positive rationals. Both $\log B_j$ and $\log N_j$ are $\Lambda 2^j+O(1)$ with the **same** $\Lambda>0$, and $g_jB_{j+1}=B_jN_j$. These growth and product laws are automatic. The much finer condition
$$
                         a_j N_j/B_j\longrightarrow 1         \tag{13}
$$
is equivalent to $\eta_{p,j}=0$ at all active places from some time on. When it holds, $z_j=B_j$ eventually and this rational comparison itself becomes a fresh **ordinary greedy tail**. This does not imply equality of the active tuples with their contents.

**Proof.** For either trajectory at $p$, normalize to $x=b/a$ and use $x'=x+x^2/s$, $s=r/a$. If $v_p(x)>\max_j v_p(s_j)$ its order remains constant. If below the minimum its next order is $2v_p(x)-v_p(s_j)<v_p(x)$ at each step and escapes to $-\infty$. Otherwise it stays in a fixed finite interval until the first exit. The integral active denominators cannot escape downwards since the heads are bounded. Hence $w_{p,j}=O(1)$. Each $h_{p,j}$ is bounded or eventually negative with
$$
 h_{p,j+1}=2h_{p,j}-v_p(a_jg_j).
$$
In particular $h_{p,j}=-c_p 2^j+O(1)$ for some $c_p\ge0$, by the bounded-error geometric summation in §2. Since $B_j=z_j\prod_{p\in S}p^{\eta_{p,j}}$ and the real comparison has the same growth proof as (2) with bounded errors, we get the claimed height for $B_j$. The product identity follows place by place and gives the height for $N_j$.

The exact correction factor is
$$
 \frac{a_jN_j}{B_j}=\left(1+\frac{r_j}{z_j}\right)
             \prod_{p\in S}p^{\eta_{p,j+1}-2\eta_{p,j}}.       \tag{14}
$$
The product belongs to a **finite** set because all its exponents are bounded. Thus (13) forces $\eta_{p,j+1}=2\eta_{p,j}$ eventually at each prime. A bounded sequence satisfying this is eventually zero. Suppose instead $h_{p,j}$ escapes. Substitution then gives
$$
                   w_{p,j+1}=2w_{p,j}-v_p(a_jg_j)
$$
at every late row. Any $w_{p,j}=0$ would force all later costs $v_p(a_tg_t)$ zero by nonnegativity, contradicting recurrence. Hence $w_{p,j}>0$ throughout the late tail. The actual row equation now forces $v_p(\widehat b_j+r_j)=w_{p,j}>0$, hence $p\mid r_j$ and $p\mid g_j$ on every such row. For 2 this violates odd fees; for $p\ge3$ it violates (2)'s fee bound on that tail. So escape was impossible.

Conversely eventual zero discrepancies give (13) by (14). They also identify $z_j$ with $B_j$ and $(z_j+r_j)/a_j$ with $N_j$ by the product laws. Thus the latter is odd integral, $(a_j,B_j)=1$ and the gcd fees agree by valuations. The gap inequalities and real threshold now give the asserted greedy tail. Recurrence of all primes in $S$ matters: at a gratuitous extra place the step from zero order to contradiction would be invalid.

For periodic unit-fee words the active $w_{p,j}$ vanish on every legal path. Consequently (13) tests the rational exterior irrespective of the chosen active addresses. Existence of **some** such exterior satisfying (13), given active legality, is equivalent to ordinary realization up to rotation: use the actual seed for necessity and restart at the next desired phase for sufficiency. This is a special-class converse, not a proof that every word has an exterior passing the test.

## 5. Direction C · Testing the fixed word $O$

### C1. The active places and the unresolved alternative

[PROVED — PAPER] Take the phases in the displayed order starting at zero, $r_i=a_{i+1}$ cyclically. Each gap is valid and adjacent heads are coprime. On an infinite path all denominators and labels are units at $S=\{2,11,13\}$ since a factor would persist by $b'=bn$ to a head where it is forbidden. There are no other active places.

[EXACT COMPUTATION] In a four-row block ending at the $p$-head, iterate the first three rows modulo $p$, reject zero, require $b=-r\bmod p$ at the last input, and distinguish branches on which every $D$ is nonzero modulo $p$:

|prime|start phase|simple input residues|other surviving one-digit inputs|
|---:|---:|---|---|
|13|0|4, 11|none|
|13|4|6, 9|none|
|11|2|4, 5|none|
|11|6|1, 3, 6, 8|10|

At 11, starting phase zero at 9 gives 6 at phase one and the required last congruence, with both derivatives units in the numerator. At 2, phase zero takes $13\bmod16$ to odd outputs. At an odd phase with heads $(a,R,c)$, $R=8$ or 16, the odd classes $x\bmod R$ with
$$
                  x(x+R)\equiv a(R-c)\pmod {2R}
$$
are $1,7$ for 8 and $7,9$ for 16.

[PROVED — PAPER] On a simple odd-prime disk every secant numerator is a unit. The block loses one digit, so maps that disk bijectively onto $\mathbb Z_p$: at each precision $k$, inputs in that disk modulo $p^{k+1}$ give distinct outputs modulo $p^k$ by the difference formula, with equal finite cardinalities. The same holds for the two-row entering branch at 11. At 2 the first entering row loses three digits; in each odd-to-odd pair the first secant numerator has order one and the second zero. The congruence guarantees the second label odd. Net loss is $v_2(R)-1$, mapping the indicated disk onto the odds by the same count. Inverting and nesting yields every infinite sequence of these simple branches independently. The extra 10 at 11 is not used; no claim of sufficiency is made for that residue. At 13 the simple list is exhaustive. At other primes arbitrary integral inputs work.

Thus ordinary prefixes exist to every length. At phase zero the fraction of 13-adic inputs following $k$ listed simple blocks (last output unrestricted) is $(2/13)^k$. Any ordinary progression with all sufficiently large admissible terms surviving would contain, after refinement for initial reducedness and parity, points dense in a nonempty 13-adic disk. Closed finite tests would contain that disk for every $k$, impossible. The same argument at another phase can first pass to phase zero: the finite composition is a nonconstant rational polynomial and maps some subdisk onto a disk. To see this choose a point of nonzero derivative, substitute $x+p^h T$ and divide the change by $p^h F'(x)$ for the composition $F$. For sufficiently large $h$ the normalized linear term is $T$ and all higher coefficients vanish modulo $p$, giving a bijection by the finite secant count. This is L3 only.

[PROVED — PAPER] **Attempt at L4.** Compute (12) on the active triples, not on a rational model outside $S$. Exactly one of the following holds for each legal active path:

* From some cut its active coordinates equal those of an ordinary fresh orbit. Both $H_{11}(j)$ and $H_{13}(j)$ are then 1 forever.
* For at least one fixed $q\in\{11,13\}$, $H_q(j)\to\infty$.

Indeed if neither tends to infinity, each has finite liminf and B3 applies. Conversely the first outcome precludes the second. More explicitly, a pair that never agrees on a rational has full circle spectrum at every cut. If both become rational, the common rational either has an escaping denominator or is integral. In the integral case a late finite test gives a fresh start. Continuous failure of the sign/threshold test is already included in the second alternative. An ordinary tail reaches phase zero again; this suffices for existence on the cycle, not for every specified initial point.

**A second L4 attempt: a uniform one-sided test.** In the rational exterior class of B4 on $O$, put $I=\{0,1,2,3,4,6\}$ and $R_j=a_jN_j/B_j$. The following alternative is independent of the size of the comparison seed:

1. The rational comparison becomes an ordinary fresh tail and $R_j\to1$; or
2. there is a **fixed** phase in $I$ at which $R_j>11$ on infinitely many laps.

In particular eventual $R_j\le11$ on just these six phases suffices, with no lower bound or convergence assumed. This is a test on the actual positive rational comparison outside the active primes, not an averaged test over addresses.

**Proof.** Write $h=h_{p,j}$ and $E_{p,j}=2h-h_{p,j+1}$ for the exponent in (14), since active $w$ vanish. For either odd prime $p=11,13$, all late $E_{p,j}$ are nonnegative. Indeed negative order persists forever with $E_{p,j}=v_p(a_j)$. If no negative order occurs, zero orders throughout give the assertion. Once positive away from a $p$-head, the order cannot fall before the next such head. On the entering row $p\mid r$ and $p\nmid a$, so a positive order gains at least one, while a zero order stays zero. On the $p$-head positive order loses exactly one because $p$ occurs just to the first power. Thus positive order persists, and the orders just **after** successive $p$-heads are nondecreasing and bounded by B4. There is no initial $p$-head in phase zero. Eventually each stretch between these cuts gains exactly one on entry and loses exactly one on departure. Even on entry $E=h-1\ge0$. In either nonunit regime, on all sufficiently late $p$-heads $E\ge1$.

If $h_{2,j}$ ever becomes negative, it remains negative and $E_{2,j}=4$ at phases 2 and 4. If it is positive at infinitely many even-head rows, there $r_j$ is odd, so $E_{2,j}=h_{2,j}+v_2(a_j)\ge4$. In either case the nonnegative odd exponents give $R_j\ge16(1+r_j/z_j)>11$ at infinitely many sampled rows. Some fixed phase recurs. Otherwise the 2-order is zero at all late even heads and hence also at odd heads: a positive order at the latter cannot drop before the next even head. If either odd prime is then in a nonunit regime, at the sampled corresponding phase 1 or 3 we have $R_j\ge p(1+r_j/z_j)>11$ eventually. The only remaining case is eventual zero at all three primes, which gives the ordinary tail by B4.

This leaves a concrete obstruction to prove uniformly over $z_0>24$ with denominator supported on $S$. At any prime in a nontrivial reduced denominator, negative order already persists, so in searching for an exception only integer $z_0$ remain. A general exclusion would have to handle every such integer, not just the comparison in C2.

**A short-match family in the second alternative.** This supplies examples not relying on long repetitions. In the 13-block alphabet, use 0 for the smaller residue and 1 for the larger at each phase. Concatenate the binary packets
$$
                       0001\,u_j\,1\,v_j\,1,
$$
where $u_j$ is the parity of the binary digit sum of $j$, and $v_j$ are arbitrary bits. In $u$, equal factors at positive distance $d$ have length $<5d$. Indeed $u_{2n}=u_n$ and $u_{2n+1}=1-u_n$, so there is no constant triple. Any alternating length-five factor would give a constant triple on taking every other symbol. Thus every length-five factor contains an equal adjacent pair, which can start only at an odd index. An odd displacement is impossible for such a match. With even displacement take the longer parity subsequence and halve the displacement; induction gives the bound. In the packets each run of three zeros marks exactly the boundaries. Any match of length at least $5d+16$ includes a complete marker, so $8\mid d$, and contains at least $5d/8$ complete packets, contradicting the bound on $u$. Hence even without the phases the matches are short.

The simple inverse branches distinguish these uncountably many sequences. Discard the countably many whose initial 13-coordinate is algebraic over $\mathbb Q$. Each remaining coordinate stays transcendental under every nonconstant rational polynomial composition. Thus $H_{13}(j)=\infty$ for every $j$, regardless of the 2- and 11-choices. This is an existence construction by deletion, **not** a proof of transcendence of any named binary stream. It separates whole classes of addresses but cannot delete the countable candidates of greatest interest.

[OPEN] The obstruction needed to exclude $O$ is that the second alternative hold on **every** legal active path. The simple inverse disks prove no such assertion. In particular, the short-match bound alone has not established transcendence for these addresses; the deletion above was essential. Neither counting nor density-zero arguments decide the exceptional integer points. For HighExclusion, B3 still works on each word with arbitrarily large heads; replacing infinitely many simultaneous initial tests by independently timed tests is not justified.

### C2. One path with three fates, and a false ordinary reconstruction

[PROVED — PAPER] Choose any of the active paths constructed from simple disks. At all other primes use the rational sequence
$$
       z_0=24292165005,\qquad z_{j+1}=z_j(z_j+r_j)/a_j .
$$
There is no reselection of gaps for these rationals. All denominators are supported on $S$, so the coordinates are legal elsewhere. The positive rationals grow strictly: $z_j/a_j$ obeys the real recurrence of §2. At $S$ the denominator and label valuations are zero. The derivative numerator is an odd-prime unit there and has 2-order 0 on even heads and 1 on odd heads, since $4\mid r$ on the latter. Thus the contents at every row are finite: take the prime-to-$S$ parts of the positive rational numerators of $z_j,(z_j+r_j)/a_j,2z_j+r_j$ in lowest terms, restoring the indicated factor of 2 for $D$. In particular $C(b_{j+1})=C(b_j)C(n_j)$. This is a single infinite path, with a continuum of permissible active choices.

[EXACT COMPUTATION] Directly reselecting least odd labels on the **ordinary** start $8/24292165005$ gives 16 positive rows of $O$ with unit fees. All three contents coincide with the ordinary integers through row 14 inclusive, and $C(b_{15})=b_{15}$. At row 15 the actual label is $110\bmod121$ and prime to 26. Thus $C(n_{15})=n_{15}/11$ and $a_{15} C(n_{15})\ne C(b_{15})+r_{15}$. The denominator at cut 16 has 2,043,003 bits and is divisible by 11. This seed cannot realize the infinite word. The computation is a direct forward check on a previously recorded seed, not a search for longer prefixes.

[PROVED — PAPER] The failure is permanent at the level of ratios, not just at one label. At cut 16 the formal comparison has 11-order one; hence at every later 11-head its order is at least two by the preceding persistence argument. The correction in (14) there has 11-order at least three and takes only finitely many rational values. It stays separated from 1, so $a_jN_j/B_j$ stays separated from 1 on those phases for all sufficiently large $j$. Yet both ordinary log-growth laws in B4 hold. Thus the mixed fates below do not in themselves contradict the growth scale of a fixed start.

[EXACT COMPUTATION] For the **infinite exterior coordinates**, $D_0=48584330021=149\cdot8941\cdot36469$ as an ordinary content. Here is the entire phase-residue trace summarized at selected primes. Indices are absolute, not relative to the hit. Hits are listed before repetition or absorption. A dash for the period means the first zero is at $\mu$. All first hits have depth one.

|$p$|hits|$\mu$|$\ell$|cycle multiplier|order $d$|fate after first hit|
|---:|---|---:|---:|---:|---:|---|
|8941|0|17|256|3367|8940|dormant|
|36469|0|257|624|16291|9117|dormant|
|197|7|14|16|84|28|dormant|
|149|0, 30|33|16|138|148|one more hit, then dormant|
|13921|2|122|–|–|–|label 121, then absorbed|
|19|5|2|8|–|–|hit every 8 rows from 5|
|5851|6|5|280|–|–|hit every 280 rows from 6|

For the four rows with a multiplier, $f=1,e=2$. The verifier composes the period on the entrance disk modulo $p^4$ in degrees zero through three in the displacement; terms of degree at least four vanish there. It checks direct values, multiplier orders and exact valuations, including one more return digit at 197.

[PROVED — PAPER] The modular trace and A3 certify the fates forever. For the first three primes and any starting cut at least 257, the least common phase-preserving lag returning all three coordinates modulo their respective cubes is
$$
 \operatorname{lcm}(256\cdot8940\cdot8941,\,
 624\cdot9117\cdot36469,\,16\cdot28\cdot197)
 =121968310254178093655040.
$$
These are genuine dormant primes of a profinite path with finite contents, not proof of dormancy in an infinite ordinary orbit. Even the exterior coordinates need not be fixed by these contents: replacing the 8941-coordinate at time zero by any element of $z_0+8941^2\mathbb Z_{8941}$ preserves the first depth and every later unit test there. All three content sequences remain unchanged. The example also shows why a single remote derivative echo or a remote absorption cannot simply be assumed away.

## 6. Historical comparison, literature and priority

[PROVED — PAPER] **Internal comparison.** The point of comparison is the following archived material, not an assertion of an exhaustive search of every branch.

|Archive|Used or distinguished here|
|---|---|
|[Initial track B](../../track-B/report.md), [R2-O](../../round2/r2-O/report.md)|Unit versus unrestricted integral survival, and persistent choice factors. A1 follows derivative **layers** through repeated encounters rather than counting surviving choices.|
|[R3-O](../../round3/r3-O/report.md), [R4-O](../../round4/r4-O/report.md), [R4-P](../../round4/r4-P/report.md), [R5-O](../../round5/r5-O/report.md)|Finite replay, minima, non-diagonal contents, cubic carries and the fixed-center issue predate this report. B1–B3 use positive shifts at the same point. B4 converts a limiting ratio to exact recovery under a common rational exterior hypothesis, not from multiplicative transport alone.|
|[R6-O](../../round6/r6-O/report.md), [R7-O](../../round7/r7-O/report.md)|Critical escape, fixed-place height tests, long templates, rejected labels and conditional longer comparisons. A1 uses elementary short-pair packing, **not** unconditional small overlap with each individual remote target.|
|[R8-G](../../round8/r8-G/report.md), [R8-O](../../round8/r8-O/report.md)|The cap-16 reduction, inverse disks and classes excluded at L3 are prior work. No classification under a new cap is used.|
|[R9-O](../../round9/r9-O/report.md), [revised R10-O](../../round10/r10-O/report.md), [R10 audit](../../round10/r10-redteam/report_O.md)|The $O$ seed, simple primes, repetition obstructions, fees, squared comparison, dominant tags and the example on $H$ are inherited. New here relative to these arguments are the window and lifetime laws, the dormant lag test, the simultaneous exterior fates and the two-place separation criterion.|
|[Lab note 01](../../../notes/01-profinite-rigidity.md)|Uses mixed moduli for probabilistic decay near zero. B1 instead starts from one-sided avoidance for one tuple and obtains a logarithmic spike; B2 uses just two prime directions.|

[OPEN] **External scope.** The [Formal Conjectures formulation](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/282.lean) removes used labels. [Pihko (2001), §1](https://www.fq.math.ca/Scanned/39-3/pihko.pdf) poses the odd termination question in a convention allowing initial repetition; [Pihko (2010)](https://www.fq.math.ca/Papers1/48-3/Pihko.pdf) treats prescribed initial climbs. No conclusion depends on transferring a solution between conventions. For the classical circle input see [Han Yu's elementary exposition](https://math-hanyu.github.io/fu_1.pdf) and [A generalization of Furstenberg's Diophantine theorem](https://sites.math.northwestern.edu/~kra/papers/density.pdf). Neither that input nor elementary lifting is claimed as new. The internal $O$ exclusion is not identified as a separate literature-posed conjecture. B1 and B2 are independent results about profinite integers and pairs of completions; the denominator-escape step transfers to quadratic rows with integral shifts and integral divisors, not arbitrary dynamics. Priority for the formulations, proofs and examples here is unverified. No systematic priority review, kernel check or outside audit is claimed.

## 7. Seven-point rigor assessment

[PROVED — PAPER] Each row separates (1) strength, (2) scope, (3) infinite assertion, (4) evidence, (5) gap, (6) relevance and (7) priority.

|Result|1 · strength|2 · scope|3 · infinite assertion|4 · evidence|5 · gap|6 · relevance|7 · priority|
|---|---|---|---|---|---|---|---|
|A1|necessary spacing|uncapped; stronger for finite alphabets|exponential horizon or all time|paper; finite divisibilities checked|one remote use possible|both L4 branches|unverified|
|A2|base-level spacing|finite row alphabets|short gaps forbidden forever for selected bases|paper using rederived tag estimate|no prescribed eventual fate|low and bounded high|unverified|
|A3|exact alternative and lag law|periodic, exterior primes; lift $p\ge5$|permanent nonuse decidable per hit; exact extra-digit time|paper plus finite traces|no compulsory common lag|cost not equivalent to payment|unverified|
|B1|necessary and sufficient content test|all profinite integers|unbounded exceptional shifts if nondiagonal|paper; finite anchor examples|tests more than observed contents|point versus word|unverified|
|B2|rational classification|any two different primes|full circle or rational orbit; uniform denominator escape|paper with classical input; finite group checks|no effective onset claimed|transferable separation|application unverified|
|B3|equivalence|arbitrary legal words|one rational agreement time plus one repeated bound|paper|existence of the required path|both L4 branches|unverified|
|B4|ratio iff eventual recovery|bounded recurrent support, rational exterior, finite active orders|correct leading height automatic; ordinary tail from (13)|paper plus finite ratio identities|not all exterior tuples|both bounded regimes|unverified|
|C1|two dichotomies and address exclusions|one fixed $O$|one pair diverges or an ordinary tail exists|paper with finite disks|all exceptional rational candidates|CycleExclusion not closed|unverified|
|C2|countermodel to unshifted inference|one word, many points|three distinct long-term fates together|paper plus exact residues and valuations|not an infinite ordinary start|calibrates A and B|unverified|

## 8. Round 12 decisions and reproduction

[OPEN] **Go:** For $O$, test whether the interlocking of the actual quadratic maps forces late shift spikes at one fixed pair on *every* path. A sufficient target is that for each path one pair, for every $K$, at every sufficiently late cut admits some fixed offset $h$ with infinitely many $n$ giving $k_m<m/K$. The offset may depend on the cut and $K$. A single compatible path with bounded subsequences at both pairs would instead imply an ordinary tail. The alternative target is $a_jN_j/B_j>11$ infinitely often on a sampled phase for each $z_0>24$ in C1; the uniform threshold, unlike a seed-dependent error, is known. For unbounded paths, seek a mechanism forcing two charges on the same surviving layers inside a remote short window, or a common excessive return demand as in (9) where a periodic segment warrants it. The packing and lag bounds alone do not produce those demands.

[OPEN] **Stop:** No local ban on hits, constant optimization, period or support sweeps, higher head cutoff, or additional prefix-depth search. Do not count lower-order reuse as a full-layer return, infer an L4 obstruction from a countable exception, or infer a fixed integer from finite contents and correct valuations on every unshifted row.

[EXACT COMPUTATION] From the lab root:

~~~sh
python3 -B theory-exploration/round11/r11-O/verify_r11_o.py
~~~

Observed exit status **0**. Last line: `[EXACT COMPUTATION] PASS (finite controls only)`. The script uses standard-library integers and `Fraction` and rejects optimized mode. It checks 681 distinct starts, 2,185 rows including 610 paid rows and 1,952 nonempty finite packs, the fixed $O$ disks, seed and sampled-phase inequalities, seven exterior traces, the simultaneous lag, 540 one-sided controls, 4,140 rational group checks, 40 rational exterior rows (8 even and 11 odd threshold checks) and 2,048 coded bits. It does not certify any limit, infinite lifting argument, asymptotic estimate or exclusion by extrapolation.

## Revision history (post-R11-RT-O)

Corrected B2 to allow $h=h(K)$: $u=\sum_{i\ge0}6^{i^2}$ refutes the every-offset reading at $h=0$. Limited the short-match claim to what the bound establishes. Removed the duplicate (9, 67); distinct starts / rows / paid rows / nonempty packs: **681 / 2185 / 610 / 1952**.
