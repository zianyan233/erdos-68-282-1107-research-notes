SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R13-F · The price of missing a square-greedy reset

## 1. Hard Gate Verdict

**[PROVED — PAPER] PASS — X, including unbounded lifts.** On a single infinite rational square-greedy history, at a fixed cleared LCM scale:

* Infinitely many triples $V_i=V_{i+1}=V_{i+2}$, **with no bound on their common values**, force
  $\limsup \log M_j/\log n_j\ge 1+1/15$. Arbitrarily long constant runs force at least $1+2/9$. The latter exponent is attained asymptotically **at the forced exit cut** in a variable-entry finite family. It is not a claim of a sharp global limsup.
* Even without equal lifts: if $M_j=n_j^{1+o(1)}$, then at **every** sufficiently late adjacent equality of square classes $[R_i]=[R_{i+1}]$,
  $$\frac{\log n_{i+1}}{\log n_i}\le\frac85+o(1).$$
  Neither of the two exact reset moves in §2 can occur there. The class may change between observations. Infinitely many such class matches with $n_{i+1}\ge n_i^{5/3}$, or infinitely many exact moves, already force a positive exponent excess of at least $1/20000$.

The new step is to bound how much of the **actual rounding error** can disappear in the next LCM cancellation. A resultant calculation leaves two exceptional moves; after a repeat a second calculation is essential. A dyadic count then prevents an infinite succession of exceptions. No uniformity in a moving field is needed. The integral case gives a much larger price and an exact reset schedule.

**[OPEN]** Neither a universal exponent excess nor a ban on all returns to bounded lifts follows. A history can in principle pay repeatedly. No ordinary infinite example, solution of either original problem, or result on HighExclusion is claimed.

Comparison is with the supplied [R12-X](../../round12/r12-X/report.md) §§4–6 (revised), [R12-F](../../round12/r12-F/report.md) X12/O12 and [R12-O](../../round12/r12-O/report.md) A–D (revised), not a priority claim. X §5's finite-menu escape allows different classes at each observed run and arbitrary intervening large lifts; it gives neither this timed burst nor this exponent. X12 requires a three-block rate/sign pattern. Here there is no prime avoidance, rate hypothesis or bound on the gaps **between** observations.

## 2. One history and two exceptional moves

**[PROVED — PAPER]** Use a strict ordinary suffix, $n_0\ge8$, $P_i=\sum_{k<i}n_k^{-2}$, $R_i=\xi-P_i$, $x_i=R_i^{-1/2}$, $n_i-1<x_i<n_i$. Fix $D$ with the reduced denominator of $\xi$ dividing $D^2$. Set $M_i=\operatorname{lcm}(D,n_0,\ldots,n_{i-1})$, $V_i=M_i^2 R_i\in\mathbb Z_{>0}$. The statements about limiting exponents also hold for measuring $M$ with any other fixed seed: the two LCMs differ by bounded factors. The lift hypotheses themselves use the indicated scale.

Use unprimed, primed and double-primed quantities at $i,i+1,i+2$, with $n=n_i$, $N=n_{i+1}$. Define
$$
 Q=\sqrt{R_i/R_{i+1}}=\frac n{\sqrt{n^2-x_i^2}},\qquad
 \lambda=n/Q,\qquad x'^2=n^2(Q^2-1).
$$
Thus $Q^2>n/2$, $\lambda<2Q$ and $N\sim nQ$. Roots tend to infinity by these bounds. A **match** means $Q$ rational, equivalently equality of the two rational square classes. With $t=n/\gcd(n,M)$ one has $Q=t\sqrt{V/V'}$ and $\lambda=\gcd(n,M)\sqrt{V'/V}$. No symbol for a residual minimum denominator is used for a lifted numerator.

The two exact moves are
$$
\begin{array}{c|c|c|c}
 & N & Q' & \lambda'\\ \hline
 \mathrm{D}\text{ (double)} & Y=\lambda(2Q^2-1)/2 & 2Q^2-1 & \lambda/2\\
 \mathrm{R}\text{ (repeat)} & nQ & Q & \lambda Q=n
\end{array}                                                     \tag{1}
$$
They follow by computing $N^2-x'^2$; they preserve rationality of $Q$. R requires $\lambda<2$, since $nQ-x'=n/(Q+\sqrt{Q^2-1})>\lambda/2$. In particular two consecutive R moves are impossible. The crucial approximation is **one-sided**:
$$
 0<Y-x'=\frac{\lambda}{2(Q+\sqrt{Q^2-1})^2}<1/Q .              \tag{2}
$$
A small positive difference from an integer and a small negative one are not interchangeable.

### Exact cancellation and a price independent of the rest of the history

**[PROVED — PAPER]** At a match write $Q=u/v$, $\lambda=r/s$ in lowest positive terms. Put
$$
 h=2sv^2 N-r(2u^2-v^2),\quad J=\gcd(N^2,n^2(u^2-v^2)),\quad
 E=N^2-x'^2.
$$
With $d=\gcd(N,M')$ the **exact** exit bill and its lower bound are
$$
 V''=\frac{V'E}{d^2}\ \ge\ \frac{E}{J}.                         \tag{3}
$$
Indeed $v^2 M'^2=V'n^2(u^2-v^2)$, so $d^2\mid V'J$. A large history factor in $V'$ cannot evade (3). The LCM update giving the equality uses the actual $d$, not a chosen divisor.

If $2sv^2<Q$, (2) gives $0\le h<2sv^2$. Zero is D and $h=rv^2$ is R. Otherwise, for $h>0$,
$$
 E\ge N/(2sv^2),\qquad
 J\le h^2(h-rv^2)^2(h+rv^2)^2.                                  \tag{4}
$$
For the first bound use $N-x'> N-Y$. For the second, $n\mid ru$, $\gcd(N,r)\mid h$ and $\gcd(N,u)\mid h-rv^2$. Modulo $u^2-v^2$ one has $2sv^2 N\equiv h+rv^2$, so $\gcd(N^2,u^2-v^2)\mid(h+rv^2)^2$. Multiply the bounds, without assuming coprimality between the factors of $J$. In particular a cheap exit needs **both** a large enough parameter and enough actual common divisors. The possible negative $h$ at small heights is not suppressed in the verifier.

## 3. A finite obstruction for moving classes

**[PROVED — PAPER]** Take $\eta=1/10000$. Call a cut light if $V_i\le n_i^\eta$. We prove: on any all-light tail, every sufficiently late match has $\lambda>Q^{0.55}$ and neither move (1) occurs. All decimal exponents here are exact rationals. The proof uses only the light cuts in a finite forward interval described below.

### 3.1. Ordinary exit and the exceptional second calculation

At a late match with the next three cuts and itself light, use $C=Q^{1/100}$. Then
$$
 s,v,V'',V'''\le C,\qquad \lambda\ge1/C.
$$
Indeed when $V/V'$ is a rational square its reduced square root has numerator at most $\sqrt V$ and denominator at most $\sqrt{V'}$. Hence $s\le\sqrt V$, $v\le\sqrt{V'}$. Also $Q\le n\sqrt V$, $N\le n^{2.01}$ eventually, and iterating gives $n_{i+3}\le (2Q^2)^{2.01^3}\le Q^{18}$ eventually. In particular $2sv^2<Q$. From (3)–(4), off D and R,
$$
 J\le324r^4 C^{18},\qquad
 V''\ge\frac{Q^2}{1296\lambda^3 C^{25}}.                       \tag{5}
$$
Here $h<2C^3$, $|h\pm rv^2|\le3r C^3$, $N\ge\lambda Q^2/2$ and $r\le\lambda C$. Thus $V''\le C$ forces $\lambda^3\ge Q^2/(1296C^{26})$, more than enough.

After R one cannot apply (5) with the old small numerator: the new $\lambda'=n$ can be large. Instead write $L=n_{i+2}$ and use **unreduced** $ru,sv$ for $\lambda'$. Put
$$
 k=2sv^3 L-ru(2u^2-v^2),\qquad A=\gcd(L^2,N^2(u^2-v^2)).
$$
By (2) at this next match, $0\le k<2sv^3\le2C^4$. Suppose $k>0$. Now $r<2s$, $N\mid ru^2$, and
$$
 \gcd(L,N)\le r k^2\le8C^9,\qquad
 2sv^3 L\equiv k+ruv^2\bmod (u^2-v^2).
$$
The first bound uses $\gcd(L,u)\mid k$. Multiply the last congruence by $k-ruv^2$. Unless $k=rv^3$, this gives
$$
 \gcd(L^2,u^2-v^2)\le (k^2-r^2v^6)^2\le64 C^{16}.
$$
In the exceptional case the residue is $rv^2(u+v)$; hence
$$
 \gcd(L^2,u^2-v^2)\le (rv^2)^2 (u+v)\gcd(u+v,u-v)
 \le (rv^2)^2\,2v(u+v)\le16 C^8 Q .
$$
Here one factor $u+v$ can really survive. In either case $A\le4096 C^{34} Q$. Applying (3) one step later gives
$$
 V'''\ge L/(2sv^3 A)\ge Q^2/(16384 C^{39})>C
$$
eventually, since $L\ge\lambda Q^3/2$. Thus **R must be followed by D** on a light tail. The exceptional factor above is the source of the weaker exit exponent in the Pell example, not a reason to ignore that case.

### 3.2. Why the exceptions cannot be chained

If a late match on that tail has $\lambda\le Q^{0.55}$ it must take D or RD. Either block ends at $\widetilde Q=2Q^2-1$ with $\widetilde\lambda<Q$ (use $\lambda<2$ for RD), so the low-parameter test applies anew. Even an initial D from *above* the threshold gives $\widetilde\lambda<Q$. Starting with either exact move or a low parameter would therefore force these blocks forever.

After the first block, $v_2(Q)\le0$: for rational $z$ integral at 2, $2z^2-1$ is odd, and otherwise its order is $1+2v_2(z)<0$. From then on $v_2(\lambda)=v_2(n)-v_2(Q)\ge0$. R adds $v_2(Q)\le0$ to this reserve, D subtracts one. This is impossible indefinitely. More precisely, let $w=v_2(\lambda)$ **just after the first block**. At most $w$ further blocks can finish. Testing one more needs at most three cuts beyond its start, by §3.1. Thus from a sufficiently large triggering cut $i$ with the first block realized, lightness through $i+2+2w+3$ is impossible on an infinite orbit. If the first block fails, one of the first four cuts already fails the light test. The argument never assumes a uniform bound for the initial reserve. It applies while the actual trajectory continues strictly.

This proves the light-tail assertion. Since $M_i=x_i\sqrt{V_i}$, infinitely many failures of lightness yield the stated $1+\eta/2$ bound. For $N\ge n^{5/3}$ we have $Q\ge (n^{5/3}-1)/n$ and hence $\lambda\le Q^{1/2+o(1)}$. Finally in the subpower case use $C=\max(2,s,v,V'',V''')=Q^{o(1)}$ in (5), now that both exceptions are excluded. This gives $\lambda\ge Q^{2/3-o(1)}$, $n=\lambda Q\ge Q^{5/3-o(1)}$ and $N\sim nQ$, as claimed. Equivalently, at these matches $\gcd(M,n)\ge n^{2/5-o(1)}$ by the formula for $\lambda$. There is no assertion that matches must occur.

## 4. Exact schedule and stronger prices for integral alignments

**[PROVED — PAPER]** Say a cut is aligned if $Q=t_*\in\mathbb Z$, $\lambda=g\in\mathbb Z$. In this section write $T=t_*$, **not** necessarily the LCM multiplier $t$. Thus
$$
 x=g\sqrt{T^2-1},\quad n=gT,\quad T\ge2,\quad 1\le g<2T .
$$
Conversely these data give the strict choice since $g<T+\sqrt{T^2-1}$. Any equal-lift edge $V=V'$ is aligned by §2. Even when $V$ changes, $g\mid M$ follows from $M^2=g^2(T^2-1)V$, so $V'=V(g/\gcd(n,M))^2\le V$.

The next root is exactly
$$
 N=\left\lceil g(2T^2-1)/2\right\rceil .
$$
In fact $Y-x'=g/[2(T+\sqrt{T^2-1})^2]<1/2$. It follows that even $g$ takes D and $g=1$ takes R. For odd $g>1$ the next cut is **never aligned**, and the subtraction at $N$ has the following price:
$$
 a=(g-1)/2,\quad N=gT^2-a,\quad E=gT^2+a^2,\quad
 J=\gcd(a,T)^2\gcd((a+1)^2,T^2-1),\qquad
 V''\ge E/J\ge16T^2/g^3.                                      \tag{6}
$$
Indeed $\gcd(N,g)=1$, $\gcd(N,T)=\gcd(a,T)$ and $N\equiv a+1\bmod(T^2-1)$. After discarding $g^2$ the two factors in $J$ are coprime. Use $a^2(a+1)^2<g^4/16$. This is a lower bound, not a claim that every exit saturates (3).

### 4.1. No other continuation of the alignment

Here is an elementary proof to rule out a switch of Pell parameter, including at small heights. Write $T^2-1=d_0 b^2$ with $d_0>1$ squarefree. If the next cut is aligned with parameters $S,G$, then
$$
 G S=N,\qquad G^2(S^2-1)=g^2 T^2(T^2-1).
$$
Thus $S^2-1$ has the same squarefree part. Write
$s_j+b_j\sqrt{d_0}=\epsilon^j$, where $\epsilon>1$ is the smallest norm-one unit of the form $s+b\sqrt{d_0}$ with positive integers $s,b$. It exists since $T$ supplies one; dividing any solution by the appropriate power gives an integral norm-one element in $[1,\epsilon)$, necessarily 1 by minimality (the conjugate is its reciprocal). So $T=s_m,S=s_l$ for positive indices. For odd $g$,
$$
 2G b_l=g b_{2m},\quad 2G s_l=g s_{2m}+1,\qquad
 b_l=g b_{2m-l}.
$$
The last identity follows by subtraction using the inverse unit. Hence $z=2m-l>0$ and $z\mid l$: reducing the addition formula for $b_l$ modulo $b_z$ leaves $s_z^{\lfloor l/z\rfloor}b_{l\bmod z}$, and $s_z$ is coprime to $b_z$ while $b_j$ increases strictly from $b_0=0$.

If $l=z$ then $g=1$; if $l=2z$ then $g=2s_z$ is even. For $l\ge3z$, $l\ge3m/2$, $z\le m/2$, and
$$
 g\ge\frac{\epsilon^{3m/2}-\epsilon^{-3m/2}}
              {\epsilon^{m/2}-\epsilon^{-m/2}}
   =2T+1 ,
$$
impossible. This proves the assertion. The argument uses a different quadratic unit group at each cut if necessary, with no theorem requiring a common field.

### 4.2. Price per run, including the repeat

At $g=2^r h$ with $h$ odd and $r\ge1$, exactly $r$ doubles lead to odd parameter $h$ and a new value $T$ obtained by iterating $z\mapsto2z^2-1$ from the initial $T_0$. Now $T$ is odd and $h<T_0$.

* If $h>1$, the run stops at this alignment. We have $h^2\le T$, so (6) gives $V''\ge16\sqrt T\ge N^{1/5}$ since $N\le T^{5/2}$. If $r\to\infty$, $\log h/\log T\le 2^{-r}$, giving $V''\ge N^{1-o(1)}$.
* If $h=1$, R is compulsory and produces the alignment $(T,T)$ in the order $(T,g)$. At this last alignment use (6) with $g=T$. Then $\gcd(a,T)=1$ and
  $\gcd(((T+1)/2)^2,T^2-1)\le2(T+1)$, by bounding it by $\gcd((T+1)^2,(T+1)(T-1))$. Hence $V''\ge T^2/3\ge N^{2/3}/3$.
* If the **initial** $g=1$, first repeat. For odd $T_0$ this gives the preceding $(T,T)$ exit; for even $T_0$ begin the even case with $g=T_0$. This includes powers of two and does not license another infinite supply of repeats.

Here and in the following, $N,V''$ are taken relative to the **last** aligned cut. Thus every pair of successive alignments costs at least $N^{1/5}/3$ at the specified exit. At an odd exit $E=N+a+a^2\asymp N$ uniformly ($g<2T$), so $x''=N\sqrt{N^2/E-1}\asymp N^{3/2}$ at large exits. Consequently $\log M''/\log n''=1+\log V''/(2\log n'')+o(1)$. Infinitely many aligned pairs give unbounded exit indices since each schedule ends. Arbitrarily long alignment runs require unbounded numbers of doubles since at most two repeats can occur. These facts prove the two stronger exponents in §1. They hold in particular for constant-lift runs; no equality is imposed on lifts **after** the observed trigger.

### 4.3. What a genuine refill costs

**[PROVED — PAPER]** For $V=2$ and $T_0^2-2b_0^2=1$, take $M=2b_0\,2^r$, $1\le r$, $2^r<2T_0$, $2^rT_0\ge8$. Each double keeps the lift at 2 since $\gcd(T_0,2b_0)=1$ and the new Pell parameters are $(2T_0^2-1,2T_0 b_0)$, with the same coprimality at every step. At $g=1$ write the parameters as $T,b$; then $M=2b$. The next two roots are $T,T^2$, taking $M$ to $2bT^2$ with both lifts still 2. The next root and lift are exactly
$$
 N=T^3-(T-1)/2,\qquad V_{\rm out}=4T^2-3T+1 .                     \tag{7}
$$
In fact $T\equiv1\bmod4$, $N$ odd, $V'=2$ at the last alignment, and $d^2=\gcd(N^2,2T^4(T^2-1))=J=(T+1)/2$ by (6) since $(T+1)/2$ is odd. Use $E=(T+1)(4T^2-3T+1)/4$ in (3). Thus the exponent at this cut tends to $1+2/9$. Taking larger initial Pell solutions by squaring allows arbitrarily large $r$; these are **different** entries.

This entire segment through $N$ leaves $w=v_2(M)$ unchanged. The initial doubles halve the free parameter while doubling the Pell index; the two repeat-related roots and $N$ are odd. In particular a new run with $V=2$ and $r'$ initial doubles requires $v_2(M_{\rm new})\ge r'+2$ since its Pell $b$ is even. A long run may use previously available depth; it need not set a record.

**[PROVED — PAPER] Additional payment at every record refill.** Between any two cuts $a<b$ with $V_a,V_b\equiv2\bmod8$ and $w_b=v_2(M_b)>w_a$, the actual root orders must satisfy
$$
 \#\{j:v_2(n_j)=w_b\}+4\#\{j:v_2(n_j)=w_b-1\}
 \equiv6\bmod8,\qquad a\le j<b .                               \tag{8}
$$
Indeed the sum of $(M_b/n_j)^2$ equals $(M_b/M_a)^2 V_a-V_b$. An increase requires at least one maximum, so at least two maxima and at least three rows are needed, with orders $(w_b,w_b,w_b-1)$ in some order in the three-row case. For a refill after (7) take $a$ immediately **before** $N$. Since $N$ is odd and $w_a\ge3$, all the required rows are strictly **after** $N$. This obstruction is additional to the size bill (7). Across disjoint record intervals the rows charged are disjoint; the total increase in $w$ is at least the sum of the increments (with equality when $w$ is constant on the intervening gaps, as for successive pure-run records). In particular repeated pure runs of unbounded lengths on one history would entail infinitely many separate size payments and infinitely many such record payments (take successive record run entries).

**[OPEN]** This is not a strictly decreasing global reserve. We do not add the $r$'s as if LCM powers had been destroyed. The same $w$ may support a later short run, and (8) has no upper deadline. The theorem rules out endless *lossless* recycling in the specified regimes, not repeated paid recovery.

## 5. Stress tests and evidence boundaries

|Control|What the test distinguishes|
|---|---|
|R12-X §4.4, fixed real word|[REFUTED] A unit-cost cell on a density-one set need not carry the old lift. At each separator the old $2/M^2$ prescribes $s$, not $2^{2i+5}s$. The new LCM fails the old edge. [EXACT COMPUTATION] Both separators 3 and 8 among 13 roots miss it. The high cost here is a change of origin, not an example paying (7) on one origin.|
|Ordinary Pell and other rational prefixes|[EXACT COMPUTATION] At $D=192$, $\xi=2/D^2$, the first six lifts are 2, then $3145168096063177073439746$. The repeat is real. Checking only the first failed double would stop too early. The script checks (7) at 22 entries and also steps through $1/50,1/101,1/147,1/257$.|
|R12-F X12|[EXACT COMPUTATION] The two mod-5 orientations separately die by edge three. A midpoint in the ten-root $3,7,3$ test pays its residual denominator price but has **zero** adjacent class matches among the ten subtractions. Conversely the pure Pell proof never uses X12's rate pattern. The mechanisms test different conditions.|
|R12-F O12|[PROVED — PAPER] A reserved choice discards a specified old rational because its 13-unit denominator cannot identify two distinct disks. This is not (3): there is no square-root rounding coordinate on that tree. [EXACT COMPUTATION] Both reserved siblings for each initial choice are separated modulo 169, also after multiplication by each nonzero residue 1–12. Not a rerun of the infinite controller.|
|R11-O C2, $24292165005$|[EXACT COMPUTATION] Direct least-odd selection, not prescribed-map continuation, gives unit fees on zero-based rows 0–15; row 16 still gives the prescribed gap but fee 11. This tests ordinary rows, not infinite active admissibility or the number of rows admitting an infinite local extension.|
|R12-O D3–D4|[PROVED — PAPER] With their mixed comparison $N=U+rV$, $aN>U+r$ even though the exterior updates multiplicatively. Thus replacing the exact additive identity by contents would be invalid before attempting any reset test. [EXACT COMPUTATION] The 1,240-bit loop passes size, congruence and neighbor tests; a nonintegral comparison fails that identity throughout one lap. Separately the three reference pilots give the joint cube lag below. The finite loop is **not** asserted to satisfy D4's extra pilot congruences.|

For the pilots the verifier iterates at the cycle entrance modulo $p^3$, retaining constant, linear and quadratic coefficients of the displacement. Higher terms vanish on inputs divisible by $p$. It checks order one at the period and order two at the period times the derivative order; the latter return has derivative one modulo $p$, so repeating it advances a nonzero multiple of $p^2$ additively modulo $p^3$. This explains the final factor $p$ in each lag. It supplies no ordinary deadline.

### External-dependency reliability

|Input|Reliability / hypotheses|Use|
|---|---|---|
|Integer divisibility, real inequalities, quadratic units|Elementary; the needed unit parametrization and divisibility are proved in §4.1 for the individual positive nonsquare $d_0$.|All new paper results are self-contained for strict ordinary square suffixes with one fixed clearing seed. No external research theorem required.|
|R12-X, R12-F, R12-O, relative links above|Internal reports, not treated as peer-reviewed. Revised inputs used for definitions, comparison and controls; finite checks independently implemented here.|No invocation of R12-X's fixed-field Subspace Theorem step, or of an infinite result inferred from a verifier.|
|EffectiveSubspace.lean (ES)|[CONDITIONAL — ES] Unrefereed and not independently verified here. R12-O B and its ES-dependent D consequences retain that qualification.|Not used, including in the control tests.|
|Python standard library|[EXACT COMPUTATION] Integer operations and exact fractions with assertions enabled.|Finite evidence only; no proof assistant, external priority review or referee verification.|

## 6. Classification and Round 13 question G

|Tier|Status|Scope|
|---|---|---|
|1. Full resolution|[OPEN]|Neither termination problem decided.|
|2. Closing a full branch|[OPEN]|Not the full unbounded-LCM or subpower branch; no L4 or HighExclusion decision.|
|3. Specific family|[PROVED — PAPER]|Excludes infinitely many aligned pairs below the $1+1/15$ limsup threshold, arbitrarily long runs below $1+2/9$, and repeated fast matches or exact moves below $1+1/20000$.|
|4. New necessary condition|[PROVED — PAPER]|Moving-class $8/5$ bound, two-factor cancellation test, timed burst (6)–(7) and record-refill constraint (8).|
|5. Equivalence|[PROVED — PAPER]|Local only: at an integral alignment the next cut is aligned iff $g$ is even or 1. No global rationality criterion.|
|6. Finite calculation|[EXACT COMPUTATION]|The controls in §5 and parameter sweeps below. No infinite inference.|

**G — qualified yes within X, not demonstrated across X and O.** The transferable part is to clear the rounding discrepancy against **both** possible sources of cancellation, then recompute it after an exceptional move rather than declaring the exception free. This works for rational nonintegral ratios with moving classes as well as integral Pell alignments. The two uses of the same calculation require different bounds, as the surviving $u+v$ shows. No such second-step divisibility estimate has been derived for an endogenous Odd address. The finite replay and mixed exterior controls explain why a common origin cannot be inferred from precision or content alone.

**[OPEN] Exact stopping point.** At nonexceptional matches with large $\lambda$, (4) allows sufficiently large simultaneous common factors; at class changes $Q$ is irrational and there is no rational grid for $h$. Neither the supply of matches nor an upper bound on the time allowed to rebuild the record is proved. Adding a potential that simply sums peak sizes would count the same LCM layers repeatedly.

## 7. Reproduction

[EXACT COMPUTATION] From the lab root:

~~~sh
python3 -B theory-exploration/round13/r13-F/verify_r13_f.py
~~~

The nonintegral sweep takes coprime $3\le u\le55$, $2\le v<u$, $8\le n\le35$ with strict initial cell, skipping termination at the next subtraction. It builds a cleared rational entry from $x^2=n^2(1-1/Q^2)$. Signs denote the sign of $h$ off the moves (after strict R, $k \ge 0$ unconditionally, so only negative $h$ occurs and illustrates the need for the grid-size test $2sv^2 < Q$). The integral sweep takes $3\le T_0\le80$, $1\le g_0<2T_0$, $g_0T_0\ge8$ and uses $M=g_0(T_0^2-1)$, $V=T_0^2-1$. These are separate finite entries, not one infinite orbit.

Observed exit **0**, stdout:

~~~text
nonintegral Q: {'+': 6239, 'D': 7, '-': 166, 'RD': 157, 'R+': 371}
integral starts/exits, repeats: 6390 508
Pell exits: 22 D=192: [2, 2, 2, 2, 2, 2, 3145168096063177073439746]
real word: old lift misses separators [3, 8]
X12: finite price > 1, matches: 0
X12: both signs blocked; other ordinary square rows: 32
O12: distinct children; C2: 16 ordinary rows, then fee 11
D3 loop bits: 1240 D4 pilot cube lag: 121968310254178093655040
[EXACT COMPUTATION] R13-F PASS (finite checks only)
~~~
