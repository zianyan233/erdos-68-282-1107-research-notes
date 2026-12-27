SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R18-X | A uniform bound on revisits to a moving pair

**Internal paper argument.** No finite menu hypothesis. No lower bound on how often the orbit is light. This is about necessary conditions for a counterexample to square greedy termination.

## 1. Statement and scope

Use the strict infinite suffix of [R14-X §1](../../round14/r14-X/report.md). With rational starting remainder $\xi$, take a fixed positive integer $D$ clearing its denominator by $D^2$, and write
$$
 R_i=\xi-\sum_{j<i}n_j^{-2},\quad n_i=\lceil R_i^{-1/2}\rceil,\quad
 M_i=\operatorname{lcm}(D,n_0,\ldots,n_{i-1}),\quad V_i=M_i^2R_i,\quad L_i=\log n_i.
$$
Indeed after removing 1 when required, taking everything from 2 would overspend in the original windows. A last skipped root $a\ge2$ would leave less than $a^{-2}$ but require at least $1/(a+1)$ by integration. After a sufficiently late skip the ordinary ceiling applies and persists by the growth estimate below. An exact endpoint would terminate.

Let $\eta=10^{-14}$, $C=10^{4000000}$. A start $i$ qualifies if $L_i\ge10^{16}$ and $V_j\le n_j^\eta$ for $i\le j\le i+2$.

**Pair theorem.** For **each** ordered pair $A,B$ of distinct nonidentity positive rational square classes there are fewer than $C$ qualifying starts with $([R_i],[R_{i+1}])=(A,B)$ on the entire suffix. Intervening starts need not qualify. The constant and onset in root height are independent of the pair, seed and trajectory.

**Consequence.** Suppose $\limsup\log M_i/L_i<1+10^{-15}$, in particular if $M_i=n_i^{1+o(1)}$. For every sufficiently late window of $W$ states, write $D_W$ for its number of different classes and $r_W$ for their rank over $\mathbb F_2$. Then
$$
 \lfloor(W-1)/2\rfloor\le C D_W(D_W-1)
 \le C(2^{r_W}-1)(2^{r_W}-2).
$$
Thus $D_W=\Omega(\sqrt W)$ and $r_W\ge\tfrac12\log_2 W-O(1)$, uniformly in the window location. In particular $r_W\le2$ forces $W\le12C+2$; this does **not** exclude an individual 63-state window. The window conclusion imports the equal-triple trigger in [R13-X §§1,5.5](../../round13/r13-X/report.md); the pair theorem does not.

## 2. Local budget

Write $n=n_i,m=n_{i+1},L=L_i$, primes for next starts and $V,U,Z$ for the three lifts. With $x=M/\sqrt V$, $n-1<x<n$, the next remainder is less than $4/n^3$ for $n\ge8$, so $m>n^{3/2}/2$ and $L_{i+1}>1.49L$ at these heights. Put $g=(M,n),s=M/g,t=n/g$. Then
$$
 M'=gst=ns,\quad U=t^2V-s^2,\quad g^2 U/V=n^2-x^2<2n,\quad
 m\le M'\le n^2\sqrt V .
$$
Here $M\ge n$ since it is integral and $V\ge1$. At qualifying starts $\log m\le(2+\eta/2)L$, $\log U\le 2.1\eta L,\log Z\le5\eta L$. Since $s'\mid gst$ and $s'>(m-1)/\sqrt{2m}$ by the next gap bound,
$$
 J=(st,s')\ge s'/g\ge n^{1/4}/(8\sqrt V).
$$

Represent $A,B$ by squarefree integers. Fix this pair and $K=\mathbb Q(\sqrt A,\sqrt B)$, totally real of degree four. Use local absolute values with local degree over global degree in the exponent, so products need no additional weights. Let $h$ be log projective max height, scalar height meaning $h(1:a)$. Write
$$
 u=(n+x)/(n-x),\quad X=u^2,\quad Y=u'.
$$
Each conjugation independently preserves or inverts $X,Y$. Their ordinary positive-embedding logs are in $(0,5L)$ by $2n-1<u<4n^2V$ and its shift. Define
$$
 \mathcal B=\sum_{v\ {\rm finite}}(|\log|X|_v|+|\log|Y|_v|),\qquad
 G=\sum_{v\ {\rm finite}}\max(0,-\log\max(|X-1|_v,|Y-1|_v)).
$$
The identities
$$
 u+u^{-1}=2+4s^2/U,\quad
 (X-1)^2/X=16V(st)^2/U^2,\quad (Y-1)^2/Y=4(s')^2/Z
$$
give $\mathcal B\le2\log U+\log Z\le10\eta L$ (a nonunit has trace with pole of its absolute order), and
$G\ge\log J-\log U-\frac12\log Z\ge .24L$.
Indeed positive order on a right-hand side forces the corresponding variable to be a unit; the order is then twice that of its difference from 1. Negative lower bounds cost nothing.

Take the grid $\mathcal T=(X^aY^b)_{0\le a,b\le40}$, including 1. Its entries are distinct by the independent flips. Its projective height is at most $40(5L+\mathcal B)<320L$ by the archimedean signs. For distinct entries $T,T'$,
$$
 h(T/T')\ge G,\qquad \sum_{v\mid\infty}\log^+|T/T'|_v\ge G-40\mathcal B.
$$
At the common positive orders, any integral powers, also negative ones, preserve congruence to 1. Apply the product formula to $T/T'-1\ne0$; at all other places use the max bound (even at infinity since **all conjugates are positive**). The finite positive part of the ratio costs at most $40\mathcal B$.

## 3. A uniform cover with rounded weights

Use [Evertse–Ferretti, Annals 177 (2013), Thm 2.1, (2.4)–(2.18)](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=8) in dimension $2\le d\le1680$. At finite places use coordinate forms and zero weights; at each real place use a unimodular integer basis of forms with entries $0,\pm1$. The union has at most $5d< R_*=10000$ members. Their determinant product is 1; the product of the local maximum absolute minors over the union is at most $d!$. For real weights of sum zero locally and sum of local maxima at most 1, take $\delta=10^{-7}, Q=\exp(1000L)$. This exceeds both $(d!)^{1/R_*}$ and $d^{1/\delta}$. For each fixed system all vectors satisfying
$$
 \sum_v\max_j(\log|F_{jv}(z)|_v-c_{jv}\log Q)\le-\delta\log Q
$$
lie in a collection of proper subspaces defined over $K$ independent of $Q$. The count in (2.17) is bounded here by
$10^{12}2^{3d}d^{12}\delta^{-4}(100+\log(3\delta^{-1}R_*))^3<10^{1650}$.
We only need vectors in $K^d$.

In either use below each real form is assigned a grid term $T_j$ (possibly place-dependent) with
$\log|F_{jv}(z)|_v\le\log|T_j|_v+10^{-7}L$.
Round $\log X/L,\log Y/L$ **down** on a $10^{-8}$ mesh. Compute $e_{jv}$ from the two rounded values by signed linear combination with exponents $a,b$, divided by 4. The signs are fixed by the chosen real place of this pair. Thus $|e|\le100$, and the error against $\log|T_j|_v/L$ is at most $2\cdot10^{-7}$. Take $c_{jv}=(e_{jv}-\bar e_v)/1000$, bars denoting mean over forms. The sum of maxima is at most .8. The twisted log at each real place is at most the mean of the assigned log norms plus $5\cdot10^{-7}L$ (rounding twice and form error once). For a fixed ordered support and fixed coefficients if present, one omitted term per place and the two mesh values give at most
$(5\cdot10^8+2)^2\,1681^4<10^{32}$ systems; use a deterministic ordering. Thus **$P=10^{2000}$** hyperplanes suffice per application (enlarge each proper subspace). No subspace is transported between different fields.

### 3a. First relation

Use coordinates $T-1$ for all terms except 1, $d=1680$. At a real place omit the smallest absolute term $T_*$ and use $T-T_*$ for every other term, assigning $T$. These are unimodular differences after grounding the origin; their values satisfy the required bound. Summing the means costs at most $320L/d$: every full-grid log sums to zero over real places by the flips, and the cost of removing the minima is the archimedean height of the inverse grid, equal to that of the grid by reversing both exponents. The finite log max sum is at most $40\mathcal B-G$, by using the common order wherever positive and the grid bound elsewhere. Therefore
$$
 320/1680+40\mathcal B/L-.24+2\cdot10^{-6}<-10^{-4}.
$$
Each covering hyperplane gives a nonzero relation on at most 1681 terms, including the possible constant.

### 3b. Shortening after a coefficient reset

Suppose on a set of rows we have one common relation $\sum_{j=1}^s A_jT_j=0$, coefficients nonzero in $K$, normalized by $A_s=1$, $h(A_1:\ldots:A_s)\le10^{-7}L$ **at every row**. One term is impossible; two contradict the ratio bound. For $s\ge3$ use $d=s-1$ coordinates $A_jT_j$, $j<s$. Omit the largest **unweighted** monomial in absolute value at each real place. Use all other weighted terms as forms, the last being minus the sum of the coordinates when needed. This is unimodular, and the coefficient height controls each positive log error. Finite cost is at most $40\mathcal B+10^{-7}L$. The sum of omitted logs is at least $G-40\mathcal B$: keep just any two candidate terms in the maxima, factor out one and use the ratio bound and sign cancellation. The full list again sums to zero over real places. Hence the twisted log divided by $L$ is at most
$$
 -(.24-40\mathcal B/L)/d+40\mathcal B/L+10^{-7}+2\cdot10^{-6}<-10^{-4}.
$$
A covering hyperplane now gives a nonzero relation on at most $s-1$ terms: the coordinates do not include term $s$. **Its coefficients need not be small.**

## 4. Preventing an exceptional subspace from absorbing the whole orbit

Restrict starts to one residue modulo 100 in the orbit indices. Successive retained log heights grow by a factor at least $1.49^{100}>10^{15}$, also across nonqualifying gaps. Consider rows with a common relation on $s\le1681$ terms, of arbitrary coefficient height. Partition chronologically into $s$ blocks of size $\lfloor\#rows/s\rfloor$, ignoring a final remainder. When blocks are nonempty, some block adds no rank over $K$ to the span of earlier rows: the rank is $<s$, and the first block increases it.

Take $b<s$ independent earlier rows spanning that earlier span; choose $b$ independent columns and any extra column. Signed maximal minors on these $b+1$ columns yield a nonzero vector annihilating the selected block. Its projective height is at most
$$
 \log(b!)+\sum_{\rm chosen\ earlier} h(\mathcal T_i)\le10^6 L_{\rm last\ earlier}
 <10^{-7}L_{\rm first\ selected}.
$$
This follows by local determinant expansion, without factorial loss at finite places. Drop zero entries and normalize by one remaining entry. Section 3b applies throughout the selected block even if the old relation had enormous height.

If the residue class had at least $P(1681P)^{1681}$ starts, §3a and pigeonholing give at least $(1681P)^{1681}$ rows with a common relation. From at least $(1681P)^j$ rows with $j\ge1$, the reset and §3b either contradict or retain at least $(1681P)^{j-1}$ rows with strictly shorter support. Floors are harmless by the integral powers. This cannot continue 1681 times. Sum over 100 residue classes to obtain the claimed $C$.

## 5. Windows

The limsup hypothesis and $M>(n-1)\sqrt V$ force all late starts to qualify. A square $V=b^2$ would give $0<nb-M<b$ divisible by $g$, hence $s\ge n$ and $U=(tb-s)(tb+s)\ge2n+1$, impossible. The R13-X trigger rules out late equal triples since its required lift exponent $10^{-12}$ exceeds $\eta$. Every two consecutive edges therefore contain a change, giving the claimed count by disjoint pairs of edges. Without R13-X the pair theorem still bounds **changes**, not runs.

The proof cannot sum a uniform finite bound over infinitely many new pairs to force termination. A sequence using fresh independent classes passes this combinatorial test; it is not an arithmetic construction. High lifts remain unrestricted.
