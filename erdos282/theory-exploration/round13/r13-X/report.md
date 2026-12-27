SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R13-X · A local power law, the price of leaving it, and a genuine finite refill

## 1. Decision and scope

**[PROVED — PAPER]** The reviewer's localization is true. Neither the preceding lift nor the intervening history between windows needs to be small. There is also a power-sized consequence for three equal classes **without a fixed field**. In the following statements all lifts are true cleared LCM lifts, and the orbit is infinite and rational.

With the absolute exponent $\eta=10^{-12}$ (§5.5) and $N=n_i$ sufficiently large, **some**
$$
 i\le j\le i+100+32\lceil\log_2 N\rceil
 \quad\text{has}\quad V_j>n_j^\eta                                      \tag{1}
$$
in either situation:

1. $[R_i]=[R_{i+1}]=[R_{i+2}]$. The common class can vary arbitrarily from window to window.
2. $[R_i]$ belongs to a fixed finite menu and **all prime divisors of $V_{i+1}$** belong to a fixed finite set. In particular just **two** bounded lifts suffice. The onset here can depend on the menus.

The lower bound is measured against the root at the expensive cut, not against $N$. That cut need not be the first exit. It gives $\limsup \log M_i/\log n_i\ge1+\eta/2$ for every fixed scale if either trigger recurs. On a subpower tail, eventually **no three successive classes agree**, and for every fixed $B$ even two consecutive lifts $\le B$ eventually disappear. Moreover a same-class edge on such a tail must have the specific $3/2$ power ratio of §5, with an irrational next gap root and a slow first growth step. These restrictions do not assume that the lifts are usually bounded.

**C — [OPEN] unconditionally.** The subpower branch with unrestricted class changes is not closed. **[CONDITIONAL — bounded-degree Vojta on one surface and curves]** §8 gives an absolute positive exponent gap for the whole branch; the exceptional curves are dealt with, not assumed to be subtori.

**D — [OPEN].** No single rational seed proved to survive forever. **[PROVED — PAPER]** §7 constructs a real LCM jump from a huge lift supplying an arbitrarily long finite constant-lift run. §9 tests fixed seeds, including an equality burst and a bounded-to-large-to-bounded reset, and a proposed joint induction. No tuning of those seeds with depth.

**E — [PROVED — PAPER] in the ledger sense; [OPEN] as a universal obstruction.** A late run with $V_j\le B$ has at most $v_2(M_{\rm entry})+O_B(1)$ states. Long runs spend quadratically many dyadic layer occurrences irreversibly, as well as repeated odd layers when present. New dyadic records can actually be bought. Neither the cumulative price nor a single purchase proves or disproves infinitely many resets from one seed.

### Domain and notation [PROVED — PAPER]

Use the ordinary strict suffix of [R12-X §§2, 4–5](../../round12/r12-X/report.md). After removing 1 in the upper window an infinite trajectory must skip arbitrarily late roots: a last skip $m\ge2$ would leave $<1/m^2$ but require at least $1/(m+1)$ by integration, and taking the whole tail from 2 overspends. Restart after a late skip. With $n_0\ge8$ set
$$
 P_i=\sum_{h<i}n_h^{-2},\quad B_i=\prod_{h<i}n_h,\quad R_i=\xi-P_i,\quad
 I_j=[P_{j+1},\min_{h\le j}(P_h+(n_h-1)^{-2})],\quad L_i=\log n_i .
$$
Here $n_i^{-2}<R_i<(n_i-1)^{-2}$, so $0<R_{i+1}<\Delta(n_i)=(n_i-1)^{-2}-n_i^{-2}<4/n_i^3$. Thus the ordinary ceiling persists, $n_{i+1}>n_i^{3/2}/2$ and the seed equals the infinite sum. Equality at the affordable endpoint is a **stop**, not a strict step.

Fix $D\ge1$, $M_i=\operatorname{lcm}(D,n_0,\ldots,n_{i-1})$, $W_i=M_i^2$, $\beta_i=W_{i+1}/n_i^2$ the prefix debit, and only
$c_i=\min\{\operatorname{den}(z):z\in W_i I_{i+2}\cap\mathbb Q\}$.
At denominator $q$ of $\xi$, take $q\mid D^2$ for integral $V_i=W_iR_i$. Passing to $\operatorname{lcm}(D,q)$ for proof multiplies $M_i$ by at most $q$, irrelevant to exponents. The actual dynamics below never change $D$. In local formulas suppress $i$, use a prime for the next row, and put
$$
 (V,U,Z)=(V_i,V_{i+1},V_{i+2}),\quad(n,m)=(n_i,n_{i+1}),\quad
 g=(n,M),\ t=n/g,\ s=M/g,\quad
 n=\lceil M/\sqrt V\rceil,\quad M'=Mt=gst,\quad U=t^2V-s^2,\quad\beta_i=s^2.     \tag{2}
$$
In particular $(t,s)=(t,U)=1$, $n\le M<n\sqrt V$, $m\le M'\le n^2\sqrt V$ on strict steps. Write $[\,\cdot\,]$ for positive rational square class, so $[V_i]=[R_i]$. The notation $H$ below is a **gap root**, not the runner-up in R12-X §6; we spell out the layer ledger separately.

## 2. X1: dependency audit of the repaired §5

**[PROVED — PAPER]** Line numbers count the SPDX line of the revised file as 1. Categories classify *uses*, splitting mixed lines. A = integer/rational/real only; B = one quadratic field or an adjacent compositum, even varying with the sample; C = the same field across the samples of an invocation or across a power tail; D = the menu hypothesis or its production. D supplies C, not the reverse as a proof step, although finitely many quadratic subfields of a fixed number field give a finite menu too. No C step requires earlier discarded indices.

|R12-X lines|Category|Exact dependency|
|---|---|---|
|213–222|A|Reduced $d/f=n^2R'=n^2R-1$, prime stripping, constants and class labels.|
|224–228|D|Quantifier on the contradiction menu in (12); the size alternative alone is A.|
|230–233|A / D|$d\mid U$, size after clearing, exponents are A; bounded integers give a finite class menu, or one is assumed for the small-excess contradiction (D).|
|234–236|A|Real-word consequences from the exclusion, spacing and cost calculations, proof outline.|
|238–245|A / D / B|Contradiction and (13), real size (A); adjoining a finite list once (D); each individual conjugation just inverts or fixes (B).|
|247|B|Normalized places, projective height and outside mass make sense per point.|
|249–256|C|Fixed-field theorem (14); finitely many choices of forms at finitely many fixed places.|
|258–263|A / B|$f\mid W$, real bounds (A); weighted pole accounting, trace and height (B).|
|265–273|B / C|Local replacement and product formula (B); uniform finite union of exceptional lines and eventual $A_\pm$ bound (C).|
|274–278|A / B|Two rational identities by expansion (A); unit test and weighted valuations, including $+2$ at 2 (B). The last numerical bound imports the preceding C conclusion.|
|280–292|A|Divisibilities, gcd/lcm and sizes, **given** the stripped-part bounds; uses $d_{i-1}^\circ$ in this version.|
|294–302|B|Common closeness of the two bases at all places of a pair compositum and (17) from the bounds.|
|304–310|A|Grid choice, distinctness and positivity.|
|312–320|B|Local star basis, triangle factors and product-formula estimate for one pair.|
|321|B / C|Height bound (B); first fixed linear relation infinitely often (C).|
|323–327|C / B|Fix a minimal relation over the same field (C); ratio height by common closeness, local deletion of the largest summand (B).|
|328–332|B / C|Numerical estimates with fixed coefficients (B); second theorem application yielding a shorter fixed relation (C).|
|334–341|C / B|One common base and fixed places for the tail (C); bounded-degree bounded-height finiteness itself only needs bounded degree (B). After dependence, conjugation already identifies the fields; the original menu is no longer necessary.|
|342–345|A|Both identities (19) are real algebra.|
|347–349|C|One residue-order history, fixed base, fixed excluded set and logarithmic cost of its places. The binomial calculation at one place alone is B.|
|351–352|C|One dyadic valuation followed along that same tail.|
|354|C / D|Scope warning: no uniform exceptional list obtained by varying the field; finite classes without small outside mass not excluded.|

The repair at the paragraph starting L265 (choice now L269) **keeps the smaller coordinate** alongside $Z_1\pm Z_0$ at a switch. It subtracts $\log\max(1,|u|_v)$ from the log change and does not lose the reciprocal real embedding. See [R12-RT-X §1](../../round12/r12-redteam/report_X.md) for the $9/512$ failure of the old prescription. L127 uses $0<\varepsilon\le3/10$. Neither that cost threshold nor the changing rational totals on the **single real word** in R12-X §4.4 are reset evidence. Below we bypass the stripped-part step altogether, including its predecessor.

## 3. X3: the square and near-square transition

### 3.1. Sharp burst [PROVED — PAPER]

If $V=b^2$, $0<nb-M<b$ is a multiple of $g$. Thus $g<b$, $tb>n$, and
$s>(n-1)b/g>n-1$. With $k=tb-s$,
$$
 1\le k<b/g,\qquad U=k(2s+k)\ge 2n+1.
$$
Equality requires $k=1,s=n,tb=n+1$. Since $t\mid n$, necessarily $t=1$, $g=n$, $M=n^2$, $b=n+1$. Conversely these data give $M/b=n-1+1/(n+1)$, proving sharpness **and uniqueness** for each $n$. They are genuine entries with $D=M$. At a burst $M'/m>(1-1/m)\sqrt{2n+1}$; since $m\le n^{3+o(1)}$ on a fixed orbit (multiply the growth inequalities backwards to get $B_i\le n_i^{2+o(1)}$), recurring squares give exponent limsup at least $7/6$. An endpoint $V=b^2,b\mid M$ instead terminates.

**Archive check [EXACT COMPUTATION] (text search and inspection, not a priority claim).** In the specified read-only updates tree, the closest result found is
[2026-12-22/squareclass-gap-and-probe-obstructions/squareclass-independence.md:180–187](file://$HOME/.gemini/antigravity/scratch/math-sprint-20261215/sync-erdos282-square-greedy-notes/updates/2026-12-22/squareclass-gap-and-probe-obstructions/squareclass-independence.md#L180): for $R=(u/v)^2$ reduced it uses $R'/R\ge1/(un)$ under a growth hypothesis for the subsequent exclusion. That inequality uses integer spacing but is not the sharp LCM lift bound. [2026-12-20/creative-B-r2/r2/recycling/RESULTS.md:11–25](file://$HOME/.gemini/antigravity/scratch/math-sprint-20261215/sync-erdos282-square-greedy-notes/updates/2026-12-20/creative-B-r2/r2/recycling/RESULTS.md#L11) has $2k+1$ **after skipping an affordable $k$**, a different rule and index. [2026-12-19/creative-C/proofs/RationalGapPolynomial.md:1–23,49–80](file://$HOME/.gemini/antigravity/scratch/math-sprint-20261215/sync-erdos282-square-greedy-notes/updates/2026-12-19/creative-C/proofs/RationalGapPolynomial.md#L1) concerns square **gaps**, including even halving, not square states. I searched text sources including Markdown, TeX and Lean, inspecting the paper sources rather than relying on PDF extraction. No equivalent full ordinary-step bound with its equality case was located.

### 3.2. Varying squarefree part [PROVED — PAPER]

For $V=A b^2$, $A>1$ squarefree, put $y=bt$. There is no comparable uniform linear burst. Two quantitative substitutes:

* For any positive integer $j$, either $s=jt$ (then $t=1$), or
  $|U-(V-j^2)t^2|\ge 2jt-1$ by integer square spacing. In particular $U\ge 2jt-1-|V-j^2|t^2$ in the latter case. Also $U<2nV/g^2$ and $U\ge1$. The former upper inequality follows from $n^2-M^2/V<2n$.
* Here is an **exact enumeration** of every exception $1\le U\le T$ for any integer cutoff, not just a necessary Pell equation. For each $d=1,\ldots,T$ take integer pairs $s,y>0$ with $s^2-Ay^2=-d$, $b\mid y$, $(s,y/b)=1$. Set $t=y/b$, and take exactly
  $$
            1\le g < b\sqrt A\,(y\sqrt A+s)/d,\qquad gt\ge8.
  $$
  Output $(M,n)=(gs,gt)$. Indeed $n-M/\sqrt V=gd/[b\sqrt A(y\sqrt A+s)]$, and the gcd is $g$. Thus all and only strict states occur; an incoming history must still realize this $M$. At $d=A$ this simplifies to $s=A h$, $(bt)^2-Ah^2=1$, $(Ah,t)=1$ with the same strict test. At any $p\mid t$, $-d\equiv s^2\bmod p^{2v_p(t)}$ is a **unit** square. A dyadic record forces $d\equiv3\bmod4$, even $7\bmod8$ for $4\mid t$.

For clarity, the enumeration is by finitely many power families per $A,d$. Take a norm-one $\epsilon_A>1$ in $\mathbb Z[\sqrt A]$. Existence: pigeonholing fractional parts of multiples of $\sqrt A$ gives unbounded denominators $v$ with $|v\sqrt A-u|\le1/v$. The nonzero integer norms $u^2-Av^2$ are bounded; take two increasing positive elements of one norm congruent coefficientwise modulo its absolute value. Their ratio is integral in this order by multiplying by the conjugate, and has norm one. Reduce $s+y\sqrt A$ by its powers into $[\sqrt d,\epsilon_A\sqrt d)$; the conjugate is $-d/(s+y\sqrt A)$, so both coefficients are bounded there. Generate positive solutions back by nonnegative powers, filtering as above (allow zero $s$ in the starting strip). No bound uniform in $A$ on the unit or the list is assumed. Taking $b=g=1$ and powers $t+h\sqrt A$ gives $U=A$ at arbitrarily large roots.

## 4. X1–X2: the local divisor and two legitimate ways to get dependence

**[PROVED — PAPER]** Set
$$
 x=R^{-1/2},\quad H=\sqrt{n^2-x^2}=g\sqrt{U/V},\quad
 w=\sqrt u=(n+x)/H,\quad u=(n+x)/(n-x),\quad X=u^2,\quad Y=u'.
$$
Thus $n=H(w+w^{-1})/2$, $x=H(w-w^{-1})/2$ and $x'=nx/H$. We use sequences of triples with $n\to\infty$ and $V,U,Z=n^{o(1)}$ (meaning **each** has logarithm $o(\log n)$). These can be unrelated samples. Put $L=\log n$. Fixed offsets convert subpowers at their own heights into subpowers here by (2). From $H^2<2n$,
$$
 g<\sqrt{2nV},\qquad s'=x'\sqrt U/g'\ge\sqrt{m/2}(1-1/m),\qquad
 J=\gcd(st,s')\ge s'/g.                                                \tag{3}
$$
Indeed $s'\mid M'=gst$. This replaces the estimate involving $d_{i-1}$.

Use the compositum of the two quadratic fields for this pair. At $v\mid p$ normalize the additive valuation by $v^*(p)=1$; weight logs by $\lambda_v=[K_v:\mathbb Q_p]/[K:\mathbb Q]$, similarly at infinity, so the product formula holds. Use logarithmic absolute height $h$ (local max norm on vectors), and define
$$
 \mathcal B(a)=\sum_{v\ {\rm finite}}\big|\log|a|_v\big|,\qquad
 \mathcal G=\sum_{v\mid p,\ p<\infty}\lambda_v\log p\
      \max(0,\min(v^*(X-1),v^*(Y-1))).
$$
The following rationalizations cost no fixed field:
$$
 u+u^{-1}=2+4s^2/U,\quad
 (X-1)^2/X=16V(st)^2/U^2,\quad (Y-1)^2/Y=4(s')^2/Z.                    \tag{4}
$$
A pole of the trace has order $|v^*(u)|$; otherwise $u$ is a unit. A positive order of $(X-1)^2/X$ forces a unit $X$ and twice the order of $X-1$; likewise for $Y$. Hence, even at 2 and at ramified primes,
$$
 \mathcal G\ge \log J-\log U-\tfrac12\log Z\ge(1/4-o(1))L,\qquad
 \mathcal B=\mathcal B(X)+\mathcal B(Y)\le 2\log U+\log Z=o(L).           \tag{5}
$$
Here $h(X)+h(Y)\le16L$ eventually: $\sqrt{2n-1}<w$ (or use $u>2n-1$), $w\le 2n\sqrt V$, similarly for $w'$, $m\le n^2\sqrt V$, and all archimedean conjugates of $u$ are $u$ or $u^{-1}$. For integers $a,b$, any product $T=X^aY^b\ne1$ satisfies
$$
 h(T)\ge h(T-1)-\log 2\ge\mathcal G-\log2,                              \tag{6}
$$
by the product formula: common closeness to 1 survives any signed powers at those places. This is also true for any quotient of two monomials with distinct values.

### 4.1. Same class, even moving: no Subspace Theorem

Squares at $V$ or $U$ are impossible eventually by §3. If $[V]=[U]$, conjugation inverts both simultaneously. Put $\alpha=\log X,\ \nu=\log Y$; eventually both are between $L$ and $5L$. For the smaller divided by the larger, pigeonhole the fractional parts of multiples $0,\ldots,64$ in 64 intervals. This gives $1\le a,b\le64$ with $|a\alpha-b\nu|\le 5L/64$ (the approximating integer cannot be zero). The archimedean contribution to $h(X^a/Y^b)$ is at most this, the finite one at most $64\mathcal B$. By (5)–(6) **$X^a=Y^b$**. This is uniform across the quadratic fields because the comparison is inside each sample.

### 4.2. Finite menu for the first two classes: fixed-field proof

Only $[V],[U]$ need be restricted to a fixed finite menu; $[Z]$ can vary freely. This proof works also when $V,U,Z\le n^{10^{-10}}$: (3)–(5) then give $\mathcal G\ge L/5$, $\mathcal B\le 6\cdot10^{-10}L$, and the stated $16L$ height bound by the same estimates. Use the fixed totally real multiquadratic compositum $K$ for that menu and **only** its archimedean places $S$. No finite place needs to be deleted.

The input is the classical number-field Subspace Theorem as stated in [Evertse–Ferretti, Annals 177 (2013), pp. 513–514, (1.1)](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=1). For nonzero vectors in $K^r$, $r\ge2$, fixed $K$-bases of linear forms at the finite set $S$, and fixed $\epsilon>0$, the vectors satisfying
$$
 \mathcal L(\mathbf z)=\sum_{v\in S}\sum_j\log|L_{jv}(\mathbf z)|_v+
       r\sum_{v\notin S}\log\|\mathbf z\|_v\le-\epsilon h(\mathbf z)       \tag{7}
$$
lie in finitely many proper linear subspaces. This is (1.1) after taking logs and adding $rh$; finitely many basis choices give a finite union. Our weights and max norms are exactly those above.

Suppose infinitely many pairs avoid $X^a=Y^b$ for $1\le a,b\le128$. The grid $T=X^jY^k$, $0\le j,k\le N_*=128$, then has all distinct values by positivity. Use $\mathbf z=(T-1)_{T\ne1}$, $r=16640$. At each $v\in S$ pick a minimum absolute value pivot $T_*$ and the forms $T-T_*$ for the other grid entries, with the origin coordinate identically zero. These are invertible star differences (if the pivot is not the origin the origin row recovers its negative). Coefficients are fixed rational numbers from a finite list. Summing the logs of **all** monomials on $S$ costs at most $(r+1)N_*\mathcal B$ by the product formula. Deleting the minimum costs at most $N_*(h(X)+h(Y))$, and taking differences adds at most $r\log2$. Outside $S$ the log max sum is at most $N_*\mathcal B-\mathcal G$, by factoring powers at common close places and bounding positive parts elsewhere. Thus
$$
 \mathcal L\le(16N_*+(2r+1)N_*\cdot6\cdot10^{-10}-r/5)L+O(1)<-L .
$$
Height is $\le16N_* L+\log2$, so e.g. $\epsilon=1/(32N_*)$ works. One proper subspace recurs, giving a nonzero fixed polynomial relation on the grid by expansion.

Among all recurring fixed $K$-relations take a shortest $\sum_{\ell=1}^s A_\ell T_\ell=0$ with nonzero coefficients and distinct terms. Two terms contradict (6). For $s\ge3$ use the first $s-1$ weighted terms as coordinates, and at each $v\in S$ take all except a largest of the $s$ terms as forms, the last being minus the sum. Again these are bases, with finitely many choices. If $H_*$ is the full projective height, (6) gives $H_*\ge \mathcal G-O(1)$ by any coordinate ratio. The full product costs at most $sN_*\mathcal B+O(1)$ on $S$; deletion subtracts $H_*$ up to $N_*\mathcal B+O(1)$, and the outside term costs at most $(s-1)N_*\mathcal B+O(1)$. Therefore
$$
 \mathcal L\le-H_*+3sN_*\mathcal B+O(1)<-L/10
$$
eventually since $3(r+1)N_*6\cdot10^{-10}<1/10$. Height is at most $16N_*L+O(1)$, so $\epsilon=1/(320N_*)$ works. A recurring proper subspace gives a shorter relation, impossible. This handles both exceptional sets.

**Localization concluded.** A late bounded triple meets these premises. Different nontrivial classes generate a biquadratic compositum: one automorphism inverts $u$ while fixing $u'$. It contradicts $u^{2a}=(u')^b>1$. A single trivial class is similarly impossible, and both trivial are excluded by §3. Thus $[R_i]=[R_{i+1}]$ as asked. No assertion that $[R_{i+2}]$ already agrees follows from this argument.

### 4.3. What genuinely moving fields change

**[PROVED — PAPER]** For different nontrivial classes the four real sign choices give archimedean height of $X^a/Y^b$ exactly $\max(a\alpha,b\nu)/2$ for $a,b>0$, not $|a\alpha-b\nu|/2$. This explains quantitatively why §4.1 stops. At odd $p$ dividing just one squarefree representative only that quadratic factor ramifies (valuation odd versus a unit giving split or unramified); the local inertia flip is another obstruction to equality. Moreover an odd prime with an **odd** valuation in one radicand and an even valuation in the other cannot be hidden by adjoining common squares. The rational traces in (4) retain the common divisor but not the small mass: e.g. $2+4s^2/U$ exceeds $2n-1$ by (4) and $u>2n-1$, with small denominator, so its finite absolute log mass is $\gg L$ by the product formula. Taking the individual quadratic norms of $u$ gives just 1. Even over $\mathbb Q$ the star pivot in §4.2 would have to vary **between extensions of the same real place**. A fixed system downstairs, or a bound on the degrees alone, does not license this. The rational multi-cut elimination next does not need that step once a pair is dependent.

## 5. A four-ratio theorem and the exit cost [PROVED — PAPER]

All limiting arguments here can be read as contradictions along sequences of finite samples with lifts subpower at the rows used. Thus eventual assertions are uniform in unrelated starting integers, unless a fixed menu is specified. Only §4.2 needs such a menu.

### 5.1. Reducing the power list

When the power conclusion holds, write $w'=w^{l/k}$ in lowest positive terms ($l\le256,\ k\le128$). Put $T_0=\log w$, pass to fixed $l,k$, and let $\log g/T_0\to\zeta$ along a subsequence. Since $H=g n^{o(1)}$, $n=H(w+w^{-1})/2$, $H^2<2n$, we have $0\le\zeta\le1$. Also $\log m=(2+\zeta+o(1))T_0$ by $x'=nx/H$. As $w'>\sqrt{2m-1}$, $2l-2k\ge k\zeta$.

Let $\gamma>1$ satisfy $u=\gamma^k,\ u'=\gamma^l$; Bézout puts it in this pair's field. Both classes coincide, so $h(\gamma)=(T_0+o(L))/k$ by inversion and (5). With $d=\gcd(2k,l)$, at each common close place $\gamma^d$ is a signed product of powers of $X,Y$. By the same argument as (6),
$$
 \log s'-\log g-o(L)\le\mathcal G\le d\,h(\gamma)+\log2 .
$$
Here $\log s'=\log w'+o(L)$ by $s'=(w'-1/w')\sqrt Z/2$. Consequently
$$
 l-\gcd(2k,l)\le k\zeta\le\min(k,2l-2k).
$$
For odd $l$ the gcd is 1, so $2k-1\le l\le k+1$; for even $l$ it is 2, so $2k-2\le l\le k+2$ with $k$ odd. Reducing leaves only
$$
                 l/k\in\{1,2,3/2,4/3\}.                                \tag{8}
$$
In particular $3/2$ forces $\zeta=1$, so $\log m/\log n\to3/2$ along such subpower samples.

Write $J_0=H'$ (not the gcd $J$), and
$$
 C=2m-2n^2/H+H,\qquad
 J_0^2=Cm+(H^2-C^2)/4,\qquad
 J_0=\frac H2\,\frac{w^2-w^{-2}}{w'-w'^{-1}}.                           \tag{9}
$$
The middle formula is exact since $x'^2=n^4/H^2-n^2$. If $H$ is rational, writing $V=A b^2,\ U=A c^2$ gives $H=gc/b$, $n^2/H=gbt^2/c$ (local $c$, **not** $c_i$). Thus $C$ has denominator dividing $bc$. Since
$$
 0<n^2/H-H/2-x'=\frac{H^2}{4(n^2/H-H/2+x')}=O(n^{-1/2}),
$$
we have $0\le C<2$ eventually in the subpower regime. A nonzero $C$ and its inverse then have multiplicative rational height $n^{o(1)}$ (height here = max of absolute reduced numerator and denominator).

Substitution into (9) gives the entire table. Set $e=C/2$ on non-doublings. In all rows $w,w'>1$ and $\lambda>1$ where used. A row also works in reverse: the displayed $C$ determines $m$, thus the positive $w'$ uniquely for that step.

|name|$w,w'$|$C$|$J_0$|$T=2m/J_0=w'+1/w'$|
|---|---|---|---|---|
|D|$w,w^2$|0|$H/2$|$w^2+w^{-2}$|
|R|$w,w$|$H$|$n$|$2n/H$|
|S|$\lambda^2,\lambda^3$, $a=\lambda+1/\lambda,\ z=a^2-2$|$H/(z+1)$|$eaz$|$a(z-1)$|
|T|$\lambda^3,\lambda^4$, $z=\lambda^2+\lambda^{-2}$|$H/z$|$e(z^2-1)$|$z^2-2$|

For example use $\lambda^3+\lambda^{-3}=a(a^2-3)$ and $\lambda^4+\lambda^{-4}=z^2-2$; inserting $m=J_0T/2$ into $C$ gives the third column. In S, $z=2n/H$ is rational but $a$ need not be; in T, $z=H/C$ is rational. Non-D rows have $J_0=m^{1/2+o(1)}$ by (9) since $H^2=O(n)=o(m)$ with power saving.

### 5.2. A divisibility at the next ceiling

Consider a rational gap $H$ with subpower $V,U$. Clearing denominators in
$$
             4(M')^2=U\{(2m-C)^2-H^2\}
$$
gives $g'\mid U d_0^2(C^2-H^2)$ for any common denominator $d_0$ of $C,H$. Taking $d_0=bc$, unless $C=H$ or $C=0$,
$$
 g'\le n^{o(1)}(1+H^2),\qquad
 Z=U J_0^2/(g')^2\ge \frac{m\,n^{-o(1)}}{(1+H^2)^2}.                    \tag{10}
$$
Here $C\ge0$ eventually, and $J_0^2\ge Cm-C^2/4$ suffices. This bound needs **no** smallness of $Z$.

There is a stronger test after a non-D row of the table when **$J_0$ too is rational**. Suppose the next rounding gives $F=C'$ nonzero and the next lift $V_{i+3}$ is small as well. Now $J_0=m^{1/2+o(1)}$, $T=m^{1/2+o(1)}$, and $T$ has small denominator since $J_0=g'\sqrt{Z/U}$ and $m=g't'$. Write $G=g''$. By (9) at the next row,
$$
 G\ge m^{3/4-o(1)},\qquad
 G\mid Z d_1^2(F^2-J_0^2),\qquad
 16(M'')^2=Z J_0^2 T^2(T^2-4),                                      \tag{11}
$$
with $d_1=m^{o(1)}$ clearing $F,J_0$. Indeed $(H'')^2\ge F n_{i+2}-F^2/4$ and $n_{i+2}>m^{3/2}/2$. The last equality is $x''=m x'/J_0$.

The part of $G$ common to the numerator of $J_0$ has size $m^{o(1)}$ by reducing the middle divisibility modulo that part ($F\ne0$). The same is true for the numerator of $T$ except in one explicit case:

* R: $T=2J_0/H$, with $0<H=C<2$ of small height.
* S: $T^2=(z+2)(z-1)^2$, $J_0^2=e^2(z+2)z^2$. At $z=-2,1$ the polynomial $J_0^2-F^2$ gives $-F^2,3e^2-F^2$, both nonzero since $F,e$ are nonzero rational numbers.
* T: $T=z^2-2$ and $J_0^2-F^2\equiv e^2-F^2\bmod(z^2-2)$. Only **$F=e$** escapes.

For precision, $z$ has small denominator in S by $2n/H=2bt/c$, in T by $H/C$. In the displayed polynomial reductions, clear all input and coefficient denominators by a fixed power of their product, $m^{o(1)}$. A common divisor with each evaluated factor then divides a nonzero small-height constant times this multiplier (or use the polynomial Bézout identity). Products and fixed powers cost at most the product of these bounds with the same powers. This accounts also for valuations at bad primes, not just the radical. Consequently $G^2\mid16(M'')^2$ in (11) gives $G^2\le m^{o(1)}|\operatorname{num}(T^2-4)|\le m^{1+o(1)}$ after removing the two common parts, a contradiction.

In the sole exception T followed by $F=e$, we have $F=J_0/(T+1)$: exactly **S** at the next step, with new $a=z$ since $w'=\lambda^4$. The next gap is rational by that row. So the same test there forces D if all lifts stay small. In summary, starting with three equal classes and subpower lifts, either a price occurs or **D starts within two transitions**. This argument did not require a fourth prescribed class.

### 5.3. Running D out to its first failure

At D we have $H^2+2mH-2n^2=0$. A rational $H$ is an integer and is even by reduction modulo 2; $H\mid n^2$. The new gap is $H/2$. Thus D must fail after at most $v_2(H)$ successive doublings. At the **first failure**, reuse $n,H$ for the current root and gap. Its preceding root $r$ satisfied
$$
          n=r^2/(2H)-H,\qquad (2H)^2<2r .
$$
It follows $H=O(n^{1/3})$ (in fact $r>2H^2$). If the two current lifts are still subpower, (10) gives $Z\ge n^{1/3-o(1)}$ since $m\gg n^{5/3}$, unless $C=H$. In that exceptional case $H=1$ as it is integral and $C<2$. The preceding root is even, so $n=r^2/2-1$ is odd. Now R gives $m=n^2$, $J_0=n$ odd. The next step cannot be D and is excluded at small lifts by the R case of (11). Equivalently its root is $n^3-(n-1)/2$, with $F=1$ by (9) and rounding. This gives a power price even if the orbit leaves the originally bounded region **during** the D string.

### 5.4. Quantifiers, delay and the two-lift trigger

If (1) for three equal classes failed for every positive exponent and onset, choose samples with $N\to\infty$ and every lift within the stated horizon $\le n_j^{1/k}$ with $k\to\infty$. All the preceding subpower arguments apply, even when recentered at a moving exit: the exponent there is still $\le1/k$ and the root is at least $N$. By §§4.1, 5.1–5.2 we reach D within two transitions. At its start $r\le N^9$ eventually by (2) twice. Its possible duration is at most $\log_2\sqrt{2r}$, leaving more than the required three further rows for §5.3. Contradiction. This proves existence without tracking constants; §5.5 supplies a numerical exponent.

For the second trigger, §4.2 forces equal classes at the first pair of small lifts. If a third class is needed, (8) applies for all sufficiently small **absolute** exponents: otherwise samples with exponents tending to zero and an unlisted bounded ratio contradict §5.1. D, R and T give $J_0$ rational, hence $[Z]=[U]$. In S,
$$
        [Z]=[U(z+2)],\qquad z=2n/H,\qquad z^2-4=4s^2/U .
$$
At an odd prime outside the support of $U$, $z$ is integral there since $z=2bt/c$; the two factors $z\pm2$ cannot both vanish modulo that prime, and their product has even order. Thus $[Z]$ still belongs to a fixed finite menu (include 2). Apply §4.2 to $U,Z,V_{i+3}$ to get $[U]=[Z]$. This reduces to the first trigger with **the same start**, so the exponent can be chosen absolutely by taking the smaller of the preceding constants and a sufficiently small fixed fraction of $10^{-10}$ (to convert own-height bounds across two steps). Only the fixed-field onset depends on the menus.

**Consequences.** On an eventual subpower tail, any late same-class pair has bounded-ratio dependence by §4.1. It cannot be D, R or T by the three-class result, nor S with rational $a$. So only S with irrational $a$ survives. In particular the next class must change and $m=n^{3/2+o(1)}$. Outside this case, adjacent **different** classes cannot both belong to any given fixed finite menu eventually, by §4.2. No argument here bounds the number of genuinely new fields.

### 5.5. Explicit exponent check

Here are margins removing the unspecified exponent in (1). Take $\eta=10^{-12}$ and suppose every indicated lift satisfies $V_j\le n_j^\eta$. At any local start with root $n$ write $Q=n^{10^{-10}}$, $p_0=\log Q$; take $n$ so large that $Q\ge100$. The four lifts through offset 3 are $\le Q$ since each next root is at most the current root cubed. Recenter at a new start whenever necessary, including after a long doubling string. No exponent is multiplied by the length of that string.

* The margins of §4.2 apply. In §4.1 too, $5L/64+64\cdot 6p_0<L/5-\log 2$. For (8) use $T_0\ge L/2$, $H<w$, $\log g\le T_0+2p_0$, $|\log m-2T_0-\log g|\le4p_0$, $|\log s'-\log w'|\le2p_0$. These follow directly from $H/g=\sqrt{U/V}$, $x'=H(w^2-w^{-2})/4$, $x'<m<x'+1$ and the formula for $s'$. The finite contribution gives $h(\gamma)\le(T_0+p_0)/k$. Therefore
  $$
   (l/k)T_0-\log g-4p_0\le\mathcal G\le d(T_0+p_0)/k+\log2,\qquad
   \log g\le(2l/k-2)T_0+4p_0 .
  $$
  This gives $l-d\le\min(k,2l-2k)+(10k+d)p_0/T_0$. The error is below 1 for $k\le128,d\le2$; both sides before the error are integers.
* In (10), the common denominator $bc$ is $\le Q$; (9) still gives $0\le C<2$ since the possible negative error is $O(n^{-1/2})$, and $C\ne0$ gives $C\ge1/Q$. For non-D, $m/(2Q)\le J_0^2\le3m$. Outside R this gives $g'\le Q^4(1+H^2)$, $Z\ge m Q^{-10}/(1+H^2)^2$. At the first failure after D, $n>2H^3-H\ge H^3$, $m\ge n^2/(2H)$, so this exceeds $Q$.
* In (11) take $d_1\le Q$ by the same common-denominator rule. For $F\ne0$, $G\ge m^{3/4}Q^{-2}$ by $F\ge1/Q$ and $n_{i+2}>m^{3/2}/2$. Also $\gcd(G,\operatorname{num}J_0)\le4Q^3$ by reduction to $Z(d_1F)^2$. In R, $T=2J_0/H$ gives $\gcd(G,\operatorname{num}T)\le Q^6$. In S or T write $z=p/q$ reduced, $q\le Q^2$ by the formulas in §5.2. Multiply $F^2-J_0^2$ by
  $$
       D_* = Z d_1^2(\operatorname{den}(e)\operatorname{den}(F))^2 q^4\le Q^{17}.
  $$
  The result is an integer multiple of $G$. Reduce it modulo $p+2q,p-q$ in S, or $p^2-2q^2$ in T. The residues are represented by $D_*$ times the signed constants in §5.2, nonzero of absolute value $\le Q^{18}$ except at $F=e$ in T. Thus $\gcd(G,\operatorname{num}T)\le Q^{54}$, using $T^2$ in S. Finally $|\operatorname{num}(T^2-4)|\le Q^4 m$ since $T^2=4m^2/J_0^2$ and $\operatorname{den} T\le Q$. Clearing the last identity of (11) gives $G^2\le Q^{240}m$: each squared numerator of $J_0,T$ costs at most the fourth power of its gcd with $G$ when bounding its gcd with $G^2$. This contradicts $G^2\ge m^{3/2}Q^{-4}$. The exact escape $F=e$ in T still converts to S, at which point recenter.

All other transitions in §§5.3–5.4 are exact or use the crude cubing bound. Thus (1) holds with the stated numerical $\eta$; the fixed-menu onset from (7) remains ineffective. This is **not** a numerical gap for arbitrary moving classes.

## 6. Bounded runs and an irreversible prime ledger [PROVED — PAPER]

### 6.1. How long can the run last?

Count **states**, not transitions. Let there be $r$ consecutive $V_j\le B$ starting at a sufficiently late cut $a$. A triple supplies a power transition, hence there are $r-2$ such transitions if $r\ge3$. For $r\ge4$ the first three classes coincide by localization at the first two starts. If the run is long, D starts at $b\le a+2$ by §5.2 (all the required fixed offsets are present). Once D starts, the first non-D is either already within a bounded number of rows of the end or contradicts §5.3. In particular for $r\ge10$ a consecutive D string of length $h$ starting there satisfies
$$
 r\le h+7,\qquad h\le v_2(H_b),\qquad H_{b+j}=H_b/2^j\quad(0\le j\le h).     \tag{12}
$$
Indeed if its first failure is at $f$ with $f+3$ still in the run, (10) or the R test (11) contradicts boundedness. This is a local argument; one can always shorten a run at its end to test the bound.

Here is why the two opening transitions cannot conceal arbitrary dyadic replenishment in a long bounded run. Here the subscript $b$ denotes the start of D; in the local expression $2bt/c$ only, $b$ denotes the square factor of the lift, as in §5.1. On the constant-class portion let the class be $A>1$ squarefree. Then $w$ itself has norm one in $\mathbb Q(\sqrt A)$, since $w=(n+x)/H$ and $H$ is rational. Its trace $2bt/c$ in the local notation of §5.1 has denominator at most $\sqrt B$. The trace map at D is $z\mapsto z^2-2$ and squares the reduced denominator exactly. If $2^h>\log_2 B+1$, the trace at the start of D is integral (the trace after $h$ halvings still has bounded denominator by the last D triple). This makes $w_b$ an algebraic integer, a unit. On preceding power transitions the positive $w$'s are then units too, by the monic power equations and their inverses.

In each of the finitely many possible fields, totally positive norm-one integral units are cyclic: take the least one $>1$ (integer trace gives discreteness) and divide by its powers. For the trace $z_k$ of the $k$-th power of that generator, $v_2(z_k)$ is bounded independently of $k$. In fact $z_{2k}=z_k^2-2$ has order at most one, and the odd-index trace polynomial in the fundamental trace $z_1$ is odd with linear coefficient $\pm k$ by the recurrence $z_{j+1}=z_1 z_j-z_{j-1}$. If $z_1$ is even this handles odd indices. If $z_1$ is odd, even traces occur precisely at multiples of 3 by the recurrence modulo 2; apply the even-base argument to the third power. Since $2bt/c=z_k$, all $v_2(t)$ in the opening transitions are $O_B(1)$. Thus $v_2(H_b)\le v_2(M_b)+O_B(1)\le v_2(M_a)+O_B(1)$. Short strings already cost only $O_B(1)$ states. This proves
$$
                    r\le v_2(M_a)+O_B(1).                               \tag{13}
$$
This order, even its leading coefficient, is sharp across entries for $B\ge2$: use $V=2$, $t+y\sqrt2=(3+2\sqrt2)^k$ with $k$ odd and large, $s=2y$, $g=2^h$, $M=gs$. Then $v_2(y)=1$ by binomial expansion for odd $k$, so $v_2(M)=h+2$; the legal doubling in R12-X §4.3 supplies at least $h+1$ states. The $B=1$ case admits no strict state. There is no bound depending on $B\ge2$ alone across all entries; no assertion about existence of arbitrarily long runs within one infinite rational orbit is implicit.

### 6.2. Price and replenishment are different

For each prime take the two highest orders in the multiset of **two copies of $D$** and the past roots. Their products are $M_j$ and the runner-up $Q_j$. Put
$$
 K_j=\frac{D^2B_j}{M_j Q_j}.
$$
The order of $K_j$ counts occurrences of prime-power layers beyond their first two: it is nondecreasing. In a D string of length $h$, write $H_b=2^h d$ with $d$ integral. Since $H_{b+j}\mid n_{b+j}^2$ for $j<h$, that string alone forces
$$
 v_2(K_{b+h}/K_b)\ \ge\ \sum_{j=2}^{h-1}\left\lceil\frac{h-j}{2}\right\rceil,\qquad
 v_p(K_{b+h}/K_b)\ \ge\ (h-2)_+\left\lceil\frac{v_p(d)}2\right\rceil\quad(p\text{ odd}).     \tag{14}
$$
Empty sums are zero. Even starting with no history, at most the two highest orders can be free. Adding prior history cannot lower the incremental charge. The dyadic sum is $\lfloor(h-1)^2/4\rfloor$ for $h\ge1$. With integral traces, $2n=H\operatorname{Tr}(w)$ further gives every odd part of $d$ in every root and $v_2(n_{b+j})\ge h-j-1$. Odd factors are not universally necessary in $d$. These charges **add over disjoint strings**. For example, along an infinite family of boundaries with $K_j\le C_0^j$, the sum of the squared excess lengths $(h-2)_+^2$ of all completed disjoint strings up to $j$ is $O_{C_0}(j)$. Conversely (13) precludes unbounded run lengths unless dyadic history is unbounded. It does not show that each individual return must break a record.

The full accounting, including unbounded lifts, uses $\rho_i=n_i R_{i+1}/R_i=H_i^2/n_i\in(0,2)$:
$$
 \log V_j+2\sum_{i<j}\log g_i+\sum_{i<j}\log(2/\rho_i)
       =\log V_0+\sum_{i<j}\log(2n_i),\qquad
 \prod_{i<j}g_i=DB_j/M_j=K_j Q_j/D .                                    \tag{15}
$$
This follows from $U/V=n\rho/g^2$. Thus $2\log K_j$ is an irreversible lower charge on the left ($D\mid Q_j$). At a square transition reserve at least $\log(2n_i+1)$ for $\log V_{i+1}$ there. At any change reserve at least $\log A_{i+1}$ for the squarefree part of $U$; combine simultaneous floors by **maximum**, not addition. All newly introduced odd class primes $p\mid A_{i+1},p\nmid V$ satisfy $p\nmid st$ and $V$ is a quadratic residue modulo $p$, by (2). Where $p\mid t$, §3.2 instead requires $-U$ to be a unit square to twice the new-layer precision. These are restrictions on the same lift that pays (15).

Entering $U\le B$ forces $g^2=n\rho V/U\ge n\rho V/B$: a very small $\rho$ is an alternative to large overlap, not free in (15). Leaving $V\le B$ gives $U<2Bn/g^2$ and the sharper lower costs (10) and (1) under their triggers. At 2, a fresh record cannot land at 2 itself; at an odd $p\equiv3\bmod4$ it cannot land at a square. Neither condition says that records are impossible at large lifts. Formula (15) has a growing right side; it supplies no contradiction merely from divergence of (14).

**Common-origin cross-check.** [R12-F §2, X12](../../round12/r12-F/report.md) is a further restriction, not an assumption that a reset is resonant. At $j=i,i+3,i+6$, put $A_j^*=W_{j+3}/W_j$. If the nine roots are units at 5, the three products of their triple inverse squares have equal sign modulo 5, $d_j^* A_j^*$ is a unit, and $m_j^*/(d_j^* A_j^*)\equiv2,3\bmod5$ for positive integers $m_j^*,d_j^*$, then on a cleared trajectory
$$
 \max_j W_j\left(\left|d_j^* A_j^*/n_{j+3}^2-m_j^*/n_j^2\right|
       +d_j^* A_j^*\Delta(n_{j+3})+m_j^*\Delta(n_j)\right)\ge1 .
$$
Otherwise all integers $d_j^* V_{j+3}-m_j^* V_j$ vanish. Each triple sum is a 5-unit; the resulting ratio forces the incoming remainder to be a unit. For positive sign the graph is $1\to\{2,3\}\to4$, for negative sign its negative, neither allowing three edges. No vanishing price follows in general at large lifts.

## 7. Buying a long run in one actual jump [PROVED — PAPER]

The obstruction to landing on 2 at a new dyadic record suggests landing on **7**. Fix $h\ge3$, $k=2^h$. Choose $a+y\sqrt7$ an odd positive power of $8+3\sqrt7$ with $a\ge k^4$; then $a^2-7y^2=1$, $y$ odd. Choose odd $1\le l<k^2$ with
$$
             (7ly)^2\equiv -7\pmod{k^2}.
$$
Start at $l=1$ modulo 8; from precision $2^e$, $e\ge3$, adding $2^{e-1}$ to $l$ toggles just the next bit of the square modulo $2^{e+1}$, so this always works. Use **one** initial state for this experiment:
$$
 D=M=7ly,\qquad V=(D^2+7)/k^2,\qquad \xi=V/D^2 .
$$
Its root is $k$: $\xi=1/k^2+7/(k^2D^2)$ lies strictly below $(k-1)^{-2}$ since $D^2>7k$. This lift can be arbitrarily large even with $h$ fixed. The gcd is 1. The jump has $t=k$, $U=7$, $M'=7y(lk)$, buying all $h$ dyadic layers from **zero**. In that state use $g=lk$, $s=7y$, $t=a$. The gcd is exact since $(a,7y)=1$; the gap $n-x=g/(a+y\sqrt7)$ lies in $(0,1)$ since $lk<k^3$. Thus $U=7$ again. Squaring the Pell element replaces $y$ by $2ay$, $a$ by $2a^2-1$, and $g$ by $g/2$ at the very LCM just obtained. Strictness persists for $h$ halvings, giving $h+1$ consecutive outgoing 7-to-7 steps. In particular both the replenishment and the later charges occur on the same rational trajectory.

**[OPEN]** Repeating this purchase from its own exit is not proved. The initial $D,V$ depend on $h$; this family proves availability of a local refill of any size, not a depth-dependent counterexample. It differs from changing totals at separators on the R12-X real word.

## 8. The varying-field gap under a precisely separated hypothesis

**[CONDITIONAL — bounded-degree Vojta, nontruncated proximity form]** There is an absolute $\delta>0$ such that every infinite rational orbit has $\limsup\log M_i/\log n_i\ge1+\delta$ for every fixed $D$. This section alone assumes the following input. It is **not** an application of fixed-field Schmidt to moving points.

Use the form of [Vojta's General Conjecture, Conjecture 9 in *Uniformity of quasi-integral points of bounded degree in higher-dimensional orbits*, §3](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/uniformity-of-quasiintegral-points-of-bounded-degree-in-higherdimensional-orbits/8DAC91A6D2D5322BC5FFD20D3FD62EF5), allowing an additive constant. On each fixed smooth projective variety $Y_0/k$ below, for the indicated reduced normal crossings boundary $D_0$, ample $A_0$, $S$ the archimedean places of $k$, points of degree $\le4$ over $k$, and each fixed $\epsilon>0$, assume off a proper closed set
$$
 h_{K_{Y_0}+D_0}(P)
 \le N_{\rm fin}(D_0,P)+\epsilon h_{A_0}(P)
       +C_\epsilon\frac{\log|\operatorname{Disc}(k(P))|}{[k(P):\mathbb Q]}+O(1).       \tag{16}
$$
Here $N_{\rm fin}$ sums the full finite local heights, using absolute weights over the point field. This is the proximity statement by subtracting finite contributions from the global boundary height. No particular coefficient on the discriminant is required.

**Reduction to one blowup.** If there are arbitrarily large different-class triples with exponents tending to zero (only the first two classes must differ), take such a sequence as in §4. Its points $(X,Y)$ have degree $\le4$ and normalized log discriminant $o(L)$: adjoining $\sqrt V,\sqrt U$ has discriminant bounded by that of the order on $1,\sqrt V,\sqrt U,\sqrt{VU}$, a fixed constant times $(VU)^2$ for independent classes. Smaller subfields obey the normalized bound by the tower formula. After extension by any fixed $k$, adjoin each square root only if necessary; the relative discriminant divides the polynomial discriminant ideal $(4V)$ or $(4U)$, preserving $o(L)$. Both coordinates have height $O(L)$ and tend to infinity in the chosen real embedding.

Take $Y_0$ the blowup of $(\mathbb P^1)^2$ at $(1,1)$ over $\mathbb Q$, $E$ the exceptional curve, $D_0$ the inverse image of the four coordinate boundary lines at 0 and infinity. The center is disjoint from this SNC boundary. The canonical blowup formula gives $K_{Y_0}+D_0\sim E$ (also seen from the simple zero of the pulled-back logarithmic area form). At good finite places the local height of $E$ is the common order of the ideal $(X-1,Y-1)$ near the center, zero otherwise, so $h_E\ge\mathcal G-O(1)$, using the integral product model and the archimedean lower bound away from the divisor. The blowup and center have the same smooth charts over every rational prime. The finite boundary cost is $\mathcal B+O(1)=o(L)$. An ample height is $O(L)$: for instance take the graph of the linear system of $(1,1)$-bidegree sections through the point (in affine coordinates $X-1,Y-1,XY-1$), and restrict the product ample bundle from the base and projective target. These sections generate the point ideal after twisting, so this graph is the blowup; projective evaluation costs $O(h(X)+h(Y)+1)$. Apply (16) with a sufficiently small fixed $\epsilon$. By (5) the sequence must eventually be in the exceptional closed set **of the inequality**.

**Resolving its curves.** Points cannot account for an infinite subsequence, nor can a vertical or horizontal component. Choose a recurring irreducible curve and normalize it over a fixed number field $k$ defining it and its boundary points. Discard finitely many singular and intersection points; normalization is then an isomorphism, so the point field over $k$ still has degree $\le4$ and the same discriminant estimate. On this smooth projective curve $C_0$ of genus $g_0$, take $D_0$ to be the reduced union of zeros and poles of the two coordinate functions. Its finite cost is at most the pullback boundary cost plus $O(1)$ by effectivity, hence $o(L)$. The pullback of $\mathcal O(1,1)$ from the original product is ample on the curve with height $h(X)+h(Y)+O(1)\asymp L$. If $2g_0-2+\deg D_0>0$, a sufficiently large multiple of $K_{C_0}+D_0$ minus this ample divisor has positive degree and hence a further multiple has a section. This lower bounds the log canonical height by a fixed positive multiple of $L$ up to $O(1)$ off finitely many points. Apply (16) **again** with this curve's own sufficiently small fixed $\epsilon$; its exceptional set is finite. Contradiction.

There are at least two punctures. The only case left is a genus-zero curve with exactly two. Over a fixed extension choose them as 0 and infinity, so $X,Y$ are constants times integral powers of one parameter. Consequently $X^aY^b$ is constant for fixed nonzero integers $a,b$. By (6) the constant has to be 1; positivity then gives opposite signs. Independent inversion forbids it. This finishes the conditional local exclusion.

If no absolute positive exponent worked locally, one could choose arbitrarily large different-class samples with all three exponents tending to zero, just contradicted. Thus under (16) every sufficiently small-exponent tail would have to be in one class, contrary to (1). Using $(n-1)^2V<M^2<n^2V$ and the bounded change of scale proves the conditional claim. **[OPEN]** Without (16) we have the large common ideal, small discriminant and boundary estimates but not this uniform height inequality; no peer-review status for a proposed proof of that conjecture is being assumed.

## 9. X4: trying to keep a fixed entry alive

### 9.1. A joint induction test and its failure boundary

**[PROVED — PAPER]** Exact stopping is $V=b^2$ with $b\mid M$; being square alone is insufficient. A dynamic sufficient witness for survival is a prime $p\mid M$ with $V$ a nonsquare unit modulo odd $p\equiv3\bmod4$, or $p=2$ with $V\equiv2,3\bmod4$. Denote the set by $\mathcal A(M,V)$. Equations (2) imply
$$
 \mathcal A(M',U)\ \supseteq\
 \{p\in\mathcal A(M,V):p\mid s\}\ \cup\
 \{p\mid t:p=2\text{ or }p\equiv3\bmod4\}.
$$
Indeed $p\mid s$ makes $t$ a unit; $p\mid t$ makes $U$ a negative unit square to precision $p^2$. For odd primes $-1$ is nonsquare by raising to $(p-1)/2$. This offers a nonstationary induction with no repeated $(M,V)$ requirement. For two steps, an entry witness surviving both debits, one surviving the first followed by a second-step record, or a first-step record surviving the second all work, provided the entry is protected. More exactly start with a nonempty witness set and propagate the displayed lower set twice, requiring both outputs nonempty. One may restart the pair with all actual witnesses. This is a sufficient block condition, **not** a closure theorem.

A way to test a growing stock without factoring new large lifts is to retain for each odd $p\equiv3\bmod4$ the gap between the largest and second largest history orders from §6. If positive it certifies a unique highest root, above the seed, hence a nonsquare: in $V_j=M_j^2(\xi-P_j)$ only its negative unit square survives modulo $p$. A root of order $k$ replaces the gap $d=m_1-m_2$ by $(k-m_1)$ if $k>m_1$, and by $m_1-\max(k,m_2)$ otherwise. Thus two large consecutive record products need not offset erosion at the **same** primes. Neither update prescribes any desired next root.

**[REFUTED]** Nonempty actual witnesses, even through two further rows, do not form an invariant set. At $1/162$, $D=162$, the true $(n,V)$ rows are $(13,162),(63,1134),(518,810),(60606,81)$, ending there. The first three have dyadic witnesses; the third also has 7. On that third debit both are lost. No arbitrary continuation or seed change can repair this schedule.

**[PROVED — PAPER]** A sharp burst itself protects the successor from immediate termination: $U=2n+1$ is coprime to $M'=n^2$ and exceeds 1. It can even give a second square if $n=2k(k+1)$; the next state must then burst again. This does not preclude a later stop. Nor does a general square burst guarantee even that one extra step: let $n=2k$, $m=k^2-1$, $k\ge16$, $M=nm$, $V=(k^2+1)^2$. Then $R=1/n^2+1/m^2$ is strict at $n$ since $m^2>n^3/2$ and $\Delta(n)>2/n^3$, but the next root $m$ stops. Thus square bursts can help a constructive run locally without giving closure.

### 9.2. Fixed seeds and broad scan [EXACT COMPUTATION]

The verifier includes **every** reduced $a/q$ with $0<a/q<1/49$, $q\le1024$, using $D=q$; no prefilter on Pell shape, changes, height or survival. All 6,505 entries were tested up to nine debits or stopping. The 6,441 survivors are right-censored, not predictions. For the two longer experiments the entries were held fixed throughout:

|$(D,V_0)$|reason for testing|actual result through 24 strict steps|
|---|---|---|
|$(50,50)$|$1/50$; modest entry, no class schedule|24 adjacent class changes; a witness in the verifier's finite prime list at every input; bit lengths of $n_{23},M_{24},V_{24}$ are $27478,82339,82241$.|
|$(144,169)$|equality burst at 12|$169,25,289,1393$ start the lifts; 22 changes; listed witnesses absent at inputs 0–3, present 4–23; bit lengths $40029,120022,119958$.|

These are finite trajectories with large, uneven lifts and changing classes. The witness audit recomputes from the states, **not** an assumption that the propagated lower set was always sufficient. By contrast sharp starts $n=8,120$ stop at 64 and 20253600 respectively. The true record refill in §7, the square starts, and the two-step attempt all use the ceiling and gcd, not a solvable residue projection as an orbit. **[OPEN]** There is no verified forward-invariant surviving family or infinite joint induction here.

### 9.3. A bounded-to-large-to-bounded reset on one actual seed [EXACT COMPUTATION]

For $B=43$ the short-run search found a return with a bounded state on each side of a large lift. Start at **$D=5355$, $\xi=43/5355^2$** and do not alter the state. The following table uses $H$ only where rational:

|$i$|$V_i$|$n_i$|$t_i$|$H_i$ when used|
|---|---:|---:|---:|---:|
|0|43|817|817|—|
|1|26002|27132|4|—|
|2|7|6614432|2024|3268|
|3|7|13387608734|8193151|1634|
|4|7|109686699886580017|134255446617601|817|
|5|7|14726036881283565133674287078809|14726036881283565133674287078809|—|

At the return, $M_1=4375035$, $g_1=6783$, $s_1=645$, and $16\cdot26002-645^2=7$. The history was odd: the jump buys two dyadic layers. Two exact doublings spend the even part of the gap. The odd exit has $C=1$ and gives $V_6=103082258168984955935720010719767$. At this cut the orders of $K_6$ at $2,19,43$ are respectively $1,3,2$. The same seed continues through 24 strict steps (bit lengths $152821,458268,458077$ for $n_{23},M_{24},V_{24}$). A separate control, $D=472,V_0=38$, gives $38,2518,2637414,38$, returning to the **same lift** via $t_2=1$, not to the same $M$. These examples came from looking through $2\le V_0\le50$, $M_0<9000$ for large intervening lifts followed by runs; the verifier replays the selected witnesses, not a maximality claim. In neither case is a second future reset inferred.

## 10. External dependencies and progress

|Input|Reliability / status|What is checked or used|
|---|---|---|
|Number-field Subspace Theorem, [Evertse–Ferretti (1.1)](https://annals.math.princeton.edu/2013/177-2/p04)|Classical theorem; 2010 manuscript's formulation in peer-reviewed Annals of Mathematics 177 (2013), 513–590. Not their absolute parametric conclusion.|§4.2 only: fixed finite compositum, all and only archimedean places, local-degree weights and projective max, dimensions $16640$ and $s-1\ge2$, nonzero vectors, finitely many independent bases and positive fixed margins. Both exceptional-space extractions proved there.|
|Elementary Pell, orders, rational and absolute heights|Standard algebra; relevant estimates supplied here.|No primitive-divisor theorem, uniform fundamental-unit bound or assertion about varying exceptional subspaces.|
|[Weil height machine, Silverman notes, Thm. 4.8](https://swc-math.github.io/aws/2024/2024SilvermanNotes.pdf#page=16); [local height / blowup background](https://link.springer.com/article/10.1007/s00605-024-02018-1)|Standard facts; lecture notes for exposition, second reference a published journal article.|§8 only. Smooth projective models, effective divisors, pullbacks off the supports, weighted finite counts. For the point center the ideal calculation is explicit. No GCD inequality from a fixed-field paper is used on moving points.|
|Vojta, bounded-degree proximity inequality (16), [Conjecture 9](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/uniformity-of-quasiintegral-points-of-bounded-degree-in-higherdimensional-orbits/8DAC91A6D2D5322BC5FFD20D3FD62EF5)|**Assumption**, not counted as a refereed theorem; the journal source states it as a conjecture.|Only §8: degree at most four, fixed base per model, finite archimedean set, fixed ample bundle, SNC boundaries, scaled discriminants, every recurring exceptional curve normalized and checked separately.|
|R12-X revised, R12-RT-X, R12-F X12, archive comparison|Internal reports, not independent peer review.|The necessary local steps and the sign graph are rederived. No claim of external priority or formal verification.|
|ES / EffectiveSubspace.lean, moving-target or absolute extensions|Not used.|Neither unconditional infrastructure nor a hidden uniformity assumption.|

|Tier|Claim label|Scope|
|---|---|---|
|1. Full resolution|[OPEN]|No universal termination and no proved infinite rational seed.|
|2. Closing a full branch|[OPEN] unconditionally; [CONDITIONAL — (16)]|The whole subpower branch would close under §8. The whole unbounded branch does not close.|
|3. Specific family|[PROVED — PAPER]|No subpower tail with infinitely many equal-class triples, even across varying fields, or with recurring bounded pairs. Arbitrarily long **finite** bought runs exist; no infinite construction.|
|4. New necessary condition|[PROVED — PAPER]|Localized rigidity, four ratios, delayed own-height price, remaining S transition, sharp square burst, entry and irreversible run charges.|
|5. Equivalence|[PROVED — PAPER] local only|§3.2 gives all small-norm transitions with exact gcd and ceiling filters; no new global rationality iff claimed.|
|6. Finite calculation|[EXACT COMPUTATION] / [REFUTED]|Finite exact search, powers, refills, square starts, failure of witness closure. None proves a limiting claim.|

## 11. Reproduction [EXACT COMPUTATION]

From the lab root, with assertions enabled:

~~~sh
python3 -B theory-exploration/round13/r13-X/verify_r13_x.py
~~~

Observed exit 0. The cell scan uses $8\le M\le480$, $1\le V\le120$, $49V<M^2$ and includes endpoints. It checks the common orders via cleared rational identities, tests the ratio list and the rounding and polynomial reductions separately, and runs the actual ceiling/LCM map for the search. Power witnesses are $(M,V)$ in ratio order, not a single trajectory. The four entries in the refill list are separate experiments. The verifier does not prove the Subspace Theorem, the compactness arguments, (16), or any infinite survival claim.

~~~text
cells [('double', 208), ('end', 1335), ('gap', 771), ('gcd', 49353), ('pell', 302), ('repeat', 82), ('sharp', 2), ('sq', 3080), ('strict', 50148)]
power ratios [(1, 1), (2, 1), (3, 2), (4, 3)] witnesses [(24, 2), (16, 2), (2385, 12), (140, 5)]
odd exits 49 192 exit 3145168096063177073439746
exit factor tests 1960
refill (h,D,V,dyadic price) [(3, 1360149, 28906332847, 3), (4, 44884917, 7869749117566, 6), (6, 365164422987, 32554945267438636231, 15), (8, 362314186440885, 2003045191899419799554437, 28)]
X12 + [(1, 2), (1, 3), (2, 4), (3, 4)]
return 5355 K6 orders [1, 3, 2] bits n23/M24/V24 152821 458268 458077
return 472 lifts [38, 2518, 2637414, 38]
stop index (9 = survived 9) [(0, 25), (1, 19), (2, 12), (3, 7), (4, 1), (9, 6441)]
sharp 8 roots [8, 16, 64] post [17, 1, 0]
sharp 12 roots [12, 29, 246, 4588] post [25, 289, 1393, 460921]
sharp 120 roots [120, 928, 31040, 20253600] post [241, 181, 4, 0]
guard fails [(13, 162, [2]), (63, 1134, [2]), (518, 810, [2, 7]), (60606, 81, [])]
fixed (50, 50) guard misses [] changes 24 bits n23/M24/V24 27478 82339 82241
fixed (144, 169) guard misses [0, 1, 2, 3] changes 22 bits n23/M24/V24 40029 120022 119958
[EXACT COMPUTATION] R13-X PASS
~~~
