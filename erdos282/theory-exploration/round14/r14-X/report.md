SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R14-X · Square bursts, the irrational S exit, and actual returns

## 1. Executive verdict — Round 14 A–E

**[OPEN]** Neither universal termination nor an infinite rational example is established. The task gives letters and work packages rather than a separate questionnaire; the subjects of the answers are explicit below.

|Question|Answer|
|---|---|
|A — original problem and constructive decision|**[OPEN]**. **[EXACT COMPUTATION]** A single cleared seed, $30/56^2$, makes **two** separated small-lift returns, the second to the very same lift 10. Another seed buys dyadic records in both excursions. Neither is a loop of the history.|
|B — varying classes / exhaustiveness (X1)|**[PROVED — PAPER]** Isolate possible S edges, then distinguish recurring bounded-gap equalities, recurring bounded-span dependencies without such equalities, and eventual independence in every fixed window. Rank growth and revisits are not mutually exclusive. **[OPEN]** general subpower exclusion.|
|C — nonadjacent localization (X2)|**[PROVED — PAPER]** Both divisibility and local-order bounds hold. The forcing test must pay for the **later** height. At fixed distance there is a discrete overlap law or absorption. After a block of asymptotically maximal growth up to the return, **only absorption** survives (§4.5).|
|D — last adjacent match (X3)|**[OPEN]** unrestricted irrational S. **[PROVED — PAPER]** A shifted rational square test gives an explicit power burst. A Pell family realizes S with three subpower lifts even in moving classes. The next one and two exit tests reduce to specified simultaneous divisor equations; the small-rational-error and common-inversion arguments fail there.|
|E — exponent and replenishment (X4–X5)|**[PROVED — PAPER]** Recurrent square states force $4/3$, not just $7/6$. **[REFUTED]** Extending this immediate power bound even to one fixed nonsquare class or bounded nonzero square offsets. **[EXACT COMPUTATION]** Two-reset ledgers and a test of a never-return criterion. **[OPEN]** infinite replenishment or infinite avoidance.|

Even complete S exclusion would leave **all sufficiently late adjacent classes distinct**, not close the subpower branch. “Paper” denotes a mathematical argument, not peer review or formal verification.

### Domain and notation

Use the ordinary strict suffix of [revised R12-X](../../round12/r12-X/report.md), [R13-X](../../round13/r13-X/report.md) and [R13-F](../../round13/r13-F/report.md). Removing 1 in the upper window, an infinite unused-square orbit must skip arbitrarily late roots: taking everything from 2 overspends, and a last skip $r\ge2$ leaves less than $1/r^2$ but needs at least $1/(r+1)$ by integration. Restart at a late skip with the ordinary ceiling. Write
$$
 R_i=\xi-\sum_{h<i}1/n_h^2,\quad x_i=R_i^{-1/2},\quad n_i=\lceil x_i\rceil,\quad
 M_i=\operatorname{lcm}(D,n_0,\ldots,n_{i-1}),\quad V_i=M_i^2R_i .
$$
Choose $D$ once, with the reduced denominator of $\xi$ dividing $D^2$. Put $L_i=\log n_i$. Unless discussing small cells, $n_0\ge8$. Strict means $n-1<x<n$; then $0<R'<(n-1)^{-2}-n^{-2}<4/n^3$, so ordinariness persists, $m=n'>n^{3/2}/2$, and on an infinite orbit $R_i\to0$. At $x=n$ subtracting stops. With primes denoting shifts, the actual LCM gives
$$
 (V,U,Z,W)=(V_i,V_{i+1},V_{i+2},V_{i+3}),\quad
 g=(M,n),\quad s=M/g,\quad t=n/g,\quad
 M'=ns=Mt,\quad U=t^2 V-s^2.                                           \tag{1}
$$
Thus $(s,t)=(U,t)=1$, $n\le M<n\sqrt V$ at strict cuts and $m\le M'\le n^2\sqrt V$. Brackets denote positive rational square class, so $[V]=[R]$. Put
$$
 H^2=n^2-x^2=g^2U/V<2n,\quad Q=n/H,\quad x'=nx/H,\quad
 w=(n+x)/H,\quad u=w^2=(n+x)/(n-x).
$$
All real roots are positive. Then $2n/H=w+w^{-1}$, $2x/H=w-w^{-1}$,
$s=\sqrt U(w-w^{-1})/2$, $t=\sqrt{U/V}(w+w^{-1})/2$. An adjacent match means $H$ rational. Use $\mathsf h(r)=\max(|a|,b)$ for reduced $r=a/b$, $b>0$, and $h$ for logarithmic absolute height.

On an infinite orbit $M_i=n_i^{1+o(1)}$ iff $V_i=n_i^{o(1)}$, by $(n_i-1)\sqrt{V_i}<M_i\le n_i\sqrt{V_i}$. For any **fixed** number of offsets, subpowers can be measured at the first root by the upper bound for $m$. The lower growth inequality gives $L_{i+d}\ge(3/2)^d(L_i-\log4)+\log4$.

## 2. X4 — one cut versus a delayed cost

### 2.1. Sharp elimination [PROVED — PAPER]

If $V=b^2$ and the step is strict, $0<nb-M<b$ is a positive multiple of $g$. Hence $g<b$, $s>(n-1)b/g$, so $s\ge n$ for $n\ge2$. With $k=tb-s\ge1$,
$$
 U=k(2s+k)\ge 2s+1,\qquad
 m-1<\frac{ns}{\sqrt U}<n\sqrt{s/2}
         \le (ns)^{3/4}/\sqrt2,\qquad
 (M')^3>4(m-1)^4.                                                       \tag{2}
$$
The last weak inequality uses exactly $n\le s$. Strictness at $m$ is not required. Equality in $U\ge2n+1$ requires $k=1,s=n$, so $tb=n+1$ and $t\mid n$ give $t=1$, $g=n$, $M=n^2$, $b=n+1$. Conversely $M/b=n-1+1/(n+1)$. Here $m=\lceil n^2/\sqrt{2n+1}\rceil$ and $(M')^3/(m-1)^4\to4$; neither strict inequality becomes equality at a finite cut. The exponent at this **successor** tends to $4/3$, not a global sharpness claim.

For $n\ge2$, $x'>n(n-1)/\sqrt{2n-1}>1$ by monotonicity in $x$. So $m\ge2$; $n=2,M=4,b=3$ really gives ordinary $m=2$. This is not imposing the unused-root rule on small cells. At $n=1$ if admitted, $s\ge1$ directly and $m=1$ makes the power inequality trivial, not a log estimate. The endpoint $b\mid M$ has no positive successor. For $m=2$ use (2) directly, not division by $\log(m-1)$. One cannot generally replace $m-1$ by $m$: at $n=3,M=9,b=4$, $m=4$ and $729<1024$.

On one ordinary infinite orbit infinitely many square remainders give infinitely many successor indices tending to infinity. Divide $3\log M'>4\log(m-1)+\log4$ by $3\log m$:
$$
                    \limsup_j\log M_j/\log n_j\ \ge\ 4/3 .
$$
No past product estimate is needed. Every fixed measurement scale has this limsup bound: enlarging the seed to a common clearing multiple changes each LCM by a bounded factor. The pointwise constant uses clearing. For $\xi=9/625$, $n=9$, $m=\lceil225/\sqrt{104}\rceil=23$, the raw seed 1 gives $M'=9$ and fails (2); at $D=25$ it holds.

### 2.2. What generalizes [PROVED — PAPER] / [REFUTED]

For any strict step set $\beta=t\sqrt V-s>0$. Exactly
$$
 \frac{(M')^3}{(x')^4}=\frac{U^2}{ns}
 =\frac{\beta^2(2s+\beta)^2}{ns},\qquad
 \beta<\sqrt V/g,\qquad s>(n-1)\sqrt V/g .
$$
Thus $\beta\ge c>0$ gives $(M')^3>4c^3(1-1/n)(m-1)^4$; even $c=n^{-o(1)}$ preserves the limiting exponent. More generally the successor log excess is $\log U/(2\log m)+O(1/(m\log m))$. A subpower $U$ at $m$ precludes **every** uniform positive immediate excess.

* For any fixed squarefree $A>1$, take $T^2-Ay^2=1$, $D=M=Ay$, $V=A$. Then $n=T$, $g=1$, $U=A$, and $m\sim T^2$. Indeed $T-y\sqrt A=1/(T+y\sqrt A)$ and $(T,Ay)=1$. For existence, pigeonhole fractional parts of multiples of $\sqrt A$ to get unbounded $v$ with $|v\sqrt A-u|\le1/v$. Their nonzero integral norms $u^2-Av^2$ are bounded. Choose two increasing positive elements of one norm congruent coefficientwise modulo its absolute value. Dividing the larger by the smaller via the conjugate gives an element of $\mathbb Z[\sqrt A]$ of norm 1 greater than 1. Take powers.
* This defeats bounded kernel, finite support, or a subpower upper bound allowing that class. Even growing kernels can be arbitrarily slow: take $A=r^2+1$ (not necessarily squarefree), use powers of $(r+\sqrt A)^2$, and choose successive $r$ multiples of all earlier $A$'s. The nonsquares have pairwise coprime squarefree parts $>1$; make $T$ as large as desired at each choice. More generally for $V=A b^2$, exactly the small outputs $1\le U\le B$ come from $s^2-A(bt)^2=-U$, $(s,t)=1$ and $0<gU<\sqrt V(t\sqrt V+s)$, with $n=gt,M=gs$ in range. The last inequality is precisely the strict ceiling, not an incoming-history guarantee.
* If $V=b^2\pm\Delta$, then $|t\sqrt V-tb|=t|\Delta|/(\sqrt V+b)$. For integral $b$, if this is at most $1-c$, $0<c\le1$, and $s\ne tb$, then $\beta\ge c$ by integrality. Equality $s=tb$ requires $t=1$ and the plus side. For $V=b^2+1$, $M=b^3$, $n=g=b^2$ one has $U=1$ and an endpoint at $m=M'$. Replacing 1 by 2 gives $U=2$ and strict continuation: $0<b^2-b^3/\sqrt{b^2+2}<1$. For the minus side take $A=b^2-1$, $b\ge3$, and arbitrarily high powers of $b+\sqrt A$ in the preceding Pell construction. Then $U=V=b^2-1$ can be subpower in $m$ even as $b\to\infty$. Both offsets are $o(b)$. For rational $b$ of denominator $q$ the spacing is at least $1/q$ off equality, so replace $1-c$ by $1/q-c$; the integer examples already refute a universal claim.
* A repeated-class run need not pay at any **fixed** offset. For $T^2-2y^2=1$ take $V=2,M=2y\,2^r$, $2^r<T$. Then $n=2^rT$, $g=2^r$, $U=2$. Squaring the unit replaces $(T,y)$ by $(2T^2-1,2Ty)$, and the LCM is exactly $2(2Ty)2^{r-1}$. This iterates $r$ times. At $g=1$ the root $T$ gives next root $T^2$ and another lift 2 (its gcd with $2yT$ is $T$). Thus both D and R below can be cheap. Entries vary with $r$.

### 2.3. D/R and the integral exit prices [PROVED — PAPER]

For a match let $Y_0=n^2/H-H/2$. Then $x'^2=Y_0^2-H^2/4$. D is $m=Y_0$ and gives $H'=H/2,Q'=2Q^2-1$. R is $m=n^2/H$, giving $H'=n,Q'=Q$; it requires $H<2$ since $m-x'>H/2$. These are exact transitions. For nonintegral matches §3.1 proves the delayed subpower obstruction, including the R exception. Here is the stronger integral calculation of the R13-F setting, independent of the size of $V$.

Write $H=h,Q=T$ both positive integers. Then $n=hT$, $x=h\sqrt{T^2-1}$, $h<2T$. Since $0<Y_0-x'=h/[2(T+\sqrt{T^2-1})^2]<1/2$, even $h$ forces D, $h=1$ forces R. For odd $h>1$ put $a=(h-1)/2$. Then
$$
 m=hT^2-a,\quad E=m^2-x'^2=hT^2+a^2,\quad
 J_*=\gcd(m^2,n^2(T^2-1))=(a,T)^2\gcd((a+1)^2,T^2-1).
$$
Indeed $(m,h)=1$, $m\equiv-a\bmod T$, $m\equiv a+1\bmod(T^2-1)$. Since $(g')^2\mid UJ_*$ by $(M')^2=U n^2(T^2-1)$,
$$
 Z=\frac{UE}{(g')^2}\ge E/J_*\ge16T^2/h^3.                            \tag{3}
$$

For completeness odd $h>1$ cannot give another integral alignment. If the new parameters are $G,S$, then $GS=m$, $G^2(S^2-1)=h^2T^2(T^2-1)$. Write $T^2-1=d b^2$ with $d>1$ squarefree. Both Pell solutions are powers $\epsilon^j=s_j+b_j\sqrt d$ of the least norm-one unit greater than 1 in this order (divide by powers until in $[1,\epsilon)$). Here the $s_j$ are local Pell coefficients. Let $T=s_f,S=s_l$. Then $2G b_l=h b_{2f}$, $2G s_l=h s_{2f}+1$. Subtracting via the unit inverse gives $b_l=h b_{2f-l}$. Thus $z=2f-l>0$ divides $l$: modulo $b_z$ the addition law reduces $b_l$ to $s_z^{\lfloor l/z\rfloor} b_{l\bmod z}$, and $(s_z,b_z)=1$ with the $b_j$ strictly increasing. If $l=z$ then $h=1$; if $l=2z$ then $h=2s_z$. Otherwise $l\ge3f/2$, $z\le f/2$, and
$h\ge(\epsilon^{3f/2}-\epsilon^{-3f/2})/(\epsilon^{f/2}-\epsilon^{-f/2})=2T+1$. All impossible.

After a maximal string of $r\ge1$ doubles the remaining odd $h$ is $<T_0$, the new $T\ge T_0^{2^r}$ is odd. If $h>1$, (3) gives $Z\ge16\sqrt T\ge m^{1/5}$ and for $r\to\infty$ gives $Z\ge m^{1-o(1)}$. If $h=1$, R gives the last alignment $(h,T)=(T,T)$, now with $(a,T)=1$ and $J_*\le 2(T+1)$ by factoring $T^2-1$. Thus $Z\ge T^2/3\ge m^{2/3}/3$ there. An initial R with even $T$ starts a doubling string; odd $T$ gives the same last alignment. At the last alignment $E\asymp m$ and $n''\asymp m^{3/2}$ since $x''=m\sqrt{m^2/E-1}$. Equal-lift edges are aligned by (1). Infinitely many equal-lift triples force limsup at least $1+1/15$; arbitrarily long constant runs force at least $1+2/9$ since there can be at most two repeats and the double count is unbounded. Each such schedule ends so recurring triggers have unbounded exit indices. These costs are at exits, not $4/3$ at the next cut.

## 3. X3 — what remains at Row S

### 3.1. Why S really is the last adjacent case [PROVED — PAPER]

Here and in §4 work on a subpower tail. In this subsection the exclusion of the other rows even works if every sufficiently late lift is $\le n_i^{10^{-12}}$. At a local start with $L=\log n$, set $P=n^{10^{-10}}$; the four lifts through offset 3 are $\le P$ since each next root is at most the current root cubed. Recenter as necessary. Squares are absent by (2).

For a match, §4.1–2 below with $j=i+1$ gives $u'=u^{l/k}$ in lowest terms with $k\le128,l\le256$. Write $u=\gamma^k$, $u'=\gamma^l$, via Bézout, $T_0=\log w\ge L/2$, $e_0=(2k,l)$. The common order for $X=u^2,Y=u'$ is bounded by $h(\gamma^{e_0})+\log2$: at every common place the Bézout product is equally close or closer to 1. Also
$$
 \log s'-\log g-2\log P\le\mathcal G,\qquad
 h(\gamma)\le(T_0+\log P)/k.
$$
The first bound uses $s'\mid gst$ and (9) below, the second simultaneous inversion and the trace denominators. From $H<w$ (equivalently $n-x<1$), $H/g=\sqrt{U/V}$ and $x'=H(w^2-w^{-2})/4$,
$$
 \log g\le T_0+2\log P,\quad
 |\log m-2T_0-\log g|\le4\log P,\quad
 |\log s'-(l/k)T_0|\le2\log P .
$$
Moreover $(w')^2>2m-1$ gives $\log g\le(2l/k-2)T_0+4\log P$. Combining gives
$$
 l-e_0\le\min(k,2l-2k)+(10k+e_0)\log P/T_0.
$$
The error is $<1$, so drop it. For odd $l$, $2k-1\le l\le k+1$; for even $l$, $2k-2\le l\le k+2$ and $k$ is odd. Only $1,2,3/2,4/3$ survive. In the subpower limit $3/2$ forces $\log g/T_0\to1$ by the same inequalities with $\log P=o(L)$ (take $P$ at least 100 and the local lifts). Thus $\log m/\log n\to3/2$, in particular within R13-F's $8/5+o(1)$.

Put $J_0=H'$, $C=2(m-Y_0)$, $T=2m/J_0$. The equations
$$
 J_0^2=Cm+(H^2-C^2)/4,\qquad
 J_0=\frac H2\frac{w^2-w^{-2}}{w'-1/w'}
$$
follow from $x'$ and $m$. For $V=A b^2,U=A c^2$, $H=gc/b$, $n^2/H=gbt^2/c$, so $\operatorname{den}(C)\mid bc\le P$. Since $0<Y_0-x'=H^2/(4(Y_0+x'))=O(n^{-1/2})$, the ceiling implies $0\le C<2$ eventually. Substitution of $w'=w^{l/k}$ yields the following table ($e=C/2$ on non-D rows). In S use $w=\lambda^2,w'=\lambda^3,a=\lambda+\lambda^{-1}$, $z=a^2-2$; in row T use $w=\lambda^3,w'=\lambda^4,z=\lambda^2+\lambda^{-2}$. For instance $\lambda^3+\lambda^{-3}=a(z-1)$ and $\lambda^3-\lambda^{-3}=(\lambda-\lambda^{-1})(z+1)$.

|Row|$l/k$|$C$|$J_0$|$T$|
|---|---:|---|---|---|
|D|2|0|$H/2$|$w^2+w^{-2}$|
|R|1|$H$|$n$|$2n/H$|
|S|$3/2$|$H/(z+1)$|$eaz$|$a(z-1)$|
|T|$4/3$|$H/z$|$e(z^2-1)$|$z^2-2$|

In S, $z=2n/H$ is rational; in T, $z=H/C$ is rational. For non-D, $J_0^2\ge m/(2P)$ eventually. At a new match with this gap only D or S can follow: R requires gap $<2$, and T requires gap $<2z$ where $z\le2w^{2/3}$ in its own notation. This gives $H=O(n^{2/5})$ for T since $w\le2n/H$, too small at the new cut.

If R is followed by S, the new $C$ is $nH/(2n+H)$. Writing $H=h/b$ with $h,b\le 2P$, the denominator before reduction is $2nb+h$; its gcd with $nh$ is at most $h^2$. This violates the new denominator bound $\le P$. If S with rational $a$ is followed by S, the new $C$ is
$$
                 e\,a(a^2-2)/(a^3-3a+1).
$$
For $a=p/q$ reduced, $q^2=\operatorname{den}(z)\le P$, and the two integral homogenizations of the displayed polynomials have gcd 1. Primes of $q$ are excluded; at all others the denominator reduces to $1-a$ modulo $a(a^2-2)$, and 1 is not a root of the numerator. Thus the reduced denominator is at least $p^3/(4P)$ eventually after multiplication by $e$; $p\ge a>n^{1/4}$ since $z=2n/H>\sqrt{2n}$. Again impossible. T followed by S gives new $a=z$ rational, so D must then follow. Thus except for irrational S every match forces D within two transitions or is already D.

At D, $H^2+2mH-2n^2=0$ makes the rational $H$ integral and even; D halves it, so there is a first failure. At that failure write $r$ for the preceding root. Then $n=r^2/(2H)-H$ and $r>2H^2$, hence $H\le n^{1/3}$. S would have $H=C(z+1)\ge 2n/(PH)$, impossible. T would have $H=Cz\ge w^{2/3}/P\ge(n/H)^{2/3}/P$, also impossible. R requires the integer $H=1$, giving $n=r^2/2-1$ odd ($r$ even), $J_0=n$. R must be followed by D, impossible at this odd gap. Thus repeated D/R, T or rational-S occurrences on an infinite orbit force limsup at least $1+10^{-12}/2$ by contraposition. The $P$ bounds are local at each new start, not propagated by an unbounded number of cubings.

### 3.2. Exact remaining exit and the two-step obstruction [PROVED — PAPER]

In irrational S the first ceiling gives $0<C<1$: $n-x=H/w=C(z+1)/w>C$. Now
$$
 n=Cz(z+1)/2,\quad m=Cz(z-1)(z+2)/4,\quad
 x''=\frac C8 f(z)\sqrt{z-2},\qquad f(z)=z(z^2-1)(z+2).              \tag{4}
$$
Indeed $x'=H z\sqrt{z^2-4}/4$ and $x''=x'T/2$. Also
$$
 z^2-4=4s^2/U,\quad [Z]=[U(z+2)]=[z-2],\quad [U]=[z^2-4].
$$
At odd primes outside $U$, $z=2bt/c$ is integral and the two factors $z\pm2$ cannot both vanish, so each has even order. Retain the dyadic prime. On the tail $z\pm2$ and their product are nonsquares: the plus sign by hypothesis, the other two by (2). The two nontrivial classes $[U]$ and $[Z]$ are distinct. Hence for $X=(u')^2$, $Y=u''$ all four real sign choices occur, one for each independent flip of $\sqrt U,\sqrt Z$. The archimedean contribution to $h(X^a/Y^b)$ is
$\max(a\log X,b\log Y)/2$ for positive integers $a,b$ by summing the four positive parts. Including $u$ does not supply a third direction: $u^3=(u')^2$. At the next step, if $[W]=[Z]$ the adjacent test instead requires a **second S** on a subpower tail; if $[W]=[U]$ the returns of distances two and three in §4 apply, not an adjacent common flip. For a class distinct from both, neither pair with the new class has synchronous inversion.

Here is the loss in rational rounding. Write $p=n''$, $G=(p,M'')$, $D_0=(T^2-2)/2$ and $F=2p-J_0D_0$. We have $|F|\le 2+O(m^{-1/2})$, but its conjugate is $2p+J_0D_0\sim4p$. The rational-gap reduction that would bound $G$ by a small integer uses $F^2-J_0^2$. Here
$$
 F^2-J_0^2=4p^2-4pJ_0D_0+4x''^2,\qquad
 N(F^2-J_0^2)=16\big((p^2-x''^2)^2-p^2J_0^2\big).                   \tag{5}
$$
Indeed $J_0^2(D_0^2-1)=4x''^2$. After clearing $Z$ and the rational denominators, both $p$ and $x''^2$ already carry $G$; the norm is automatically divisible by $G^2$ after clearing. This congruence gives **no extra restriction**, rather than a small nonzero resultant as for a rational $F$. One cannot round the conjugate as a second positive ceiling.

More explicitly, let $B=M''=\sqrt Z\,x''$ at the actual scale. A strict exit to a proposed $W>0$ is equivalent to the existence of positive integers $q,r$ with
$$
 q\mid B,\quad q^2+W=Zr^2,\quad(q,r)=1,\quad
 0<(B/q)W<\sqrt Z(r\sqrt Z+q),\quad p=(B/q)r .                    \tag{6}
$$
Here $q=s''$, $r=t''$. The inequality is exactly $0<p-x''<1$; coprimality makes $G=B/q$ exact. For a second strict exit replace $(B,Z,W)$ by $(Br,W,V_{i+4})$ in (6), without any free choice of a new history. If the first pair is another match then additionally (4) at that new start requires $x''^2=C_2^2(z_2+1)^2(z_2^2-4)/4$ on a subpower tail. Otherwise an irrational next rounding has the same norm identity as (5) with shifted indices, using $2n'''-H''((2p/H'')^2-2)/2$. This proves an exact barrier for these **specific** one- and two-step tests: the simultaneous small-norm divisor conditions remain; sign cancellation and norm divisibility do not solve them. It is not an impossibility theorem for all arguments of length two.

### 3.3. Genuine S prefixes, not formal parameters [PROVED — PAPER]

Take any integer $a_0\equiv2\bmod4$, $a_0\ge2$, $A=a_0^2-1$ (not required squarefree). For odd $k\ge3$ let
$$
 T_*+y\sqrt A=(a_0+\sqrt A)^k,\quad z=2T_*,\qquad
 D=M=(2T_*+1)Ay,\quad V=4A.
$$
Write $t_*=T_*$. Then $t_*\equiv2\bmod4$ by the odd power trace recurrence (advancing by two uses multiplier $4a_0^2-2$ and subtracts the preceding odd trace; the first two are $a_0,4a_0^3-3a_0$). Further
$$
 t_*-1=(a_0-1)q^2,\qquad t_*+1=(a_0+1)r^2,\quad qr=y.
$$
Indeed for $v=a_0+\sqrt A$ take the quotients $(v^{k/2}\pm v^{-k/2})/(v^{1/2}\pm v^{-1/2})$ with like signs: symmetric integral Laurent polynomials in $v$ by geometric sums, hence integers by $v+v^{-1}=2a_0$. Squaring gives the formulas.

Set $C=1/2$. The two integers in (4) give the true ceilings: $x=(2t_*+1)\sqrt{t_*^2-1}/2$ has $n-x=(2t_*+1)/(2(t_*+\sqrt{t_*^2-1}))\in(0,1)$; $m-x'=C/2+Y_0-x'\in(0,1)$ by the displayed estimate for $Y_0-x'$ (here $z\ge52$). Explicitly $Y_0-x'=H/(2w^2)$ and $H=(z+1)/2$, $w>z/2$, so the error is below $(z+1)/z^2$. The first gcd is $2t_*+1$ since $(t_*,Ay)=1$, giving $U=A$. At $m$ the gcd is $t_*(a_0+1)r/2$: after removing $t_*/2$ and $(a_0+1)r$ the remaining factors are $(2t_*+1)(a_0-1)q$ and $(2t_*-1)r$, coprime since $(a_0-1)q\mid t_*-1$, $r\mid t_*+1$ and $t_*$ is even. Thus $Z=U J_0^2/(g')^2=2(a_0-1)$, and $z+2=2(a_0+1)r^2$ is nonsquare. The values $n,m$ give $H=C(z+1)$ and $2m/J_0=\sqrt{z+2}(z-1)$, which determines $w'=\lambda^3$ uniquely from $w=\lambda^2$. All three cuts are strict, the last by nonsquareness of $Z$.

Taking $k\to\infty$ gives subpower lifts through $Z$, uniformly even for growing $a_0$ since $\log A=O(\log t_*/k)$. To force distinct classes choose successive $a_0$ of order one at 2 divisible by all earlier odd $A$'s (take twice their product). Then the nonsquare $A$'s are pairwise coprime. This refutes exclusion just from support, the first two roundings, gcds and three small lifts. It does **not** assert subpower $W$ in this family. With fixed $a_0$ the fixed-menu argument in §5 in fact forbids that asymptotically. Separately the exact seeds $(5630366,2583)$ and $(15912,975)$ give S and **two** more equal-lift steps, respectively $287\to574\to574\to574$ and $39\to3\to3\to3$ after the first subtraction. These are finite controls, not sequences of asymptotically light five-cut windows.

### 3.4. An additional S exclusion: shifted rational squares [PROVED — PAPER]

Suppose in (4) that $z=d+y^2$ with $d,y$ rational, $y>0$, and put $B_0=z^{10^{-6}}$. Assume
$$
 \max(\mathsf h(d),\mathsf h(C),\operatorname{den}z,Z)\le B_0,
 \qquad d\notin\{-2,2\}.
$$
Then at sufficiently large $z$ the next lift satisfies **$W>z^{1.9}$**. In particular a subpower tail cannot have such S cuts with a subpower-height displacement. The excluded shifts would give rational $a$ or a square $Z$ already. This includes $z$ square; small *real* displacement without the denominator bound is not enough.

Write $f(Y+d)=\sum_{i=0}^4 f_iY^i$ and $h_j=\binom{1/2}j(d-2)^j$. Put
$$
 P_d(Y)=\sum_{i=0}^4 f_i\sum_{j=0}^i h_jY^{i-j},\qquad
 L_d=\sum_{i=0}^4 f_i h_{i+1}.
$$
Taylor expansion of the square root with $|(d-2)/y^2|<1/2$ gives
$$
 8x''/C=yP_d(y^2)+L_d/y+O(B_0^6/y^3).
$$
The error follows termwise by retaining $j\le i+1$ for $y^{2i+1} f_i$, since $f_i=O(B_0^{4-i})$. For $k$ in the ordered list $0,1,-1,2,-2$, let $P_k^*=P_d(k-d)$ and $B_k=(k-d)(P_k^*)^2$. Over rational $d\ne\pm2$:
1. $L_d\ne0$ and all $P_k^*\ne0$;
2. the five $B_k$ are pairwise distinct.

Here is a finite polynomial proof. Take in order $L_d$, the five $P_k^*$ and the ten $B_k-B_l$ in list-pair order. Remove all factors $d-2,d+2$ and primitive-normalize over the integers. The following primes respectively do not divide the leading coefficient and give **no** zero among residues $0,\ldots,p-1$:
$$
 11;\quad13,19,3,13,11;\quad19,13,29,19,11,11,17,31,11,19 .
$$
This is a rational-root certificate (a reduced denominator must divide the leading coefficient). To reproduce the reductions, start with coefficients of 1, multiply successively by $Y+d-k$ for $k=0,-1,1,-2$, and use $h_j=h_{j-1}(3-2j)(d-2)/(2j)$. The verifier reconstructs the degree $\le9$ polynomials by exact interpolation at $0,\ldots,9$, divides out the factors and checks every residue. For example the primitive residual for $L_d$ is $63d^3+70d^2-28d+40$ up to sign.

Let $\delta=8p/C-yP_d(y^2)$. Since $\operatorname{den}y\le B_0$, the polynomial coefficients have a common denominator $\le B_0^6$ (fixed powers of 2 times $\operatorname{den}(d)^5$), and $0\le p-x''<1$, we have $\mathsf h(\delta)\le B_0^{20}$ for large $z$: the denominator is $\le B_0^{16}$ and the absolute value $\le 9B_0$. Also $B_0^{-6}\le|L_d|\le B_0^6$. Thus if $\delta\ne0$ its spacing dominates the tail; if it vanishes the nonzero $1/y$ term dominates the error. In either case
$$
                 p-x''\ge B_0^{-25}z^{-1/2}.
$$
In particular this cut cannot stop. Consider the rational polynomial
$R(X)=(X-d)P_d(X-d)^2-\delta^2$. Then $R(z)=(8p/C)(8p/C-2\delta)$. For all but at most one $k$ above, $R(k)\ne0$. At each such safe factor,
$$
                \gcd(p,|\operatorname{num}(z-k)|)\le B_0^{200}.
$$
Indeed multiply $R$ by a common denominator $\le B_0^{80}$ also clearing the coefficients of $p,p^2$ on the right (the polynomial part has degree at most 9 in $d$ with fixed dyadic constants, the remaining terms use at most $\operatorname{den}(\delta)^2|\operatorname{num}C|^2$). Multiply the evaluated identity further by $\operatorname{den}(z)^9$. Modulo that gcd it reduces to the same multiplier times $R(k)$; it is nonzero of absolute value $\le B_0^{200}$ since $|R(k)|\le B_0^{41}$ eventually. No assumption on coprimality among the five numerators is needed.

Finally $G^2$ divides $(M'')^2=Z C^2 f(z)^2(z-2)/64$. Take numerator products; each safe factor has multiplicity at most two, so its contribution to the gcd with $p^2$ is at most $B_0^{400}$. One unsafe numerator costs at most $(2B_0 z)^2$. Thus $G^2\le B_0^{2100}z^2$. With $x''\ge z^{9/2}/B_0^2$,
$$
 W=Z(p-x'')(p+x'')/G^2\ge z^2/B_0^{2127}>z^{1.9}.
$$
This is a genuine power bill on a restricted S family ($n'''\le n''^2\sqrt Z\le z^{10}$ eventually, hence $W>(n''')^{0.19}$). It is not the general S exclusion. On a subpower tail $\operatorname{den}z,\mathsf h(C),Z=z^{o(1)}$ by §3.1, so the missing input is a **small-height** shift or another way to control (6).

## 4. X2 — same class at two different times

### 4.1. Exact local calculation [PROVED — PAPER]

Let $j>i$, $S=s_it_i$, $J=J_{ij}=(S,s_j)$. Without any dynamical, class or clearing hypothesis beyond positive integral roots and one LCM history,
$$
 S\mid M_{i+1}=g_iS\mid M_j=g_js_j,\qquad
 S/J\mid g_j\mid n_j,\qquad J\ge S/g_j.                            \tag{7}
$$
Cancel $J$ and use $(S/J,s_j/J)=1$. In particular the inequality holds even if the right side is below 1. When $j=i+1$, also $s_j/J\mid g_i$, so $J\ge s_j/g_i$; do not silently use this stronger reversed estimate at general distance.

Now assume actual strict cuts at $i,j$, integral lifts, and write $U=V_{i+1},\,B=V_{j+1}$ in this section. Set $X=u_i^2,Y=u_j$. Use a number field containing the two quadratic radicals. At $v\mid p$ use the additive order $v^*(p)=1$, weight $\lambda_v=[K_v:\mathbb Q_p]/[K:\mathbb Q]$, and weighted log $\log|\cdot|_v=-\lambda_v v^*(\cdot)\log p$. At infinity use the analogous local-degree weights. Thus weights above each rational place sum to 1 and the logs sum to 0 on a nonzero element (the rational norm product formula). Use $h(a)=\sum_v\log^+|a|_v$, and $\mathcal B(a)=\sum_{v\nmid\infty}|\log|a|_v|$. Define
$$
 \mathcal G(X,Y)=\sum_{v\mid p,\ p<\infty}\lambda_v\log p\,
       \max(0,\min(v^*(X-1),v^*(Y-1))).
$$
Expanding $u$ or using $w-w^{-1}$ gives
$$
 u_i+u_i^{-1}=2+4s_i^2/U,\quad
 (X-1)^2/X=16V_i S^2/U^2,\quad
 (Y-1)^2/Y=4s_j^2/B.                                                 \tag{8}
$$
For any $a\ne0,1$, a nonunit has $v^*((a-1)^2/a)=-|v^*(a)|$ and a unit has twice the order of $a-1$. Thus the common contribution at **every** extension of $p$, before weighting, is
$$
 \left[\min\left(v_p(S)+v_p(4)+\tfrac12v_p(V_i)-v_p(U),
                v_p(s_j)+v_p(2)-\tfrac12 v_p(B)\right)\right]_+
$$
in units $\log p$. Fractional orders cause no loss. In particular the 2-corrections are **positive** 2 and 1. Removing the denominators for an upper bound or charging both for a lower bound gives
$$
 \log J-\log U-\tfrac12\log B\le\mathcal G
 \le\log J+\log8+\tfrac12\log V_i,\qquad
 \mathcal B(X)+\mathcal B(Y)\le2\log U+\log B.                       \tag{9}
$$
The last inequality follows because at a nonunit the trace has pole order equal to the absolute order. Nothing here requires same class, unramified primes or any deleted prime.

### 4.2. Exact comparison and the height scale [PROVED — PAPER]

Now assume $[V_i]=[V_j]\ne1$. On a subpower tail trivial classes have already disappeared by (2). Work inside this sample's real quadratic field. Both conjugations invert simultaneously. Let $\alpha=\log X,\nu=\log Y$, $A_*=\max(\alpha,\nu)$, $a_*=\min(\alpha,\nu)$. For $T=X^a/Y^b$ with positive integers $a,b$, the exact height is
$$
 h(T)=\tfrac12|a\alpha-b\nu|+
      \tfrac12\sum_{v\nmid\infty}|a\log|X|_v-b\log|Y|_v| .             \tag{10}
$$
The two archimedean logs cancel in the signed sum, hence the finite ones do too. At every common place signed powers preserve closeness to 1. If $T\ne1$, the product formula for $T-1$ gives $\mathcal G\le h(T-1)\le h(T)$: even at infinity all conjugates are positive, so $|r-1|\le\max(1,r)$ there. One could add $\log2$ for the usual less precise triangle bound. For isolated **trivial** equal classes, $X,Y$ are positive rationals instead. Equation (10) and the comparison still hold: the product formula writes height as half the total absolute log sum, now with a single real log. There is no small-boundary inference in that case; already $\mathcal B(X)\ge\log X$.

Consequently, for a prescribed integer budget $N$, the exact strict comparison using the lower bound (9) is
$$
 \log J>\log U+\tfrac12\log B+
    \min_{1\le a,b\le N}\left\{\tfrac12|a\alpha-b\nu|
                      +\tfrac12\mathcal B(X^a/Y^b)\right\}.             \tag{11}
$$
It forces equality for a minimizing pair. With the actual common order, replace the left side minus the two costs by $\mathcal G$. This is the threshold **for the indicated certificate**, not an assertion that falling short logically precludes a relation.

For an a priori bound, pigeonhole the fractional parts of $q a_*/A_*$, $0\le q\le N$, in $N$ equal intervals. If $N>A_*/a_*$ the difference gives a nonzero integer multiplier of the larger log and both multipliers are at most $N$. A sufficient test is therefore
$$
 \boxed{\quad N>A_*/a_*,\qquad
 \log J>\frac{A_*}{2N}+\frac{N+1}{2}(2\log U+\log B).\quad}           \tag{12}
$$
No loss depending on the quadratic field occurs. For example at $j=i+1$ with the light lifts of §3.1, $g_i<\sqrt{2nV_i}$ and $s_j>(m-1)/\sqrt{2m}$ by $g_j<\sqrt{2mV_j}$. Thus $\log J\ge(1/4)L_i-\frac12\log P-O(1)$. Since $\sqrt{2n-1}<w\le2n\sqrt V$ and similarly at $m$, we have $L_i\le a_*\le A_*\le 5L_i$ eventually. Test (12) works with $N=64$. This completes the power input used in §3.1 without using the row conclusion.

Generally on the tail
$$
 (2-o(1))L_i\le\alpha\le(4+o(1))L_i,\qquad
 (1-o(1))L_j\le\nu\le(2+o(1))L_j,\qquad h(Y)=\nu/2+o(L_j).
$$
For fixed $d=j-i$, $L_j/L_i$ lies between $(3/2)^d-o(1)$ and $2^d+o(1)$. A uniform $\log J\ge\delta L_j$, $\delta>0$, suffices with a fixed $N$ (e.g. any integer $N>\max(8\cdot2^d,4/\delta)$ eventually). For unbounded gaps tending to infinity,
$\log J\le\log M_{i+1}\le(2+o(1))L_i=o(L_j)$ and $\nu/\alpha\to\infty$. No bounded positive $a,b$ can even balance the logs, regardless of any lower bound $\delta L_i$. Also $\log B=o(L_j)$ need not be $o(L_i)$. This refutes the scale conversion, not the existence of returns. §4.3 proves necessity of a positive later-height fraction for **uniformly bounded** relations at fixed distance.

### 4.3. Forced powers have a discrete overlap and a class consequence [PROVED — PAPER]

On any subsequence of fixed distance with bounded relations, pass to fixed coprime $l,k>0$ such that $u_j=u_i^{l/k}$ ($l/k=2a/b$ reduced). Choose $c,d_0$ with $ck+d_0 l=1$; $\gamma=u_i^c u_j^{d_0}>1$ satisfies $u_i=\gamma^k,u_j=\gamma^l$. Its conjugate is its inverse. Put $e=(2k,l)$, $D_i=\log w_i$. For $X=\gamma^{2k},Y=\gamma^l$ the common positive order is **exactly** that of $\gamma^e-1$ at each finite place: one direction uses powers, the other Bézout and units. Since $\log\gamma=2D_i/k\to\infty$ and $\mathcal B(\gamma)\le\mathcal B(u_i)/k=o(L_i)$, the total positive finite order of $\gamma^e-1$ is $eD_i/k+o(L_i)$. Indeed its signed archimedean log sum is $(e/2)\log\gamma+\log(1-\gamma^{-e})$; finite poles cost at most $e\mathcal B(\gamma)$. Applying (9), then repeating with $Y^2$ and the squared version of (8) at $j$, yields
$$
 \log (S,s_j)=\frac{e}{k}D_i+o(L_i),\quad
 \log (S,t_j)=\frac{2-e}{k}D_i+o(L_i),\quad
 \log w_j=\frac lk D_i .                                               \tag{13}
$$
For the second formula use $(2k,2l)=2$ and $(s_j,t_j)=1$. In particular bounded dependence really implies $\log J\gg L_j$ at fixed distance. Conversely if $\log J=o(L_i)$ then $\log(S,t_j)=o(L_i)$ too: a positive fraction for $(S,s_jt_j)$ would force a bounded relation by (12) with $Y^2$ (finite cost $2\log B$, lower cost $\log U+\log B$), contradicting (13). Thus absorption need not mean another record at the same primes.

Define $T_0(X)=2,T_1(X)=X,T_{r+1}=XT_r-T_{r-1}$ locally in §4 and let $z_*=\gamma+\gamma^{-1}\in\mathbb Q$. Then $T_r(z_*)=\gamma^r+\gamma^{-r}$. From $(u_h+1)^2/u_h=4t_h^2V_h/V_{h+1}$, the class multiplier for the next edge is $[T_r(z_*)+2]$ at exponent $r$. For even $r$ this is trivial since $T_{2a}+2=T_a^2$; for odd $r$ it is $[z_*+2]$ since $(v^r+v^{-r})/(v+v^{-1})$ with $v=\sqrt\gamma$ is a symmetric integral Laurent polynomial in $\gamma$. Thus:

* even $k$ or even $l$ forces a match at the corresponding endpoint, necessarily S late;
* if both outgoing edges change class, both exponents are odd and **$[V_{i+1}]=[V_{j+1}]$**. For instance A–B–A extends to A–B–A–B, A–B–C–A to A–B–C–A–B. This conclusion needs the power and both changes; it is not free periodicity.

### 4.4. Exact intermediate substitution and escape price [PROVED — PAPER]

For every $0\le h<d$ put $h_h^*=H_{i+h}^2$ (a positive rational). Form
$$
 P_0(X)=h_0^*(X-2)/4,\qquad
 P_{h+1}(X)=P_h(X)+P_h(X)^2/h_h^* .
$$
Since $n_r^2=x_r^2+H_r^2$ and $x_{r+1}=n_rx_r/H_r$, a forced power gives, with $v=T_k(z_*)$,
$$
 P_h(v)=x_{i+h}^2,\quad P_h(v)+h_h^*=n_{i+h}^2,\qquad
 P_d(v)=\frac{g_j^2 V_{j+1}}{4V_j}\,(T_l(z_*)-2).                    \tag{14}
$$
In particular $P_1=h_0^*(X^2-4)/16$. For A–B–A substitute $P_2=P_1(P_1+h_1^*)/h_1^*$ on the left. For A–B–C–A use the same $P_2$ and then $P_3=P_2(P_2+h_2^*)/h_2^*$. These are the **real intervening** steps; at each step $0<n_{i+h}-\sqrt{P_h(v)}<1$ and $g_{i+h}$ must be the actual gcd. The endpoint identity alone is not a construction.

Write $L=L_i$, $r_h=L_{i+h}/L$, $a_h=\log t_{i+h}/L$, $b_h=\log g_{i+h}/L$, $\theta=\log J/L$. For fixed $d$,
$$
 r_h=a_h+b_h,\quad r_h/2-o(1)\le a_h\le r_h,\quad
 r_{h+1}=r_h+a_h+o(1),\quad
 \log w_{i+h}/L=a_h+o(1).
$$
These follow from the gap bound, subpower lifts and (1). In a power case (13) imposes $\theta=e a_0/k+o(1)$ and $a_d=l a_0/k+o(1)$, so $r_d/2-o(1)\le l a_0/k\le r_d+o(1)$ and $r_d-l a_0/k\ge(2-e/k)a_0-o(1)$ by (7).

For small $J$ the exact returned divisor is $S/J\mid g_j$, and $s_j/J\mid g_i\prod_{i<h<j}t_h$ by $s_j\mid M_j$. Thus
$$
 b_d\ge2a_0-\theta-o(1),\quad r_d\ge4a_0-2\theta-o(1),\quad
 r_{d+1}\le2r_d-2a_0+\theta+o(1).                                    \tag{15}
$$
Equivalently the intervening LCM must buy $\sum_{h=1}^{d-1}a_h\ge3a_0-1-2\theta-o(1)$. In unnormalized terms $g_j^2<2n_j V_j$ gives $n_j>S^2/(2J^2 V_j)$, while $M_{j+1}/M_j=t_j\le n_j J/S$. These exact bounds apply even at growing distances, where the old factor may simply be dwarfed.

|Return|When $\theta=o(1)$, put $a=a_0,b=a_1,c=a_2$|Additional consequences|
|---|---|---|
|A–B–A|$r_2=1+a+b+o(1)$, $b\ge3a-1-o(1)$|$r_3\le2+2b+o(1)$. If $a\to1$, then $b\to2$, $r_2\to4$, $b_2\to2$, $r_3\to6$.|
|A–B–C–A|$r_3=1+a+b+c+o(1)$, $b+c\ge3a-1-o(1)$|$r_4\le2+2(b+c)+o(1)$. At fastest prior growth $r_3\to8$, $2-o(1)\le b_3\le4+o(1)$ and $r_4\le14+o(1)$.|
|Any fixed $d$|$r_d=1+\sum_{0\le h<d}a_h+o(1)$|Use (15); some lower bounds become weaker than the automatic growth bound. No compulsory burst follows from a vacuous inequality.|

There is a layer cost too. Let $Q_j^{(2)}$ be the runner-up of §6, not the gap quotient. Then $S/J\mid Q_{j+1}^{(2)}$ and
$$
 K_{j+1}/K_j=\gcd(Q_j^{(2)},n_j)\ \ge\ \gcd(Q_j^{(2)},S)/J.
$$
For $d\ge2$, $g_{i+1}\mid Q_j^{(2)}$ and $g_{i+1}\mid g_i S$, so this costs at least $g_{i+1}/(g_iJ)$, nontrivial only if large. The first repeat of a layer can increase just the runner-up, not $K$. For mixed subsequences one can pass to limits of $\theta$: a positive limit forces (13), zero gives absorption; no fixed fraction is presumed across the mixture.

### 4.5. A fixed-distance exclusion after fast growth [PROVED — PAPER]

**Claim.** Let $d\ge2$ be fixed. Along subpower-tail returns $[V_i]=[V_{i+d}]$ with $g_{i+h}=n_i^{o(1)}$ for **all** $0\le h<d$, no bounded power relation persists. Hence $\log (S,s_jt_j)=o(L_i)$ and (15) holds with $\theta=o(1)$. The hypothesis is equivalent to $L_{i+h+1}/L_{i+h}\to2$ throughout these $d$ steps. It excludes in particular infinitely many such bounded-distance returns on a tail with growth ratio tending to 2 at **every** cut: (15) forces a nonvanishing slowdown next.

**Proof.** Otherwise fix $l,k$ on a subsequence as above. Then $L_j=(2^d+o(1))L$, $D_i=(1+o(1))L$, so $l/k\ge2^{d-1}$. The coefficients of $P_d$ in (14) have rational height $n_i^{o(1)}$: all $h_h^*$ do and there are only finitely many operations. The rational $z_*$ has denominator of subpower size and $z_*=n_i^{2/k+o(1)}$. Indeed $T_k$ is monic, so the denominator of $T_k(z_*)=2+4s_i^2/U$ is precisely $\operatorname{den}(z_*)^k$.

Divide $P_d(T_k(X))$ by $T_l(X)-2$ over $\mathbb Q$. The quotient and remainder have coefficients of subpower height (fixed degrees, monic divisor). At $z_*$ the quotient of the **values** in (14) has denominator at most $4V_j$ even if $g_j$ is huge. Subtracting the evaluated polynomial quotient leaves a rational with subpower denominator and absolute value $O(n_i^{o(1)}/z_*)$ by the degree of the remainder. It must vanish. A nonzero polynomial of fixed degree with subpower-height coefficients cannot vanish at $z_*$: the leading coefficient is at least $n_i^{-o(1)}$ in absolute value and dominates all lower terms. Thus
$$
               T_l(X)-2\ \mid\ P_d(T_k(X)).
$$
In fact $T_l(X)-2\mid P_d(X)$. Its roots are $\zeta+\zeta^{-1}$ for $\zeta^l=1$, simple at $2$ and also at $-2$ when present, double elsewhere. This follows from $T_l(v+v^{-1})-2=(v^l-1)^2/v^l$; $v+v^{-1}$ has simple ramification at $\pm1$. The map $T_k$ permutes the roots with their multiplicities because $(k,l)=1$; its derivative at interior roots is nonzero by differentiating in $v$ ($\zeta^{2k}\ne1$), and endpoint roots need only one zero. This proves the divisibility with multiplicities.

Consequently $l\le2^d$ and $k\le2$. The case $k=2$ would require odd $l\ge2^d$ with $l\le2^d$, impossible. For $k=1$, $P_d$ is even since $P_1$ is. If $l$ is odd then $T_l$ is odd, so $T_l+2$ also divides $P_d$ and $2l\le2^d$. This conflicts with odd $l\ge2^{d-1}$ for $d\ge2$.

Thus $l$ is even. By §4.3 the cut $j$ is a match and by §3.1 it must be S. With $R(X)=T_{l/2}(X)$, its $z$ is $R(z_*)$ and $H_j=C_j(R(z_*)+1)$ with $\mathsf h(C_j)=n_i^{o(1)}$. Equation (14) is now an equality of evaluations of two small-coefficient polynomials at $z_*$. Leading-term dominance again gives the identity
$$
 P_d(X)=\frac{C_j^2}{4}(R+1)^2(R^2-4).
$$
But $P_d+h_{d-1}^*/4=(P_{d-1}+h_{d-1}^*/2)^2/h_{d-1}^*$ is a polynomial square over $\mathbb C$. No constant added to $(R+1)^2(R^2-4)$ makes a square, since
$$
 (R+1)^2(R^2-4)=(R^2+R-2)^2-4R-8.
$$
The nonconstant difference after any constant shift has degree $\deg R<2\deg R$; two distinct squares with these leading terms differ by degree at least $2\deg R$ by factoring the difference and choosing the sign of the leading coefficient. Contradiction. This also proves the assertion for $(S,s_jt_j)$ by the squared-$Y$ test of §4.3.

**Stopping point.** With a power-sized intermediate $g$, the rational coefficients in (14) need not be subpower. The remainder estimate no longer beats its denominator, so the polynomial identity cannot simply be asserted. With small overlap, (14) need not be available at all. For concrete comparisons, $(M,V)=(182,203)$ gives $203,7,203$ with $S=14,J=1,g_j=42$; $(17,3)$ gives $3,11,211,3675$ with $S=170,J=85$. These are true short revisits, not asymptotic subpower counterexamples.

## 5. X1 — a partition with explicit quantifiers [PROVED — PAPER]

### 5.1. The one fixed-field input and its scope

Here is the finite-menu ingredient, including why it is not a general moving-class theorem. On subpower samples with two **distinct** nontrivial endpoint classes in a fixed finite menu, necessarily $\log J=o(L_j)$. In particular such adjacent pairs eventually disappear since §4.2 gives a positive fraction there. This argument also applies to unrelated light triples with $V,U,Z=n^{o(1)}$ at adjacent endpoints.

Use only the classical number-field Subspace Theorem in [Evertse–Ferretti, Annals of Mathematics 177 (2013), pp. 513–514, (1.1)](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=1). In logarithms: for a **fixed** number field $K$, finite set of places $\Sigma$, dimension $r\ge2$, a fixed basis of linear forms over $K$ at each of those places, and fixed $\epsilon>0$, the nonzero vectors $\mathbf z\in K^r$ satisfying
$$
 \mathcal L=\sum_{v\in\Sigma}\sum_{a=1}^r\log|L_{av}(\mathbf z)|_v+
       r\sum_{v\notin\Sigma}\log\|\mathbf z\|_v\le-\epsilon h(\mathbf z)
$$
lie in finitely many proper linear subspaces. The norm is the weighted local maximum and $h(\mathbf z)=\sum_v\log\|\mathbf z\|_v$ is projective height. This follows from (1.1) by adding $rh$; a finite menu of basis choices gives a finite union.

Suppose instead $\log J\ge\delta L_j$ infinitely often for a fixed $\delta>0$. Take $K$ the compositum from the menu and $\Sigma$ all and only its real places. By (9), $\mathcal G\ge\delta L_j/2$ eventually, $\mathcal B=\mathcal B(X)+\mathcal B(Y)=o(L_j)$ and $h(X)+h(Y)\le8L_j$ for large samples. Distinct classes give independent flips, hence no positive power of $X$ equals a positive power of $Y$. Take a fixed $N$ large enough that $r\delta/2>16N$ with $r=(N+1)^2-1$. The grid $T=X^aY^b$, $0\le a,b\le N$, has all values distinct. Use coordinates $T-1$ excluding the origin $T=1$.

At a real place choose a minimum-modulus grid term $T_*$ and take as forms the $r$ differences $T-T_*$ for $T\ne T_*$. These form a basis: the origin has coordinate zero and recovers the negative pivot if needed. All choices are from a finite rational list. Summed over infinity the full monomial log product is zero by inversion, deleting minima costs at most $N(h(X)+h(Y))$, and the triangle factors cost $r\log2$. Off infinity the log maximum sum is at most $N\mathcal B-\mathcal G$: at common places use divisibility of every difference from 1, elsewhere just the positive parts. Thus $\mathcal L\le(8N-r\delta/2+o(1))L_j$, with height $\le8NL_j+\log2$. A fixed positive $\epsilon$ works. Some fixed nonzero linear relation on these differences recurs, giving a nontrivial relation on monomials after expansion.

Of all recurring fixed $K$-relations take one $\sum_{a=1}^s A_a T_a=0$ of shortest length, coefficients nonzero. For distinct terms $h(T_a/T_b)\ge\mathcal G-\log2$ by the same common-place product formula, so $s=2$ is impossible. For $s\ge3$ use the first $s-1$ weighted terms as coordinates and at each real place keep all except a largest of the $s$ terms as forms, expressing the last as minus the sum. These are bases from a finite list. The full projective height $H_*$ is at least $\mathcal G-O(1)$ by a coordinate ratio. The full log product at infinity costs $O(1)$ by inversion and fixed coefficients; deleting a largest subtracts $H_*$ up to $N\mathcal B+O(1)$ since the finite maximum sum is bounded above by that amount. The remaining outside term is at most $(s-1)N\mathcal B+O(1)$. Hence $\mathcal L\le-H_*+o(L_j)$ with vector height $O(L_j)$. Another application at fixed positive margin gives a shorter recurring relation, impossible. This proves the assertion. The two extractions of a fixed relation are precisely where changing the compositum during the proof would be invalid.

Consequently a subpower tail cannot use a finite menu: all late adjacent pairs would have to agree, contradicting the S exit. In fact two bounded lifts cannot recur consecutively: their classes must agree, then §3.2 puts the next class in a fixed menu using the bounded prime support of $U$, and the distinct pair $[U],[Z]$ is impossible. Fixed **class** alone is not being substituted for bounded prime support of the entire lift.

### 5.2. Exhaustive alternatives, including sparse mixtures

Write $c_i=[V_i]$ as a vector in $\mathbb Q_{>0}^*/(\mathbb Q^*)^2$ over $\mathbb F_2$; vector addition means multiplication of classes. The zero vector is absent late. For each fixed integer $D_*\ge1$, define two sets of starts
$$
 E_{D_*}=\{i:\exists\,1\le d\le D_*,\ c_{i+d}=c_i\},\qquad
 F_{D_*}=\{i:\exists\,I\subseteq[i,i+D_*],\ \min I=i,\ |I|\ge3,\
                    \sum_{h\in I}c_h=0\}.
$$
Use the following tests **in order**, ignoring a finite initial segment.

1. **S:** $E_1$ infinite. Every sufficiently late occurrence is isolated from another equal edge on either side by §3.1–2. The shifted-square exclusion and the exact exit test apply. **[OPEN]** infinitely many unrestricted S cuts.
2. **A:** $E_1$ finite, but some $E_{D_*}$ infinite. One fixed distance $2\le d\le D_*$ recurs by finite pigeonholing; the returned class need not be fixed. Use §4 on each such subsequence. A positive overlap fraction forces the outgoing class to return as well, and fast blocks force absorption, with the slowdown in (15). **[OPEN]** general bounded-gap returns.
3. **B:** every $E_{D_*}$ finite, but some $F_{D_*}$ infinite. “Abundant” here means infinitely many starts at some **fixed** span, not positive density. A minimal dependent subtuple has at least three distinct terms eventually, and one fixed pattern of offsets recurs by finiteness. This is not an equality of quadratic fields. **[OPEN]** no general exclusion follows from the two-endpoint argument.
4. **C:** all $E_{D_*}$ and $F_{D_*}$ finite. For each fixed width $D_*+1$ there is an onset (depending on width) after which every such window has full rank: otherwise a nonempty vanishing subtuple would have size one, two, or at least three, all excluded. Conversely eventual full rank at every fixed width gives this case. **[OPEN]** simultaneous realization by a rational tail.

These are successive Boolean alternatives, so mixed regimes are included without a uniform revisit deadline. In B or C, either only finitely many indices revisit a past value or there are infinitely many such indices and the distances to the most recent occurrence tend to infinity **along them**: a bounded subsequence would contradict finiteness of some $E_{D_*}$. The large-gap warning in §4.2 applies. Global rank is unbounded in **every** case by §5.1, since a rank-$r$ space has just $2^r$ elements. Equivalently infinitely many terms lie outside the span of their predecessors. It is not a fourth mutually exclusive test.

For logical controls let $e_k$ be classes of distinct primes. Consecutive blocks $(e_{2k},e_{2k+1},e_{2k})$ illustrate A with rank growth; $(e_{2k},e_{2k+1},e_{2k}+e_{2k+1})$ illustrate B without repeats. Inserting the same reserved vector between increasingly long blocks of otherwise fresh basis vectors illustrates C with infinitely many unbounded-gap returns. Allowing arbitrarily long fresh stretches between the dependent blocks also shows why a positive-density requirement would miss cases. These are **class words only**, not LCM trajectories.

## 6. X5 — constructing rather than only obstructing

### 6.1. Exact return map and history [PROVED — PAPER]

At each prime take the largest and second largest orders among two copies of $D$ and all earlier roots, giving $M_j$ and $Q_j^{(2)}$. Set
$$
 K_j=\frac{D^2\prod_{h<j}n_h}{M_jQ_j^{(2)}},\qquad E_j=M_j/Q_j^{(2)} .
$$
Thus $v_p(K)$ counts all occurrences of each layer after its first two. The verifier calls the runner-up Q. For the actual root, put $f=(Q^{(2)},n)$. The update is
$$
 M'=Mt,\quad v_2(M')=v_2(M)+v_2(t),\quad
 Q^{(2)\prime}=\operatorname{lcm}(Q^{(2)},g)=Q^{(2)}g/f,\quad K'=Kf,
 \quad E'=Etf/g .                                                       \tag{16}
$$
At orders $a\ge b$ and new order $c$ the new runner-up is $\max(b,\min(a,c))$, proving the formula; the remaining factors follow from the product identity. A new odd prime in $M'$ is exactly a divisor of $t$ absent from $M$; old primes of $t$ buy additional layers. None disappear.

For a cut $a$ with $0<V_a\le B$ iterate (1), (16) until the first positive return $b>a$ to $V_b\le B$ (a zero is a stop). To require a genuine large excursion also demand $\max_{a<h<b}V_h>H_*>B$. With $T_{r,b}=\prod_{r\le h<b} t_h$, the map is
$$
 M_b=M_a T_{a,b},\quad
 V_b=T_{a,b}^2 V_a-\sum_{a\le h<b}(s_h T_{h+1,b})^2,\quad
 K_b=K_a\prod_{a\le h<b}f_h,\quad
 Q_b^{(2)}=Q_a^{(2)}\prod_{a\le h<b} g_h/f_h .                          \tag{17}
$$
This follows by induction, since $s_hT_{h+1,b}=M_b/n_h$. In two steps the collapse condition is $(t_at_{a+1})^2V_a-(s_at_{a+1})^2-s_{a+1}^2\in[1,B]$. Every candidate last debit must pass the divisor and strict tests (6) with its actual incoming scale and lift. Conversely these tests at each step implement the deterministic map, not a freely selected sequence of factors.

For the dyadic refill restriction of R13-F, if $V_a,V_b\equiv2\bmod8$ and $w_b=v_2(M_b)>w_a$, the first term for $V_b$ in (17) is zero modulo 8. A debit contributes $1,4,0$ according as $v_2(n_h)=w_b,w_b-1$, or lower. Hence the counts satisfy $N_0+4N_1\equiv6\bmod8$ with $N_0\ge1$, requiring at least three rows, and $(N_0,N_1)=(2,1)$ in three. This is not a restriction for arbitrary terminal residues. A D run halves its gap, not the historical maximum $w$. For example if its starting integer gap is $2^r h$, every doubling root at offset $j<r$ satisfies $2^{r-j}\mid n_{a+j}^2$. Even ignoring other history, at most two occurrences of each layer are free, so the increase of $v_2(K)$ is at least $\sum_{j=2}^{r-1}\lceil(r-j)/2\rceil$. The log cost is irreversible, not a finite global budget.

The R13-X purchase mechanism really permits long finite runs. Let $k=2^h$, $h\ge3$, take an odd power $a+y\sqrt7$ of $8+3\sqrt7$ with $a\ge k^4$ ($y$ odd), and choose odd $1\le l<k^2$ with $(7ly)^2\equiv-7\bmod k^2$. Start at $l=1\bmod8$ in the square congruence; adding $2^{e-1}$ to an odd candidate toggles bit $e$ of the square for $e\ge3$, so lifting works. With $D=7ly$, $V=(D^2+7)/k^2$, the seed is $1/k^2+7/(k^2D^2)$, strictly inside the $k$ cell since $D^2>7k$. The gcd is 1; $M'=7y(lk)$, $U=7$. Now $g=lk,s=7y,t=a$ are exact since $(7y,a)=1$ and the ceiling gap is $lk/(a+y\sqrt7)<1$. The next lift is again 7. Squaring the Pell element doubles $y$ times $a$ and halves $g$ at the same LCM, as in §2.2, giving $h$ halvings and the outgoing step at the odd parameter. This buys depth, but the starting seed varies with $h$.

### 6.2. Two genuine returns on one seed [EXACT COMPUTATION]

The search uses every integer $2\le V_0\le30$, $D\le120$ with $49V_0<D^2$, through five debits or stopping. With $B=30,H_*=300$ the hit is **$D=56,\ \xi=30/56^2=15/1568$**, with lifts
$$
        30\ \longrightarrow494\longrightarrow10
             \longrightarrow794\longrightarrow1546\longrightarrow10.
$$
Both excursions are disjoint except for the shared boundary. Here are all five transactions; the last three columns are post-debit.

|$n$|$g$|$s$|$t$|$U$|$M'$|$Q^{(2)\prime}$|$K'$|
|---:|---:|---:|---:|---:|---:|---:|---:|
|11|1|56|11|494|616|56|1|
|28|28|22|1|10|616|56|28|
|195|1|616|195|794|120120|56|28|
|4263|21|5720|203|1546|24384360|168|196|
|620165|13195|1848|47|10|1146064920|316680|1372|

In particular $494-22^2=10$ and $47^2\cdot1546-1848^2=10$. Each row satisfies $(n-1)^2V<M^2<n^2V$; direct rational subtraction agrees with (17). The dyadic maximum is always 3. The initial odd support is 7. The multipliers buy respectively $11$, nothing, $3\cdot5\cdot13$, another layer of $7$ and a fresh $29$, then $47$. The runner-up gains $3$, then $5\cdot13\cdot29$; $K$ charges $28$, then $7$ twice. Re-entering lift 10 at a different $M$ gives **42474** next, not the earlier 794.

A second seed **$D=95,\xi=81/95^2$**, $B=81,H_*=700$, gives $81,776,79,7971,30536699,23$. Its dyadic maxima after each step are $0,1,2,2,2$. Its odd support starts at $5,19$ and grows by $11$, nothing, $59$, $3^2\cdot307$, nothing. The first return has $(M,Q^{(2)},K)=(2090,95,19)$, the second $(681411060,123310,3610)$. The last debit uses $t=1$; the next lift is $37617902$. These are fixed thresholds and fixed seeds, **not** claims of arbitrarily large peaks on either seed.

For the baseline comparisons, $D=5355$ starts at $3^2\cdot5\cdot7\cdot17$, buys $19\cdot43$ then $2^2$, returning from $43,26002$ to 7 at $(M,Q^{(2)},K)=(17500140,101745,357)$. Indeed $4^2\cdot26002-645^2=7$. Gaps $3268,1634,817$ at the next three roots give two doubles and the odd exit, four states of lift 7 including the return; the large exit and $K_6$ orders are printed below. At $D=472=2^3\cdot59$, the $38,2518,2637414,38$ return buys $7\cdot11$, $5^2\cdot29$, then nothing, with fixed dyadic maximum 3. Here $2637414-1624^2=38$, but $(M,Q^{(2)},K)=(26349400,129800,59)$ now, and the next lift is $1468582$, not 2518. None of these examples repeats the full input of (17).

### 6.3. Never returning: a growing exclusion test and its failure boundary

**[PROVED — PAPER]** A prime dividing $E_j$ has a unique highest root order above the seed. If $e=v_p(E_j)>0$ and $r$ is that root, then
$$
                V_j\equiv-(M_j/r)^2\pmod {p^{2e}}.                     \tag{18}
$$
Indeed every earlier debit other than that root and the scaled seed term in (17) are multiples of $p^{2e}$. Thus at odd $p$ any candidate $b$ must have $-b$ a unit square mod $p$; at 2 it must be $3\bmod4$. In particular a factor 2 or an odd factor $3\bmod4$ of $E_j$ certifies a nonsquare (for the latter use Fermat's theorem). Such a state cannot stop, since stopping is exactly $V_j=b^2,\ b\mid M_j$. When the next root has order $c$ and the two old orders are $a\ge b$, the gap updates to $c-a$ if $c>a$, otherwise $a-\max(b,c)$. This handles erosion as well as new primes without factoring the lifted numerator.

A concrete proposed induction: start strict, demand at each post-cut $j\ge1$ a nonsquare witness as above and, for each $1\le b\le\max(10,j)$, some current prime rejecting $b$ by (18). If preserved, this gives both infinite strict continuation and $V_j\to\infty$, not just changing classes. A two-step check uses (16) twice, recomputing the actual witnesses, not adding counts of record primes. A fixed finite prime list cannot by itself reject every growing interval forever by just the first residues: a positive integer congruent to $-1$ modulo 4 and all listed odd primes passes them all. New primes or increased precision would be needed.

**[EXACT COMPUTATION]** For $D=31,\xi=11/31^2$, using 2 and odd primes through 1499, the next 20 post-cuts all have the nonsquare witness and a first unblocked integer above $\max(10,j)$. The verifier searches to 10000, marking 10001 as a lower bound, and checks the actual lifts by direct subtraction. The first unblocked value falls from 4259 to 2771 at step 16: even this finite measure is not monotone.

**[REFUTED]** Two consecutive protected growing lifts do not imply propagation. At $D=51,V_0=28$, the first two new lifts $199,12331$ with $E=10,370$ both pass, yet root 170 leaves $V=10,E=37$. Even two successive fresh dyadic records and growing lifts need not ensure survival: $D=117,V_0=77$ gives roots $14,44,396,11396,1333332$, post-lifts $1403,8291,10,1,0$. Thus neither tested condition is a forward invariant. **[OPEN]** A stronger closed family, infinite paid resets, or a proof that every rational orbit stops.

## 7. Stress tests and countermodels

|Proposition under stress|What is actually tested|Boundary|
|---|---|---|
|Strict square burst|$1\le b\le69,\ b<M<760$; equality starts $2\le n\le500$; directly compare integer fourth powers.|Endpoints separated, ordinary small roots included, no inference to an infinite orbit from the scan.|
|Uniformity beyond squares|Offsets $\pm1$ at $3\le b\le50$, seven successive Pell squarings on the minus side. Aligned starts $3\le T_0\le55,\ 1\le h<2T_0,\ hT_0\ge8$ at $V=T_0^2-1,M=hV$.|Successor bounds fail; the integral exit bound is checked after following all exceptional moves, not just the first D failure.|
|S is only a formal trace pattern|Odd powers $3,\ldots,31$ for $a_0=2,6,10,14,22,74,102$; three explicit five-cut starts; polynomial certificates of §3.4.|Exact LCM prefixes, not an infinite S schedule. The rational-root certificates are exhaustive finite reductions of specified polynomials, not sampling of all rational shifts.|
|A return necessarily has large common order|$12\le M\le225$, $2\le V\le50$, $49V<M^2$; all available strict distances 1–3. Check (7), twice the common order via reduced traces at 2 and primes dividing $J,V_i,V_j$, and the intermediate real recurrence on rational squares.|$J=1$ occurs even at A–B–A. The valuation proof covers every prime; a finite trace check alone would not.|
|Bounded power and class words|Enumerate coprime $l\le256,k\le128$ against the integer inequalities in §3.1 and check the four trace powers at $(24,2),(16,2),(2385,12),(140,5)$.|These are separate entries, not one word. The abstract class controls in §5 do not implement ceilings.|
|Reset or witness propagation|Exact rectangle and fixed seeds of §6; runner-up recomputed as LCM of pairwise gcds, and $M$ from the whole history. Rational residual independently debited.|Zero is never a return. Growth, two resets, and 20 guarded steps are not recursive closure.|

## 8. External-Dependency Reliability Table

|Input|Reliability and exact use|
|---|---|
|Elementary arithmetic, Taylor expansion, polynomial division, quadratic orders, normalized product formula|Used as detailed above. No uniform fundamental-unit, primitive-divisor, or moving-field exceptional-set assertion.|
|[Classical number-field Subspace Theorem, Evertse–Ferretti (1.1)](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=1)|Published statement in Annals 177 (2013), pp. 513–514. Only §5.1: fixed totally real menu compositum, all archimedean places, weighted max height, dimensions $r$ and $s-1\ge2$, nonzero vectors, finitely many fixed bases, fixed positive margins. No absolute or parametric extension.|
|Revised R12-X, R13-X, R13-F|Internal mathematical baselines, not external certification. Notation, comparisons and controls only; steps needed here are supplied above. No use of R14-F results.|
|ES / EffectiveSubspace.lean|**Zero use.** Neither invoked nor assumed, including in the verifier.|
|[CONDITIONAL — Vojta Conjecture 9]|Quarantined; no invocation or conditional inference anywhere in the results.|
|Python standard library|Integer, exact rational and polynomial checks. No compiled cache requested, no external computational dependencies. Does not certify asymptotic arguments.|

## 9. 6-Tier Honesty Classification

|Tier|Status|Claim and limit|
|---|---|---|
|1. Full resolution|[OPEN]|Neither universal termination nor an infinite rational orbit.|
|2. Closing a full branch|[OPEN]|Neither the full subpower nor the unrestricted unbounded-lift branch is closed here. The inherited bounded-lift exclusion is not a new branch closure.|
|3. Excluding a special family|[PROVED — PAPER]|Infinitely recurring square cuts below $4/3$ impossible; shifted-square S excluded on subpower tails; bounded-gap returns on an everywhere asymptotically doubling **log-root** tail excluded. Not all S or all return patterns.|
|4. New necessary condition|[PROVED — PAPER]|Endpoint-scale threshold, discrete overlap and class propagation, absorption and history price, the S displacement restriction.|
|5. Equivalence|[PROVED — PAPER]|Local only: (6) with its ceiling and gcd, and the deterministic return map with all intervening filters. No global rationality equivalence claimed.|
|6. Finite calculation|[EXACT COMPUTATION] / [REFUTED]|Two actual resets on fixed seeds, residue certificates, stress grids, and counterexamples to specific propagation rules. No asymptotic survival inferred.|

## 10. Reproduction [EXACT COMPUTATION]

From the lab root, with assertions enabled:

~~~sh
python3 -B theory-exploration/round14/r14-X/verify_r14_x.py
~~~

Exit 0, empty stderr. Exact stdout:

~~~text
X4 square strict/end/sharp-grid 46398 3558 499
X4 near +1 / -1 Pell 48 336
X4 aligned D/R/exits 2863 316 3015
X3 Pell S samples 105
X3 S 2385 52 1/2 [12, 3, 2, 8052377, 13667206980786848]
X3 S 5630366 576 2/3 [2583, 287, 574, 574, 574]
X3 S 15912 50 2/5 [975, 39, 3, 3, 3]
X3 shifted-square certificates 16 primes [11, 13, 19, 3, 13, 11, 19, 13, 29, 19, 11, 11, 17, 31, 11, 19]
X2 distances 1/2/3 tested [8801, 8734, 8714] matches [267, 262, 137]
X2 return [203, 7, 203] J 1
X2 return [3, 11, 211, 3675] J 85
X2 adjacent ratios [(1, 1), (2, 1), (3, 2), (4, 3)]
X5 scan B=30 peak>300 [(56, 30, [2, 5])]
X5 seed 56 30 n g t U M+ v2 Q+ K+ factors(t)
  11 1 11 494 616 3 56 1 [11]
  28 28 1 10 616 3 56 28 []
  195 1 195 794 120120 3 56 28 [3, 5, 13]
  4263 21 203 1546 24384360 3 168 196 [7, 29]
  620165 13195 47 10 1146064920 3 316680 1372 [47]
X5 seed 95 81 n g t U M+ v2 Q+ K+ factors(t)
  11 1 11 776 1045 0 95 1 [11]
  38 19 2 79 2090 1 95 19 [2]
  236 2 118 7971 246620 2 190 19 [2, 59]
  2763 1 2763 30536699 681411060 2 190 19 [3, 3, 307]
  123310 123310 1 23 681411060 2 123310 3610 []
X5 seed 5355 43 n g t U M+ v2 Q+ K+ factors(t)
  817 1 817 26002 4375035 0 5355 1 [19, 43]
  27132 6783 4 7 17500140 2 101745 357 [2, 2]
X5 seed 472 38 n g t U M+ v2 Q+ K+ factors(t)
  77 1 77 2518 36344 3 472 1 [7, 11]
  725 1 725 2637414 26349400 3 472 1 [5, 5, 29]
  16225 16225 1 38 26349400 3 129800 59 []
X5 5355 exit 103082258168984955935720010719767 K6 orders 2,19,43 [1, 3, 2]
X5 reset next lifts [42474, 37617902, 1468582]
X5 D=31 first unblocked (10001=censored) [11, 11, 59, 59, 299, 299, 299, 299, 299, 4259, 4259, 4259, 4259, 4259, 4259, 2771, 4259, 10001, 4259, 4259]
X5 guard failures [(10, 199, 10), (37, 12331, 370), (170, 10, 37)] [1403, 8291, 10, 1, 0]
X5 three-row record counts [(2, 1, 0)]
[EXACT COMPUTATION] R14-X PASS (finite controls only)
~~~
