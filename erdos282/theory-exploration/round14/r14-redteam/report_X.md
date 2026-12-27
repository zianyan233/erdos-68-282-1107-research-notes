SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Task 090 · R14-RT-X — Independent hostile audit

## 1. Verdict

**Overall: STAND at the stated scope.** The later-height test survives, the shifted-square exclusion is genuinely restricted, and the two resets are real. None of these proves termination or constructs an infinite orbit.

|Section|Verdict|Claims adjudicated|
|---|---|---|
|X4|STAND|Sharp successor inequality and recurrent limsup; negative generalizations; integral D/R exit estimates.|
|X3|STAND|Four rows and delayed exclusions; irrational S identities, realizations and divisor tests; power bill **only** under the displacement hypotheses.|
|X2|STAND|LCM and placewise bounds, height test, discrete overlap, class propagation, absorption and fast-block exclusion of bounded relations.|
|X1|STAND|Fixed-menu argument; S first, then three exhaustive alternatives, not a bounded-gap assumption.|
|X5|STAND|Return accounting, dyadic and residue restrictions, finite constructions and failed induction rules.|

**Finding register:** FIXABLE: none required. DOWNGRADE: none. BROKEN: none. Two readings I reject are “$n=1$ forces $m=1$” (R56) and “distinct classes admit no automorphism inverting both” (R157). Neither is needed or asserted as a theorem; the precise readings and counterchecks are below. A third scope trap is treating R344 as a converse to all of (15).

## 2. Frozen inputs and method

Line references are one-based, including blank lines, under `theory-exploration/round14/r14-X/`:

|Key|File|SHA-256|
|---|---|---|
|R|`report.md`|`83b4ad620dcca8a0a7d2f333b0ffcf02d738617fc334156d9f938da296485726`|
|P|`verify_r14_x.py`|`e59338610221be8bee19f57c29d8ab3a4b472a7cee541759385befef07b50f35`|

Only these two project inputs were used. I derived the inequalities below separately, then tested them with a residual-first implementation. No subject routine supplies a result to that implementation. A final, separate instrumented run checks what P actually executes. “Paper” here means a mathematical argument, not a machine proof.

**Domain (R22–41).** Use the stated ordinary suffix, not a freely rescaled model. In the stated overspending window, after a last skip $r\ge2$ the remaining mass is below $r^{-2}$ while the required tail is at least $1/(r+1)>r^{-2}$. This restart argument uses the window premise, not an assertion about every real starting mass. For $n\ge8$, $(2n-1)/(n^2(n-1)^2)<4/n^3$ gives $m>n^{3/2}/2>n$. Iterating $L'\ge1.5L-\log2$ gives R41. Exact subtraction and the LCM give
$$
M'=Mt=ns,\quad U=M'^2(R-1/n^2)=t^2V-s^2,\quad
H^2=n^2-M^2/V=g^2U/V.
$$
Here $(s,t)=(t,U)=1$ even at a stop (then $t=1$). At strict cuts $n\le M<n\sqrt V$, since $V$ is a positive integer. Hence $m\le M'\le n^2\sqrt V$ and $\log M=\log n+\frac12\log V+O(1/n)$. These justify the subpower equivalence and changing scale over **fixed** offsets. Direct inversion gives $x'=nx/H$, $w^{-1}=(n-x)/H$; adding and subtracting $w^{\pm1}$ gives R38–39. A match means $U/V$ is a square, equivalently rational $H$.

## 3. X4 — square burst and attempts to evade it

**R45–62, P54–83.** With $V=b^2$, strictness gives $0<nb-M<b$. Since $g$ divides that difference, $g<b$ and $s>(n-1)b/g\ge n-1$. Thus $s\ge n$, $k=tb-s\ge1$ and $U=k(2s+k)\ge2s+1$. Independently,
$$
4(m-1)^4<4(ns)^4/U^2<(ns)^4/s^2\le(ns)^3.
$$
This uses $m-1<x'$ even if $x'=m$. Equality in the weaker $U\ge2n+1$ requires $k=1,s=n$; $t\mid n,n+1$ forces $t=1$. Conversely $M=n^2,b=n+1$ gives $x=n-1+1/(n+1)$, and $m-1=n^2/\sqrt{2n+1}+O(1)$. The ratio tends to 4 from above and $\log M'/\log m\to4/3$ on this family, not necessarily along one orbit.

For $n\ge2$, monotonicity gives $x'>n(n-1)/\sqrt{2n-1}>1$. The cell $(M,V)=(4,9)$ gives $n=m=2$; no division by $\log(m-1)$ is legitimate. At $(9,16)$, $m=4$ and $729<4m^4$. At $n=1$, R56's $m=1$ is a **subcase**: $x'=M/\sqrt{b^2-M^2}$, so $m=1$ iff $2M^2\le b^2$; $(3,16)$ gives $m=2$. The general proof still works with $s=M\ge1$. If $b\mid M$ there is no positive successor. On any infinite orbit recurring squares give unbounded successor indices. Divide the logged strict inequality by $3\log m$ and use $\log(m-1)/\log m\to1$. Two fixed seed scales compare via their common multiple with bounded LCM ratios, hence the limsup survives. The pointwise constant does not: $9/625$ gives $n=9,m=23$ and raw $9^3<4\cdot22^4<225^3$ at cleared $D=25$.

**R66–77, P84–95.** Since $\beta=(n\sqrt V-M)/g$, $s>(n-1)\beta$. Substituting $U=\beta(2s+\beta)$ gives $U^2/(ns)>4(1-1/n)\beta^3$ for $n>1$. Also $M'=x'\sqrt U$; a subpower $U$ defeats a fixed positive immediate logarithmic excess. This is not a statement about all later exits.

* For nonsquare $A$, $T^2-Ay^2=1$ implies $(T,Ay)=1$, $T-y\sqrt A=1/(T+y\sqrt A)$, so $M=Ay,V=A$ gives $n=T,U=A,x'=T\sqrt{T^2-1}$ and $m=T^2$. R74's pigeonhole proof works: bounded approximation norms give an infinite common nonzero norm and residue pair; multiplying by the conjugate makes both quotient coefficients integral, and positive powers diverge. For $A=r^2+1$ the squared norm-minus-one unit suffices; successive multiples of prior $A$ give coprime, nontrivial kernels. Arbitrarily large powers decouple kernel size from root size. No uniform immediate bound follows from fixed class, finite support or these kernel controls.
* For $V=Ab^2$, factoring the difference of squares turns $0<n-x<1$ exactly into the inequality in R75; coprimality recovers the gcd. Near a square, off $s=tb$, positive $\beta$ and lattice spacing $1$ (or $1/q$) give the claimed margin. With integral $b$, equality forces $t=1$ and the plus sign. For $M=b^3$ and offsets $1,2$, $b^2-x=\Delta b^2/(\sqrt{b^2+\Delta}(\sqrt{b^2+\Delta}+b))<1$. The first stops next, the second continues strictly. For $b^2-1$ use powers of $b+\sqrt{b^2-1}$; even growing $b$ does not help.
* Scaling the $A=2$ unit by $2^r<T$ keeps the ceiling error below one; the LCM $2yT2^r$ is exactly the scale for the squared unit and half the multiplier. At multiplier 1 the next gcd is $(2yT,T^2)=T$, giving another 2. Thus arbitrary **finite** delays exist with changing entries.

**R81–96, P96–123.** $Y_0^2-x'^2=H^2/4$ and $Y_0-x'=H/(2w^2)$. Substitution gives $(H',Q')=(H/2,2Q^2-1)$ for D and $(n,Q)$ for R; the latter costs $m-x'>H/2$. For integral $h,T$ the ceiling implies $h<T+\sqrt{T^2-1}<2T$. The rounding error from $Y_0$ is below $1/2$, giving D for even $h$, R for 1, else $m=hT^2-a$, $a=(h-1)/2$, $E=hT^2+a^2$. Since $(m,h)=1$ and the reductions modulo $T,T^2-1$ are $-a,a+1$, respectively, the displayed $J_*$ is exact. $(g')^2$ divides both $m^2$ and $Un^2(T^2-1)$, thus divides $UJ_*$. With $J_*\le a^2(a+1)^2<h^4/16$ this proves (3).

For a hypothetical next integral alignment $(G,S)$, extracting the squarefree part $d$ yields two positive norm-one units in the same order. Discreteness and division by the smallest positive unit above 1 justify indices $f,l$. The two coordinate equalities combine to $2G\epsilon^l=h\epsilon^{2f}+1$; multiplication by $\epsilon^{-l}$ gives $b_l=h b_{2f-l}$. Thus $z=2f-l>0$. Reducing the addition law modulo $b_z$ and using $(s_z,b_z)=1$ forces $z\mid l$ by strict increase. Ratios $l/z=1,2$ give 1 or even $h$; otherwise $z\le f/2$ gives $h\ge\epsilon^f+1+\epsilon^{-f}=2T+1$. No further integral alignment.

After $r\ge1$ doubles, $h<T_0\le T^{1/2^r}$; (3) yields $Z\ge16\sqrt T\ge m^{1/5}$ or $m^{1-o(1)}$ for diverging $r$. At the odd post-R alignment $h=T$, $(a,T)=1$ and $\gcd((a+1)^2,T^2-1)\le4(a+1)$, giving $Z\ge T^2/3$. An even post-R gap starts doubles, whose new $T$ is odd, so at most two R moves occur. At exit $E\asymp m$, hence $\log n''\sim1.5\log m$. Equal lifts force $H=g,Q=t$; a triple needs two aligned edges. The costs give excess at least $(1/5)/3=1/15$ for recurring triples and $(2/3)/3=2/9$ for unbounded runs, since their finite schedules have unbounded exits. No immediate $4/3$ claim is smuggled in.

## 4. X3 — the remaining adjacent row

**Power sieve (R102–119, R287–292, P201–211).** With $P=n^{10^{-10}}$ three cubings cost only $27\cdot10^{-12}$ in the lift exponent. The independent height test in §5 below gives a bounded relation using $N=64$ *before* row selection. Write $u=\gamma^k,u'=\gamma^l$ by Bézout. For $D=\log w$, $e=(2k,l)$, (9) and the adjacent reverse divisor bound give $\log s'-\log g-2\log P\le\mathcal G\le e(D+\log P)/k+\log2$ by applying the product formula to $\gamma^e-1$. Here the finite absolute-log cost of $u$ is at most $\log U$. From $H<w$, $x'=H(w^2-w^{-2})/4$, and the formulas for $s',w'$,
$$
\log s'=(l/k)D+O(2\log P),\quad
\log m=2D+\log g+O(4\log P),\quad
\log g\le\min(D+2\log P,(2l/k-2)D+4\log P).
$$
The indicated error allowances suffice: radical ratios cost at most $\frac12\log P$ and rounding and factors of 2 cost bounded constants. Thus the error in the integer inequality R117 is at most $(10k+e)2\cdot10^{-10}<1$. For odd $l$, $2k-1\le l\le k+1$; for even $l$, $2k-2\le l\le k+2$ with odd $k$. The only reduced ratios are $1,2,3/2,4/3$. For $3/2$, $\log g/D\to1$ on the subpower tail, so $\log n\sim2D$ and $\log m\sim3D$.

**Table and propagation (R121–143).** Expanding $m^2-x'^2$ at $m=Y_0+C/2$ gives $J_0^2=Cm+(H^2-C^2)/4$. Also $2x'=J_0(w'-w'^{-1})$. The denominator of $C$ divides $bc$ for $V=Ab^2,U=Ac^2$; $Y_0-x'=O(n^{-1/2})$ rules out even the smallest negative allowed $C$, and $m-x'<1$ gives $C<2$. Substitution of $w'=w,w^2$ gives R,D. For S, $w=\lambda^2$, $w'=\lambda^3$, $a=\lambda+\lambda^{-1}$, $z=a^2-2=w+w^{-1}=2n/H$. Then
$$
T=a(z-1),\quad J_0=\frac H2\frac{az}{z+1},\quad
C=2m-2n^2/H+H=H/(z+1).
$$
For T use $\lambda^3,\lambda^4$ and $z=\lambda^2+\lambda^{-2}$: the difference quotient is $(z^2-1)/z$, $T=z^2-2$, $C=H/z$, hence rational $z$.

Non-D gives $J_0^2\ge m/(2P)$, excluding R and T at a subsequent match (T requires $H<2z\le4w^{2/3}$, hence $H=O(n^{2/5})$). R→S gives $C_{\rm new}=nh/(2nb+h)$ for reduced $H=h/b<2$; the cancellation is at most $h^2$, incompatible with $h,b\le2P$ and denominator $\le P$. Rational S→S gives R139: with $a=p/q$, $q^2=\operatorname{den}z\le P$. The two homogenizations are coprime since their difference reduces to $1-a$ off primes of $q$, and $a=1$ is not a numerator root. Multiplication by $C/2$ leaves denominator $\ge p^3/(4P)$, impossible for $p>n^{1/4}$. T→S has new $a=z$ rational. Thus the stated short path to D is forced for the other matches.

At D the monic quadratic forces a rational gap to be an even integer. It cannot halve forever. At the first failure $r>2H^2$, $n=r^2/(2H)-H$, so $H\le n^{1/3}$. S would require $H^2\ge2n/P$, T requires $H^{5/3}\ge n^{2/3}/P$. R leaves odd gap $n=r^2/2-1$ with $r$ even, incompatible with the forced D. Recenter locally; no unbounded iteration of the $P$ estimate is justified or needed. Contraposition gives the claimed $10^{-12}/2$ excess.

**Irrational S (R147–171).** $n-x=C(z+1)/w>C$ forces $0<C<1$. Substituting $n=Hz/2$ and $m=J_0T/2$ gives (4), since $x''=x'T/2$. In particular
$$
z^2-4=4s^2/U,\quad [Z]=[U J_0^2]=[U(z+2)]=[z-2].
$$
Outside $2U$, $z=2bt/c$ is integral locally and $z\pm2$ have no common prime there. On the tail $[U],[Z]$ are nontrivial by X4 and distinct by irrational $a$. The four real sign choices give average positive part $\max(a_1\log X,b_1\log Y)/2$, not the half-difference. R157 means inversion is **not locked**: a simultaneous flip exists but so do single flips. $u^3=(u')^2$ adds no independent coordinate. A match at $Z,W$ requires another S; $[W]=[U]$ instead tests returns of distances two and three.

$J_0^2(D_0^2-1)=4x''^2$ follows by squaring $D_0=T^2/2-1$. Expanding and conjugating gives norm $16((p^2-x''^2)^2-p^2J_0^2)$, with the other rounding conjugate asymptotic to $4p$. Multiplication by $Z^2\operatorname{den}(J_0^2)$ already supplies divisibility by $G^2$ via $G\mid p,M''$. This does not rule out other congruences. In (6) $G=B/q$ follows from $(q,r)=1$, and rationalizing $p-B/\sqrt Z$ gives exactly the displayed strict filter. The next scale is $Br$, never a fresh seed. The second-match identity follows from $x=H\sqrt{z^2-4}/2$ at the new start. These tests are necessary and sufficient locally, not an exclusion.

**Realizations (R175–188, P214–230, P289–309).** Odd trace recursion preserves $t_*\equiv2\bmod4$; the two half-power quotients are integral symmetric sums in the unit and its inverse. Their squares give $(t_*\mp1)/(a_0\mp1)$ and positivity gives $qr=y$. With $t=t_*$, $n=t(2t+1)/2$, $m=t(2t-1)(t+1)/2$ are integers. The first rounding gap is $(2t+1)/(2(t+\sqrt{t^2-1}))$, the second $1/4+H/(2w^2)<1$ for $z\ge52$. The actual gcds are $2t+1$ and $t(a_0+1)r/2$: after cancellation the latter reduces to comparing $(2t+1)(a_0-1)q$ and $(2t-1)r$. Use $(a_0-1)q\mid t-1$, $r\mid t+1$ and even $t$. Thus $U=A,Z=2(a_0-1)$; both $Z$ and $z+2=2(a_0+1)r^2$ have odd 2-order. The trace determines the positive $w'>1$ uniquely. Varying $a_0$ as specified preserves coprimality, and the log ratio is $O(1/k)$. For fixed $a_0$, a subpower $W$ would contradict the fixed-menu lemma on $(U,Z,W)$. Direct replay also gives the two finite continuations $287,574,574,574$ and $39,3,3,3$ after debit one.

**Restricted displacement (R192–233, P233–286).** I rebuilt the polynomials over $\mathbb Q[d]$ without interpolation: translate $z^4+2z^3-z^2-2z$ by the binomial formula and square the formal root series to determine its coefficients. Removing all $\pm2$ factors gives primitive residual $63d^3+70d^2-28d+40$ for $L_d$. All 16 specified primes pass both leading-coefficient and exhaustive residue tests. Thus no other rational zero occurs, including pair collisions among the $B_k$. This proof does not sample displacements.

Write $B=B_0=z^{10^{-6}}$. The next omitted term for each $i$ is $O(B^{4-i}B^{i+2}y^{-3})$, and $y\sim\sqrt z$. Since $\operatorname{den}(y)^2\le B^2$, a common denominator $\le B^6$ for coefficients, $y^9$ and $1/C$ cost at most $B^{16}$ in $\delta$. With $|\delta|\le9B$ its height is below $B^{20}$. For nonzero $\delta$ its spacing beats $O(B^6/y)$; at zero, $|L_d|\ge B^{-6}$ beats the remainder after division by $y$. The known sign of $p-x''$ therefore gives $p-x''\ge B^{-25}z^{-1/2}$ even without assuming strictness there.

Substitution gives $R(z)=(8p/C)(8p/C-2\delta)$. At most one of five $R(k)$ vanishes. Clear coefficients and the two RHS multipliers (degree $\le9$ in $d$ for the polynomial part, plus squared denominators for $\delta,1/C$; $B^{80}$ suffices), then multiply by $\operatorname{den}(z)^9$. Modulo $(p,|\operatorname{num}(z-k)|)$ the RHS vanishes and the LHS reduces to that multiplier times $R(k)$. For safe $k$ this is nonzero of size $\le B^{80+9+41}\le B^{200}$. Bounding gcds factorwise in $G^2\mid M''^2$, a safe factor costs $\le B^{400}$, one unsafe factor $\le(2Bz)^2$, and $Z$ and the numerator of $C^2$ cost $\le B^3$. Even five safe charges fit $B^{2100}z^2$; no pairwise coprimality assumption. Using $x''\ge z^{9/2}/B^2$ gives $W\ge z^{2-2127/10^6}>z^{1.9}$ and $n'''\le z^{10}$. Shifts $-2,2$ already give rational $a$ or square $Z$. Nothing here furnishes a low-height displacement in general. **Unrestricted S and the subpower branch remain open.**

## 5. X2 — local orders, mismatched scales and absorption

**R239–268, P156–167.** Set $S=s_it_i$, $J=(S,s_j)$. Since $M_{i+1}=g_iS\mid M_j=g_js_j$, coprime cancellation gives $S/J\mid g_j$ and $J\ge S/g_j$. Only adjacent cuts give $s_j/J\mid g_i$ automatically. At $(M,V)=(15,2)$, distance 2, $s_j=6765>165=g_iJ$ although the classes agree.

For $r=x/n$, $u=(1+r)/(1-r)$. Thus $(X-1)^2/X=16r_i^2/(1-r_i^2)^2=16V_i S^2/U^2$, and $(Y-1)^2/Y=4r_j^2/(1-r_j^2)=4s_j^2/B$. For a nonunit the corresponding order is $-|v^*(a)|$, for a unit it is $2v^*(a-1)$. Consequently each extension gives the same positive-part minimum
$$
[\min(v_p(S)+v_p(4)+v_p(V_i)/2-v_p(U),\
v_p(s_j)+v_p(2)-v_p(B)/2)]_+ .
$$
Normalized weights sum to one; no integrality or splitting assumption. In particular 2 contributes **+2,+1** before costs. Taking away denominators or charging both gives
$$
\log J-\log U-\tfrac12\log B\le\mathcal G\le\log J+\log8+\tfrac12\log V_i.
$$
Trace poles cost at most $2\log U+\log B$. Independently, $\exp(2\mathcal G)$ is the gcd of the two **reduced numerators** from the $r^2$ formulas, testing every prime at once. Examples $(M,V,d)$:

|Input|$J$|$\exp(2\mathcal G)$|Stress|
|---|---:|---:|---|
|12,2,1|6|72|ramified 2|
|21,3,3|273|99372|ramified 3|
|45,11,3|63|7938|dyadic common order $1/2$|
|48,25,1|24|9216|both rational, direct numerator check|
|17,3,3|85|1156|strictly below $J^2$: dropping costs fails|

**R272–300.** The product formula gives half the sum of absolute logs. Simultaneous inversion gives the archimedean half-difference in (10); for positive rationals the single real place gives the same absolute-log expression, but $\mathcal B(X)\ge\log X$ then. At common places signed powers stay close to 1. For $T=X^a/Y^b\ne1$, $\mathcal G\le h(T-1)\le h(T)$ by positivity at infinity and the ultrametric inequality. Thus (11) is a strict sufficient certificate, not a necessary condition for each relation. The $N+1$ fractional parts give error $<A_*/N$; $N>A_*/a_*$ rules out a zero multiplier and both are $\le N$. Paying $N(2\log U+\log B)/2$ plus the lower-bound costs gives precisely (12).

**Critical scale check: PASS.** $w>\sqrt{2n-1}$ and $w\le2n\sqrt V$ give R296–297. Adjacent $g_i<\sqrt{2nV_i}$ and $s_j>(m-1)/\sqrt{2m}$ give $\log J\ge L_i/4-\frac12\log P-O(1)$. With $A_*\le5L_i$, $a_*\ge L_i$, $5/128+65(3\cdot10^{-10})/2<1/4$, so 64 works. For fixed $d$, $L_j/L_i$ is between $(3/2)^d-o(1)$ and $2^d+o(1)$; a positive fraction **of $L_j$** suffices with R299's budget. As $d\to\infty$, $\log J\le\log M_{i+1}=O(L_i)=o(L_j)$ and $\nu/\alpha\to\infty$. Even the later boundary cost need not be $o(L_i)$. A lower bound relative to $L_i$ alone cannot force bounded exponents. R331's normalization is explicitly fixed-distance.

**R304–315.** Pass to fixed coprime exponents only on a bounded-relation subsequence. For $\gamma^k=u_i,\gamma^l=u_j$, common order for $\gamma^{2k},\gamma^l$ equals the positive order of $\gamma^e-1$, $e=(2k,l)$, by Bézout in the local unit group (zero on nonunits). The archimedean signed sum is $e\log\gamma/2+\log(1-\gamma^{-e})$; finite poles are $o(L_i)$. With $D_i=\log w_i$, (9) thus gives $\log J=eD_i/k+o(L_i)$. Repeating for $Y^2$ replaces $e$ by 2; subtract using $(s_j,t_j)=1$ to obtain the second formula of (13). Conversely a large combined overlap forces a bounded relation by the squared test, so small $J$ forces both overlaps small at fixed distance. Finally $T_r(z_*)+2$ is a square for even $r$ and $z_*+2$ times a rational square for odd $r$ by the symmetric Laurent quotient. Since its class is $[V_hV_{h+1}]$, even parity forces a match, and two changes force odd/odd and equal outgoing classes. No periodicity without these conditions.

**R319–356, P177–200.** $x_{h+1}^2=x_h^2+x_h^4/H_h^2$ gives (14), starting at $H_i^2(T_k(z_*)-2)/4$. Thus $P_1=h_0^*(X^2-4)/16$, then $P_2=P_1+P_1^2/h_1^*$ and $P_3=P_2+P_2^2/h_2^*$, not a shortcut between equal classes. Actual examples: $182,203$ gives $203,7,203$ with $(S,J,g_j)=(14,1,42)$; $17,3$ gives $3,11,211,3675$ with $(170,85,4)$. Here $3675=3\cdot35^2$. Neither is an asymptotic example.

For fixed distance $a_h+b_h=r_h$, $b_h\le r_h/2+o(1)$, $\log s_{i+h}/L_i=\log w_{i+h}/L_i+o(1)=a_h+o(1)$ and $r_{h+1}=r_h+a_h+o(1)$. Thus a power gives $\theta=e a_0/k+o(1)$ and $a_d=l a_0/k+o(1)$. Generally $S/J\mid g_j$ yields $b_d\ge2a_0-\theta-o(1)$; doubling this lower bound and using $r_{d+1}=2r_d-b_d+o(1)$ proves (15). The intervening-sum statement R344 rewrites the **middle** bound; it alone would not imply the next-step slowdown. Exact $n_j>S^2/(2J^2 V_j)$ and $t_j\le n_j J/S$ remain true for variable gaps. Cancellation also gives $s_j/J\mid g_i\prod_{i<h<j}t_h$.

* A–B–A, $\theta=o(1)$: $b=a_1\ge3a_0-1-o(1)$, $r_3\le2+2b+o(1)$. If $a_0\to1$, squeeze $b\to2,r_2\to4,b_2\to2,r_3\to6$.
* A–B–C–A: replace $b$ by $b+c$; fastest prior growth gives $r_3\to8$, $2-o(1)\le b_3\le4+o(1)$ and $r_4\le14+o(1)$.
* Any fixed $d$: $r_d=1+\sum_{h<d}a_h+o(1)$. Small overlap means gcd absorption, not contradiction. $S/J$ occurs in both $M_j,n_j$, hence in the next runner-up. This gives the $K$ price in R354; for $d\ge2$ the previous $g_{i+1}$ is already in the runner-up and divides $g_iS$. Only a third layer occurrence must increase $K$.

**Fast blocks (R360–382).** All $d$ specified small gcds are needed. They are equivalent to log-growth ratios tending to 2 by the preceding recurrence. Under a bounded relation $l/k\ge2^{d-1}$, $z_*=n_i^{2/k+o(1)}$ with subpower denominator by monicity, and $P_d$ has subpower-height coefficients. Divide $P_d(T_k)$ by $T_l-2$. At $z_*$ the actual ratio has denominator $\le4V_j$, independent of the potentially huge $g_j$. Subtract the polynomial quotient: the remaining rational has subpower denominator but size $\le n_i^{o(1)}/z_*$. It vanishes; leading-term dominance then forces polynomial divisibility. On the $l$-th roots of unity the coprime power $k$ permutes trace roots, with nonzero derivative at interior double roots, and simple endpoints. Thus $T_l-2\mid P_d$.

Degree gives $l\le2^d,k\le2$; $k=2$ conflicts with odd $l$. For odd $l$ evenness of $P_d$ forces the coprime divisor $T_l+2$ too, impossible for $d\ge2$. Even $l$ forces S at $j$, with $R=T_{l/2}$ and subpower-height $C_j$. The same dominance forces $P_d=C_j^2(R+1)^2(R^2-4)/4$. Completing the square in the final recurrence makes $P_d+h_{d-1}^*/4$ a square over $\mathbb C$. But the proposed shape differs from $(R^2+R-2)^2$ by $-4R-8$; no constant shift removes its degree-$\deg R$ term. Distinct squares of that leading degree must differ in degree at least $2\deg R$. This excludes bounded powers, **not** a single fast block ending in absorption. The ensuing slowdown excludes recurring fixed-distance returns on an everywhere-fast tail.

## 6. X1 — fixed fields and quantifiers

**R388–403, R506.** I checked [Evertse–Ferretti, Annals 177, pp. 513–514, (1.1)](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=1). The local-degree normalization, max norm, fixed bases and field agree. Taking logs and adding $r h$ to the normalized inequality gives R392–395. Only the classical qualitative theorem is needed.

Suppose distinct nontrivial classes in a fixed finite menu have $\log J\ge\delta L_j$ infinitely often. Their compositum is fixed and totally real. Independent flips prevent any collision of grid monomials, also for signed exponent differences. Then $\mathcal G\ge\delta L_j/2$, $\mathcal B=o(L_j)$. With $r=(N+1)^2-1$ the pivot differences are a basis: the omitted constant has zero difference-coordinate and permits recovering the pivot. At infinity the full monomial log sum cancels; discarding minima costs at most $N(h(X)+h(Y))$ by the product formula. The finite max-log sum costs at most $N\mathcal B-\mathcal G$. Hence the claimed $(8N-r\delta/2+o(1))L_j$ bound and height $\le8NL_j+\log2$ leave a fixed margin for fixed sufficiently large $N$. Finitely many pivot choices give a recurring fixed relation, nonzero even after the constant is restored.

Choose shortest recurring support $s$. A single term cannot vanish, and every distinct ratio has height at least $\mathcal G-\log2$ by the common-place argument, ruling out a fixed two-term relation. For $s\ge3$ the $s-1$ coordinates with the last term their negative sum have bases obtained by omitting a largest term. Full projective height dominates a ratio height up to fixed coefficient costs. The outside maximum contributes at most $N\mathcal B+O(1)$ before dimension factors, so deleting the largest at infinity leaves $\mathcal L\le-H_*+o(L_j)$ and vector height $O(L_j)$. The second fixed positive margin forces a shorter relation. This contradicts minimality. Neither extraction is uniform in a moving compositum.

Consequently a finite menu would force eventual adjacent equality by the adjacent lower bound, contradicting S isolation. Two bounded consecutive lifts recurring also fail: they must agree in class, then the odd support restriction outside $U$ puts $[Z]$ in a finite menu, distinct from $[U]$. Bounded class is not bounded lift.

**R407–422.** Use the tests in order, not as independent mutually exclusive descriptions. Infinite $E_1$ takes priority and late S edges are isolated because $[U]\ne[Z]$. Otherwise some infinite $E_D$ gives a fixed distance by pigeonholing, not a fixed class. If every $E_D$ is finite but some $F_D$ infinite, late minimal dependencies have at least three distinct entries; finitely many patterns at fixed span suffice even if a minimal subtuple starts later. Finally if both sets are finite for every fixed width, a late deficient window would yield a zero singleton, duplicate, or larger zero subset. The onset depends on width. Conversely full rank eventually for each width excludes all three. These are S and then A/B/C, not a claim of three alternatives before S is separated.

In B/C infinitely many revisits must have most-recent gaps tending to infinity along those indices, else some bounded $E_D$ recurs. Finite revisits and arbitrary sparse mixtures remain allowed. Rank grows without bound in every case by the finite-menu result. The prime blocks, dependent triples and spaced reserved vector in R422 give the stated **words**, not orbits. The verifier cross-checks finite priority by XOR subsets versus elimination and separately checks sparse revisits. No finite prefix decides an infinite alternative.

## 7. X5 — constructive stress tests

**Direction 1: paid returns (R428–451).** With two seed copies the top two prime orders $a\ge b$ change at new order $c$ to $\max(a,c),\max(b,\min(a,c))$. Thus the runner-up ratio is $g/f$, $K$ gains $f$ and $E$ gains $tf/g$. Unroll $U=t^2V-s^2$ to get (17) with $s_hT_{h+1,b}=M_b/n_h$. No historical multiplier can be chosen afresh. With both lifts $2\bmod8$ and a new dyadic high, the seed term vanishes mod 8 and debits are $1,4,0$ by depth. $N_0\ge1$ and $N_0+4N_1\equiv6$ require at least three rows and exactly $(2,1)$ at length three. At each D, $H\mid n^2$ for integral gap, so the nonincreasing required valuations $\lceil(r-j)/2\rceil$ cost at least the sum after deleting the first two. This cost is monotone, not a bounded resource.

For $k=2^h$, odd powers of $8+3\sqrt7$ have odd $y$. Every odd candidate starts correctly modulo 8; adding $2^{e-1}$ toggles bit $e$ for $e\ge3$ including the odd multiplier squared. Thus an odd representative $l<k^2$ exists. $D^2>7k$ gives the strict $k$ cell, $(D,k)=1$, and $U=7$. Then $(7y,a)=1$, $lk/(a+y\sqrt7)<1$ and the true gcd is $lk$. Squaring the unit halves the multiplier at exactly the incoming LCM. Depth is bought by **varying the seed**.

**Two returns (R455–474, P311–354, P368–382).** I started with $R=15/1568$, used $x^2=1/R$ and integer square-root comparisons to get the least $n$ with $n^2R\ge1$, then subtracted the exact Fraction $1/n^2$. At each row $M$ was recomputed from the entire root history, the runner-up as the gcd of all one-deletion LCMs and $K$ by division of the full product. The table gives post-state columns after $t$; $g$ is computed **before** the debit.

|$n$|$g$|$s$|$t$|$U$|$M'$|runner-up|$K'$|
|---:|---:|---:|---:|---:|---:|---:|---:|
|11|1|56|11|494|616|56|1|
|28|28|22|1|10|616|56|28|
|195|1|616|195|794|120120|56|28|
|4263|21|5720|203|1546|24384360|168|196|
|620165|13195|1848|47|10|1146064920|316680|1372|

Every row has $(n-1)^2V<M^2<n^2V$ and positive post-residual. In particular
$$
15/1568-\sum_{n\in\{11,28,195,4263,620165\}}1/n^2=10/1146064920^2>0.
$$
For $B=30,H_*=300$ the first returns are $0\to2$ (peak 494) and $2\to5$ (peak 1546), with no intervening small lift. The rectangle has exactly this one hit. Raising the strict peak threshold to 494 drops the first; lowering the bound to 9 removes both. The dyadic maximum remains 3. Odd purchases are $11,1,195,203,47$ with $203=7\cdot29$; $K$ gains $28,7,7$ on its nontrivial updates. The two 10s lead to **794 versus 42474**. Same lift, different state.

The $95,81$ replay gives $776,79,7971,30536699,23$, dyadic highs $0,1,2,2,2$, next $37617902$. The 5355 control buys $817,4$, then has gaps $3268,1634,817$, exit $103082258168984955935720010719767$ and $K_6$ orders $(1,3,2)$. The 472 control buys $77,725,1$ and comes back to 38 with next lift $1468582$. All quoted return triples agree. These verify finite purchases only.

**Direction 2: never returning (R478–488, P357–405).** For $p^e\Vert E$ the top order is unique and above the doubled seed; in (17) every summand except its debit is divisible by $p^{2e}$. Thus $V\equiv-(M/r)^2\bmod p^{2e}$ with unit quotient. An odd $p\equiv3\bmod4$ or $2\mid E$ excludes a square, preventing a stop. The new order gap is $c-a$ if $c>a$, else $a-\max(b,c)$, so witnesses can erode. A fixed finite set of first **square-residue** filters admits a common positive $-1$ residue; this is not a claim about all exact historical residues. Preserving the two tests forever would give strict continuation and $V_j>\max(10,j)$, but no induction is proved.

For $31,11$ I enumerated negative nonzero square residues rather than using P's Euler test, and checked (18) at full tested prime powers. The first unblocked bound falls $4259\to2771$ at 16; 10001 at 18 is censored. For $51,28$, $E=10,370$ protects $199,12331$ but the next root 170 leaves $10,E=37$. For $117,77$, roots $14,44,396,11396,1333332$ give $1403,8291,10,1,0$. Two record increases do not prevent termination. Zero is not a return.

## 8. Dependency, honesty and verifier audit

* **R8–18, questions A–E:** A remains open; the two finite resets are exact. B is exhaustive in the ordered sense above. C pays the later scale and only excludes bounded relations after a fast block. D leaves unrestricted irrational S open. E proves a recurrent-square limsup and refutes the indicated **immediate** extensions, not every delayed bound. Even complete S exclusion would leave the distinct-adjacent regimes.
* **R501–510, P1–415:** zero ES / `EffectiveSubspace.lean` use. The sole mention is R508's disclaimer. Vojta Conjecture 9 occurs only in R509, marked **[CONDITIONAL]**, and supplies no inference. The classical theorem at R390 is independent of either. P imports only standard-library arithmetic, iteration and typing; no build, external proof, other track or network input. I used no other Round 14 track.
* **R512–521:** tiers 1 and 2 properly open; tier 3 only special exclusions; tier 4 necessary conditions, not sufficiency; tier 5 local equivalences with all filters; tier 6 finite results and concrete refutations only. No upgrade of numerical evidence to a tail theorem.
* **R490–499, R523–572:** all 38 stdout lines reproduced. AST plus execution tracing reached all 24 function/method bodies and all 65 assert statement starts. Only P410, the optimization-mode error, was not reached. No dead proof routine detected. This is statement-start coverage, not branch or mutation completeness. P164–166 probes selected primes and a lower bound, not arbitrary extensions; P201–210 does not prove the height threshold or polynomial divisibility. P214–230 and P306–308 print some continuations without asserting the entire advertised sequences. P335–354 asserts membership, not uniqueness. P381–382 prints rather than pins the next lifts. P has no X1 quantifier proof test. These are coverage limits, not failures of the stated finite results. The independent checks above address numerical gaps; the proofs, especially X1 and the fast-block argument, remain paper arguments.

## 9. Reproduction

From the lab root, with assertions enabled:

~~~sh
python3 -B theory-exploration/round14/r14-redteam/verify_r14_rt_x.py
~~~

Exit 0, empty stderr. Exact stdout:

~~~text
X4 square strict/end/n=1: 49553 3647 2415 integral exits: 3363
X3 Pell prefixes: 128 explicit S: 3 direct polynomial certificates: 16
X2 distances 1-5: [8801, 8734, 8714, 8709, 8709] same class: [267, 262, 137, 43, 12]
X2 ramified 2,3 / rational / absorption / wrong reverse bound: checked
X1 finite S/A/B/C priority: [7735, 6552, 1560, 960] sparse revisit control: checked
X5 unique hit: [(56, 30, [2, 5])] lifts: [30, 494, 10, 794, 1546, 10, 42474]
X5 guard: 20 cuts, step 15->16: [4259, 2771] step 18 capped; both failures replayed
Subject coverage: functions 24 assert starts 65 unreached statement starts [410]
Subject stdout: 38 lines identical; stderr empty
R14-RT-X PASS (finite checks only)
~~~
