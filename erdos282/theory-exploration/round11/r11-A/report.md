<!--
SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
-->

# Task 069 · R11-A · The odd prime-power additive-fiber transition

## 1. Executive summary

[PROVED — PAPER] **Main theorem.** For every odd prime power $q=p^e\ge7$ and every single stationary system (1), the five least arities for ordered sums are
$$
\boxed{(k_{\rm cov},k_{\rm pos},k_*,k_{\rm reg},k_{\rm loc})=(q-1,q,q,q,q+1).}
$$
At $q$ every root fiber has the expected dimension and uniformly positive finite critical Hausdorff measure. Nevertheless, in **one fixed fiber** the lower local estimate fails at arbitrarily small scales. At $q+1$ and above the two-sided local estimates hold. This includes every admissible rational parameter, for which $e$ must be even. The structural theorem needs neither even $e$ nor sign symmetry. The exponents are universal; in normalized coordinates the geometric bounds can even be chosen uniformly over the coefficients at fixed $q,k$ (Sections 6–8). No uniformity as $q$ varies is claimed.

[PROVED — PAPER] **Decisive cut.** Write $Q=\log_2 q$. The even absolute Fourier pressures are $p_{2r}=(Q-r)_+$, where $x_+=\max(x,0)$. For $q\ge9$ the dyadic cut at the least power of two $L>2Q$ suffices since $L\le q-1$. For $q=7$ the separate argument uses $D=2\lceil Q\rceil=6=q-1$ and $p_6=0$ (see the boundary table and §§11–12). A two-block estimate using the **same** zero-rate moment yields exponential decay of one more Fourier factor. This avoids both finite shell searches and a separate dimension argument.

[PROVED — PAPER] **Boundary.** None of the following three sizes is admissible for the original rational problem. For the structural class put $D=2\lceil Q\rceil$.

| $q$ | $L$ | $D$ | $q-1$ | conclusion |
|---:|---:|---:|---:|---|
| 3 | 4 | 4 | 2 | $p_2>0$; no spare by this test |
| 5 | 8 | 6 | 4 | $p_4>0$; no spare by this test |
| 7 | 8 | 6 | 6 | **the entire theorem holds** using $p_6=0$ |

[OPEN] At $3,5$ failure of the shortcut is not a counterexample to the five equalities. See §9 for what is proved there.

**Positioning.** Fan–Liao study the rational map, not these thresholds. This is a project-formulated problem on that system, with a standalone theorem for the larger class. Neither a literature-posed additive conjecture nor external novelty is claimed. Labels apply through their proof blocks. [PROVED — PAPER] denotes a mathematical argument, not formal certification; [EXACT COMPUTATION] denotes finite checks only.

## 2. Objects, normalization and exact states

[PROVED — PAPER] Let $p$ be an odd prime, $e\ge1$, $q=p^e$, $u=qd$ with $d\in\mathbb Z_p^\times$. Take the same branches in every lane and at every time:
$$
 b_s(x)=s+ux+\tfrac{s}{2}u^2x^2+\sum_{i\ge3}c_{s,i}u^ix^i,
 \qquad c_{s,i}\in\mathbb Z_p,\quad s=\pm1. \tag{1}
$$
Words compose outermost first. The divided difference of each branch is $u$ times a unit, while opposite branches have distance one. Thus infinite coding gives a compact set $K\subset\mathbb Z_p$ with distance $q^{-n}$ at common prefix length $n$. Use its fair Bernoulli law $\nu$, the max metric on $K^k$ and normalized Haar measure on $\mathbb Z_p$.

For $F_k(y)=\{\mathbf x\in K^k:\sum x_i=y\}$, $y\in\mathbb Z_p$, put
$\beta_k=2^k/q$ and $s_k=\log_q\beta_k$. The minima test, respectively:

1. all fibers nonempty;
2. all fibers of positive Hausdorff dimension (we obtain a uniform positive lower bound);
3. $\dim_H F_k(y)=s_k$ for every $y$;
4. $0<c\le\mathcal H^{s_k}(F_k(y))\le C<\infty$ uniformly in $y$;
5. coverage and $\mathcal H^{s_k}(F_k(y)\cap B(x,r))\asymp r^{s_k}$ uniformly for $x\in F_k(y)$ and $0<r\le1$. Here $B(x,r)$ is the closed ball $\{x^\prime:d(x^\prime,x)\le r\}$.

Require $s_k\ge0$ for the last three. The local obstructions also work if only occupied balls are tested. No monotonicity of dimension equality is assumed.

**Rational specialization.** Write $a=A/q$, $A$ a unit (so $|a|_p=q$), and suppose $\sqrt{1-a}\in\mathbb Q_p$. Since $v_p(1-a)=-e$, this requires even $e$; equivalently one needs even $e$ and the unit $q-A$ square modulo $p$ (lift one digit at a time using the unit derivative). Put $c=1/\sqrt{1-a}$ and $C^2=1-1/a$, $C\equiv1\bmod q$. In $x=cz$ the map $ax+1/x$ becomes $az+(1-a)/z$. Norms above one grow; below one there is escape or a pole. At unit norm integrality requires $z^2\equiv1\bmod q$, i.e. $z\equiv\pm1\bmod q$. In $z=Cw$ the map becomes $a(w-1/w)$. Its two inverses on the disk are
$$
 b_s(t)=ut+s\sqrt{1+u^2t^2},\qquad d=(2A)^{-1}.
$$
Take the root at one; coefficient recursion divides only by 2. Solving the quadratic and iterating the contractions identifies the bounded set exactly as $cCK$. Thus original targets range over $cC\mathbb Z_p$ and are divided by $cC$; in the first scaled disk divide just by $C$. The metric scale is $|cC|_p=q^{-1/2}$ and $s$-measure scales by $q^{-s/2}$, not by a parameter-dependent distortion. No coverage of all $\mathbb Q_p$ is intended.

**Maps.** Put $[W]=W-W(0)$, $U_W=[W]/u^{|W|}$, $U:W=[U\circ W]/u^{|W|}$. For uniformity use the parameter-independent compact space $\mathcal C$ of centered series with slope in $1+q\mathbb Z_p$ and degree-$i$ coefficients in $q^{i-1}\mathbb Z_p$ for $i\ge2$. Coefficientwise compactness and uniform tail decay give continuous evaluation and differentiation. One update substitutes a series integral in $ux$, centers and divides by $u$; the new slope is $U'(s)$. This proves invariance, and coefficientwise congruences between incoming maps persist because centered differences contain $u$. Each $U$ is isometric. The moment proofs also work with the smaller compact closure of the $U_W$ including identity: it is update-invariant and contains every $U_P$ used below.

If the last $j$ letters are $P$, the current map satisfies, coefficientwise,
$$
 U\equiv U'(0)Y_P\pmod{q^j},\qquad Y_P=[P]/P'(0). \tag{2}
$$
Expand the older map at $P(0)$; terms of order at least two contain $u^{2j}$ before division by $u^j$. The first-order term is exactly the stated slope times $Y_P$. This holds also after differentiation. $Y_P$ is a unit multiple of $U_P$.

**Signed counts.** Fix $\epsilon_i=\pm1$. For $Z=(\mathbf U,t)\in\mathcal C^k\times\mathbb Z_p$ count length-$m$ word tuples with $\sum_i\epsilon_i U_i(W_i(0))\equiv t\bmod q^m$ by $N_m(Z)$; set $f_m=N_m/\beta_k^m$. At every compatible column $\mathbf s$ the exact next state is
$$
 \left((U_i:b_{s_i})_i,\ (t-\textstyle\sum_i\epsilon_i U_i(s_i))/u\right). \tag{3}
$$
There is one inherited target, not a choice of new digits at each node. With all signs positive the exact fiber here is denoted $F_{\mathbf U}(t)$; at identity maps it is $F_k(t)$.

For $h\bmod q^m$ let $\phi_{U,m}(h)=\int\exp(2\pi i h U(x)/q^m)\,d\nu(x)$ using residues. For $b>0$ put
$$
 H_b(m)=\max_{U\in\mathcal C}\sum_h|\phi_{U,m}(h)|^b,\qquad
 p_b=\limsup_m m^{-1}\log_2 H_b(m).
$$
The zero character gives $H_b\ge1$. Orthogonality (sum a geometric progression) gives Fourier inversion for $f_m$ since $f_m$ is $q^m$ times the matching probability for independent fair inputs:
$$
 f_m(\mathbf U,t)=\sum_{h\bmod q^m}e^{-2\pi iht/q^m}\prod_i\phi_{U_i,m}(\epsilon_i h).
$$
A negative sign conjugates a transform. For even $k$, Hölder bounds $f_m\le H_k(m)$, with equality at a maximizing repeated map, balanced signs and target zero. Hence $H_k$ is submultiplicative by (3), as is the maximum of $N_m$ for any fixed signs. Their log rates are limits and infima of block rates, by division into fixed blocks and a remainder.

## 3. Lemma 1 — an entropy witness for the actual equation

[PROVED — PAPER] Use Shannon entropy $H(X)=-\sum_x p_x\log_2 p_x$ with $0\log 0=0$, conditional entropy averaged over the conditioning law, and $I(X;Y\mid Z)=H(X\mid Z)-H(X\mid Y,Z)$. Factoring joint probabilities gives the chain rule; concavity gives nonnegativity of information.

Let $M_n=\max_Z N_n(Z)$ for fixed signs and $b=\lim n^{-1}\log_2 M_n$. There is a stationary ergodic two-sided law of states $Z_i$ and columns $D_{i+1}$ obeying (3) such that, writing $D_1^m=(D_1,\ldots,D_m)$,
$$
 H(D_1^m\mid Z_0)\ge mb,\qquad
 \mathbb E\log_2 f_m(Z_0)\ge m(b-\log_2\beta_k). \tag{4}
$$

**Proof.** From one maximizing state take uniform length-$n$ paths. Pad arbitrarily outside, then average over origins $0,\ldots,n-1$. A subsequential limit exists by diagonal extraction on the countable finite clopen partitions of this compact product. It is stationary by endpoint cancellation and legal by closedness of each edge constraint and vanishing padding probability. No extension of a finite maximizer was assumed.

At an unpadded start the state is determined by the preceding word. Conditioning the next $m$ columns on that word gives a lower bound for conditioning on the state. Summing chain-rule terms loses at most $km(m-1)$ bits at the ends relative to $m\log_2 M_n$. Revealing the origin can only decrease conditional entropy. Thus the averaged law has conditional entropy at least $(m\log_2 M_n-km(m-1))/n$. This passes to the limit: conditional entropy of a finite alphabet given a profinite state is upper semicontinuous, the decreasing infimum over refining finite clopen state partitions. Indeed the conditional probabilities are orthogonal projections of indicators onto increasing $L^2$ subspaces with dense union in the state-measurable subspace, so converge in mean square; entropy is bounded continuous on the finite simplex.

On invariant legal laws, $\inf_m H(D_1^m\mid Z_0)/m$ is a limit by the chain rule and determinism of $Z_m$ from $Z_0,D_1^m$. It is upper semicontinuous and affine (revealing a binary mixture costs at most one bit before division). Its maximum is $b$ by the preceding construction and the support bound $H(D_1^m\mid Z_0)\le\mathbb E\log_2 N_m(Z_0)\le\log_2 M_m$. The maximizing laws form a compact face. Within it successively maximize a countable determining list of cylinder probabilities; the intersection is one extreme invariant law. An invariant event of intermediate probability would split it, so it is ergodic. The support bound gives (4).

## 4. Lemma 2 — conditional slope entropy

[PROVED — PAPER] Take any two lanes of a stationary two-sided update process whose pair columns are ergodic, with pair entropy rate $h>1$. No fairness or independence is needed. Let $P_j$ be the last $j$ pair columns through time zero, $V_j$ the next $j$, and write
$$
 c=\log(U_1'(0)/U_2'(0)),\quad c_j=c\bmod q^j,\quad X_j=(P_j,c_j).
$$
Then
$$
 A'_m:=H(c_m\mid P_m)=mQ-o(m). \tag{5}
$$
The alphabet bound is $(m-1)Q$. The error here can depend on the process and the system; this is not total-variation equidistribution.

### 4.1. Exact analytic input

For odd $p$, $\log(1+z)=\sum_{n\ge1}(-1)^{n-1}z^n/n$ on $p\mathbb Z_p$ has all later terms strictly higher in valuation than $z$, since $v_p(n)<n-1$ for $n\ge2$. The formal product identity (differentiate, then check constants) converges there. Applying it to quotients gives an isometry. Injection and counting modulo every $p^a$, then passage to compatible limits, give $\log:1+p\mathbb Z_p\simeq p\mathbb Z_p$, in particular
$$
 G_m=(1+q\mathbb Z_p)\bmod q^m\simeq q\mathbb Z_p/q^m\mathbb Z_p
$$
cyclic of order $q^{m-1}$.

Compare normalized derivatives of two words that differ just before a common inner suffix of length $a$, allowing different earlier incoming maps. For their ratio $R$ and $x\ne y$,
$$
 \boxed{v_p(\log R(x)-\log R(y))=e(a+1)+v_p(x-y).} \tag{6}
$$
Cancel the suffix derivative. At the differing letters $b_s'/u\equiv1+sux\bmod q^2$. An older derivative on that branch is constant modulo $q^2$: nonconstant coefficients contain $q$ and the input varies by $q$. Dividing the ratio before suffix substitution by its value at zero gives $1\pm2ux\bmod q^2$ coefficientwise (the denominator is a unit with small nonconstant part). Factor $x-y$ in its difference: the remaining factor is $\pm2u\bmod q^2$, of valuation **$e$**, not $2e$. The suffix adds $ae$, and log preserves the valuation. At nine the multiplier $2$ in $2(a+1)$ was $e$ itself.

### 4.2. Transport and information budget

Put $B_i=U_i/U_i'(0)$ and, writing $V_{j,i}$ for a lane word, set
$$
 T_j=c+\log B_1'(V_{j,1}(0))-\log B_2'(V_{j,2}(0))\pmod{q^j}.
$$
By (2), $T_j=c_j+F_j(P_j,V_j)$, replacing $B_i$ by $Y_{P_{j,i}}$; $T_m$ reduces to $T_j$ for $j\le m$ by contraction. The chain rule gives the angle at time $m$ as $T_m$ plus the log ratio of the normalized word derivatives at zero, known given $V_m$. Thus $H(T_m\mid V_m)=A'_m$ by stationarity. Level zero is trivial.

For each fixed $J$ the angle modulo $q^J$ updates by translation determined by the preceding $J$ columns and the new signs: the increment is the difference of $\log Y_{P_{J,i}}'(s_i)$. Given the whole pair past $\mathcal P$ and traversed symbols, old and current angles at this precision determine one another. By the chain rule and stationarity,
$$
 mh-JQ\le H(V_m\mid\mathcal P,c_J)=mH(V_1\mid\mathcal P,c_J)\le mh.
$$
Without the angle the cost is $mh$, since decreasing one-step entropies given longer pasts have Cesàro limit $h$. Let $m$ grow at fixed $J$: equality with $mh$ follows at every length. Increasing $J$ and using strict concavity of entropy gives the same conditional future law given past and full angle as given past alone. In particular
$$
 I(X_m;V_m)\le H(V_m)-mh=o(m). \tag{7}
$$

Fix a block width $w\mid m$. For $j=0,w,\ldots,m-w$, $t=j+w$, put
$$
 D_j=I(c_j;P_t\mid P_j),\quad I_j^{\rm tr}=I(T_t;P_t\mid X_j,V_m),\quad
 J_j=I(X_t;V_m\mid X_j),\quad E_j=I(c_t;V_m\mid X_j,P_t).
$$
By nesting, $\sum J_j=I(X_m;V_m)$ and $E_j\le J_j$. Since $T_j$ is known given $X_j,V_m$ and the correction at $t$ is known given $P_t,V_m$,
$$
\begin{aligned}
 A'_m&=\sum_j H(T_t\mid T_j,V_m)
 \ \ge\sum_j H(T_t\mid X_j,V_m)\\
 &=\sum_j\big(I_j^{\rm tr}+A'_t-A'_j+D_j-E_j\big).
\end{aligned} \tag{8}
$$
Indeed $H(c_t\mid X_j,P_t)=A'_t-H(c_j\mid P_t)=A'_t-A'_j+D_j$. Hence $\sum(D_j+I_j^{\rm tr}+J_j)\le2I(X_m;V_m)=o(m)$. This pays for conditioning on the **entire** future block.

### 4.3. Rigidity of the finite table

Fix $\delta>0$. Choose $R$ large so the expected largest mass of $2^R$ future $R$-words given the whole past is $<\delta$, and the expected largest single reverse $R$-word mass given all later symbols is $<\delta$. Here is a proof. The negative log probability of the observed block conditional on the infinite past is a sum of shifts of one-step information, square-integrable since $\sum_i p_i(\log_2 p_i)^2$ is bounded on a finite simplex. Averages converge in $L^2$ to $h$: the orthogonal complement of the closed span of $g-g\circ{\rm shift}$ consists of invariants, hence constants by ergodicity, and averages telescope on the differences and are contractions. Reversal has the same entropy rate by equality of block entropies. For $0<\eta<h-1$, the expected top-$2^R$ mass is at most the probability of observed information below $(1+\eta)R$ plus $2^{-\eta R}$. This tends to zero in both directions. The top-mass functional is convex, so coarsening the conditioning preserves the expected upper bounds.

Take fixed $w>2R$. Choose $j$ uniformly on the grid of (8), then condition on $X_j$. Write $B$ for the $w$ added older columns of $P_t$, $z=(c_t-c_j)/q^j\bmod q^w$ using canonical representatives, and $v=V_w$.

* The expected top-$2^R$ mass for $V_R$ is $<\delta$ by the past-and-angle assertion. The expected maximum atom of the nearest $R$ columns of $B$ is $\le\delta+o(1)$. Indeed the reverse estimate applies given $P_j$. Adding $c_j$ changes the laws of $B$ in mean total variation by $o(1)$: their mean divergence from the $P_j$-only laws is the grid average of $D_j$. Merging on the positive-difference set and its complement decreases divergence by convexity; binary divergence in bits is at least $2/\ln 2$ times the squared probability gap by its second derivative.
* The mean conditional information between $(B,z)$ and $v$ tends to zero by $J_j$. There is also a table $K(B,v)$ with values in $\mathbb Z/q^w$ such that the mean information between $Z=z+K(B,v)$ and $B$ given $v$ tends to zero. To see this, **first** subtract $c_j+F_t(P_t^0,V_t)$ from $T_t$, with $P_t^0$ any reference extension of $P_j$, then divide by $q^j$. The difference of corrections is divisible by $q^j$ by (2). It depends after division only on $v$: changing the input beyond $w$ letters changes each log derivative difference by a multiple of $q^{j+w}$ by (6), or by zero for identical past words. This gives $Z$ by a bijection on the possible high digits at fixed $X_j,V_m$. In particular
$$
 I(B;Z\mid X_j,v)\le I(B;V_m\mid X_j,v)+I(B;Z\mid X_j,V_m)\le J_j+I_j^{\rm tr}.
$$

Consider a limiting finite conditional law with both conditional mutual informations zero, at least two possible nearest $R$ past blocks and more than $2^R$ possible $V_R$. Then $(B,z)$ is independent of $v$; for each supported $v$, the distributions of $z$ given $B=b$, translated by $K(b,v)$, coincide over supported $b$. Fix $b$ and choose $b'$ differing in the nearest $R$. Pick a lane with the **shortest** common inner past length $j+r$, $r<R$. Two supported futures agree in the other lane through $R$ but differ in this lane after $s<R$ common letters, by pigeonhole. In the rectangle
$$
 \square=K(b,v)-K(b',v)-K(b,v')+K(b',v')
$$
the reference and constant normalizations cancel. The chosen contribution has valuation $e(j+r+1+s)-ej=e(r+1+s)$ by (6) and exact prefix distances. The other is zero or has valuation at least $e(r+1+R)$. Thus $v_p(\square)=e(r+1+s)<ew$. The two translation identities make the law given $b$ invariant under $\square$. Its generated subgroup lies in $q\mathbb Z/q^w\mathbb Z$ and has **exact** size
$$
 p^{ew-e(r+1+s)}=q^{w-r-1-s}\ge q^{w-2R+1}.
$$
There is no partial $p$-digit loss: the futures have exact valuations in multiples of $e$. Uniformity on each occupied coset forces $H(z\mid B)\ge(w-2R)Q$ in this law.

Except on probability $\le4\delta+o(1)$, both top masses are $\le1/2$ by Markov, giving the required supports. On these closed bounds the entropy conclusion holds up to a vanishing error as the two informations go to zero: there are finitely many tables at fixed $w$, and a violating sequence would converge along a subsequence to a violating law by continuity on the finite simplex. The informations vanish in probability by their mean bounds. Average, using $H(z\mid B,X_j)=A'_t-A'_j+D_j$ at fixed $j$, to obtain
$$
 \liminf_{m\to\infty,\ w\mid m} A'_m/m\ge (1-4\delta)(1-2R/w)Q .
$$
Neighboring entropies differ by at most $Q+2$ (one angle digit and one pair column). Let $w$ grow at fixed $R$, then $\delta$ decrease. This proves (5). The strict condition matters: two identical fair lanes with identical updates have rate one and zero relative angle, also in a stationary lift obtained by averaging shifts.

## 5. Lemma 3 and Theorem 4 — pressure without enumeration

[PROVED — PAPER] **Lemma 3.** For a pair as in Lemma 2 and $a_i(h)=|\phi_{U_i,m}(h)|$, every $b>0$ satisfies
$$
 \limsup_m m^{-1}\mathbb E\log_2\sum_{h\bmod q^m}(a_1(h)a_2(h))^b
 \le (2p_b-Q)_+. \tag{9}
$$

**Proof.** Given $P_m$, (2) and a common unit change of frequency leave just the relative slope $\lambda\in G_m$ with log $c_m$. Write $J(\lambda)$ for the sum. Except for zero, frequencies split disjointly as $q^{m-l}h$, $1\le l\le m$, $q\nmid h\bmod q^l$, using the transforms at level $l$. If $v_p(h)=t<e$, multiplication by $1+qz$ fixes $h$ exactly when $p^{e(l-1)}\mid hz$. Hence
$$
 |\operatorname{Stab}_{G_l}(h)|=p^{\min(t,e(l-1))}\le q/p,\qquad
 |G_lh|\ge q^{l-1}/p^{e-1}=q^l/(q^2/p). \tag{10}
$$
At $l=1$ the stabilizer is trivial. Uniform $\lambda$ reduces uniformly to $G_l$ and visits its orbit uniformly. Averaging the first factor over that orbit and summing the second gives
$$
 \mathbb E_{\rm unif}J\le1+(q^2/p)\sum_{l=1}^m q^{-l} H_b(l)^2.
$$
For the actual conditional law $\rho$ of $\lambda$, Jensen on $J/(\rho |G_m|)$ on its support gives
$\mathbb E_\rho\log_2 J\le\log_2\mathbb E_{\rm unif}J+\log_2|G_m|-H(\rho)$.
The last two terms average to $o(m)$ by (5). Bounding $H_b(l)$ by a constant times $2^{(p_b+\varepsilon)l}$ and sending $\varepsilon$ to zero gives (9). This is control of **mean logarithms**, not of unlogged conditional moments.

[PROVED — PAPER] **Theorem 4.** For every even $k\ge4$,
$$
 p_k>Q-k/2\quad\Longrightarrow\quad p_k\le(2p_{k/2}-Q)_+. \tag{11}
$$
Take the balanced witness of Lemma 1, so $b=k-Q+p_k>k/2$ under the hypothesis. Partition the lanes into pairs. The total ordinary entropy rate is at least $b$ and at most the sum of pair rates; some pair has rate $>1$ and is an ergodic factor. Label it $1,2$. At the actual residual, inversion and Hölder give
$$
 f_m\le\sum_h\prod_i a_i(h)
 \le\left(\sum_h(a_1(h)a_2(h))^{k/2}\right)^{2/k} H_k(m)^{1-2/k}.
$$
Take expected logs, divide by $m$ and apply (4), (9). Subtracting $(1-2/k)p_k$ proves (11).

**Dyadic cut first.** $H_2(m)=q^m2^{-m}$ by distinct residues. Matching $r$ words to their identical copies contributes probability $2^{-rm}$ at a repeated map and balanced target zero. Together with the zero frequency this gives $p_{2r}\ge(Q-r)_+$. If $p_{k/2}=(Q-k/4)_+$, strict excess over $(Q-k/2)_+$ contradicts (11). Thus doubling alone gives $p_L=0$. For $9\le q<16$ one has $L=8$. For integers $q>16$, $4\log_2 q<q$ by equality at 16 and $(1+1/n)^4<2$ for $n\ge16$. Since $L\le4Q$, one gets $L\le q-1$. No shell constants enter this comparison.

**All even orders.** Induct on $r$ in $p_{2r}=(Q-r)_+$. Even $r$ uses the same doubling step. For odd $r=2t+1\ge3$, Cauchy–Schwarz between the already known adjacent even orders gives
$$
 2p_r\le(Q-t)_++(Q-t-1)_+.
$$
If $Q\ge t+1$ the right side minus $Q$ is $Q-r$; otherwise it is nonpositive. Again (11) excludes strict excess. In general, for odd orders $2t+1\ge3$,
$$
 (Q-t-\tfrac12)_+\le p_{2t+1}\le\tfrac12\big((Q-t)_++(Q-t-1)_+\big).
$$
The lower bound is power means from the second moment and the zero character. This pins down the odd rates except possibly the order straddling the kink, $2\lfloor Q\rfloor+1$; interpolation alone does not give equality there. Also $p_1\le Q-1/2$ by Cauchy–Schwarz, with equality for $q\ge5$ since Hölder gives $3p_2\le2p_1+p_4$ and then $p_4=Q-2$. The argument applies to either map class of §2.

## 6. Smoothing with one spare factor

[PROVED — PAPER] Let $B$ be any even order with $p_B=0$; one can use $L$, or the sharper $D=2\lceil Q\rceil$. For $n=3m+i$, $0\le i<3$, $m\ge1$, $q\nmid h$,
$$
 \sup_U |\phi_{U,n}(h)|^B\ \le\ (q/p)(m+1)2^{-m}H_B(m). \tag{12}
$$
Expose $i$ letters and absorb them into the incoming map. Expose two independent fair $m$-words $W,V$, then leave the tail random. Discarding the prefix phases by triangle inequality and using (2), the absolute transform is at most the average of
$|\phi_{Y_V,m}(hd^{2m+i}\lambda)|$, where $\lambda$ is the normalized final slope modulo $q^m$. Given the first letters and $V$, denote its law over $W$ by $\rho$.

For two independent $W$ draws the equality probability of slopes is $\sum\rho^2$. Identical words cost $2^{-m}$. Exactly $a<m$ common inner letters have probability $2^{-a-1}$. Cancel the shared $V'$ factors. By (6), two possible inputs at which slopes agree modulo $q^m$ must agree modulo $q^{m-a-1}$. Thus there is **at most** one such residue of $V(0)$, with probability at most $2^{-(m-a-1)}$. Averaging gives $\mathbb E\sum\rho^2\le(m+1)2^{-m}$. Raise the absolute-transform bound to $B/2$ by Jensen. Conditional Cauchy–Schwarz in $\lambda$ bounds the resulting average by
$\mathbb E[(\sum\rho^2)^{1/2}((q/p)H_B(m))^{1/2}]$
by the multiplicity in (10). Squaring and applying Cauchy–Schwarz proves (12).

**Uniformity.** For fixed $q$ the parameter space of $d,(c_{s,i})$ is compact in the product topology. At fixed $m$, $H_B(m)$ for the enlarged $\mathcal C$ is locally constant in these parameters: only finitely many residue data of (1) and of the maps affect the finite transforms. For each parameter and each $\varepsilon>0$ there is a block $n$ with $H_B(n)<2^{\varepsilon n}$, by the even-order limit. A finite subcover gives finitely many such block choices. At each parameter repeat **its own** block by submultiplicativity and bound the remainder by $q^{\max n}$. Hence $H_B(m)\le C_{q,B,\varepsilon}2^{\varepsilon m}$ uniformly. No uniform convergence rate in Lemma 2 was needed.

By (12), for every $0<\gamma<1/(3B)$ one obtains $|\phi_{U,n}(h)|\le C_\gamma 2^{-\gamma n}$ on the shell, absorbing small $n$. For $k\ge B+1$ the absolute product summed on shell $l$ is bounded by
$$
 C_\gamma 2^{-\gamma l}H_B(l)
$$
using one decaying lane, Hölder on $B$ and trivial bounds on any rest. It is exponentially summable by the preceding uniform estimate. Inversion therefore gives uniform convergence $f_m\to g(\mathbf U,t)$, a nonnegative jointly continuous density, also continuous in the system: the finite functions are locally constant and their integrals over each fixed target ball eventually equal its projected probability. In particular $\int g\,dt=1$, all normalized counts are uniformly bounded, and (3) gives the pointwise identity
$$
 g(Z)=\beta_k^{-1}\sum_{\mathbf s\ {\rm compatible}}g(Z_{\mathbf s}). \tag{13}
$$
This proves smoothing for every $k\ge q$ when $q\ge9$, also at seven by $B=6$. Zero pressure alone was **not** used as a uniform bound on $H_B$.

## 7. Target steering and delayed exchanges

[PROVED — PAPER] Work with positive signs. We prove $g>0$ at every identity root for $k=q\ge7$, and for **all** maps and targets if $k\ge q+1$ and smoothing holds. We need a compatible finite prefix after which two lanes can be planned freely, with a suitable completion in the others.

### 7.1. Getting two free lanes

At a node, the plus count must be congruent to
$$
 j=(k+t)/2
$$
modulo $q$, since $U_i(s_i)\equiv s_i\bmod q$. Thus for $k\ge q-1$ every compatible prefix lifts indefinitely, for all incoming maps. At $k\ge q+1$ simply reserve two arbitrary lanes: the remaining $k-2\ge q-1$ cover every residual sum. This already works at the starting state, including limiting maps.

Now take $k=q\ge7$ at the root. After at least one column, substitution in (1) gives in each lane
$$
 U_i(x)\equiv (1+u h_i)x+u\sigma_i x^2/2\bmod q^2,\qquad
 (h_i,\sigma_i)\longmapsto(h_i+\sigma_i s_i,s_i)\pmod q. \tag{14}
$$
Start with $h_i=\sigma_i=0$. In one update the old quadratic term adds $u\sigma_i s_i$ to the slope, while the new quadratic term after division by $u$ is $us_i/2$ modulo $q^2$. Comparing two columns of the **same actual count**, their next indices differ by $-\sum_i h_i(s_i-\tilde s_i)/2$ modulo $q$, by (3). Thus the two orientations $(o,-o)$ of a split pair with $z=(h_1-h_2)/2$ give next indices $b-oz$ with the same fillers.

At $j=0$ both pure columns and only those are allowed; all other indices are mixed. A mixed opportunity can be reached from any actual root prefix. Indeed $\sum_i U_i(x)$ on a common input starts as $qx$, and just after a mixed column with $r$ pluses its quadratic coefficient is $u(2r-q)/2\bmod q^2$, nonzero since $q\nmid 2r$. Common pure composition, centering and rescaling preserve nonconstancy: a restricted series constant on an infinite subset of the compact disk is constant, by translation to an accumulation point and dominance of the first nonzero positive-degree term nearby. If no mixed opportunity were reachable, every common code would give the same target, a contradiction. This does not bound the waiting time or assume escape from arbitrary limiting maps at $q$.

**Programming a pair.** Use two disjoint pairs, called bank and spare. A parked pair has equal previous signs and is kept equal, preserving $z$ by (14); from opposition, staying opposite also preserves $z$. Any parked other pair plus the remaining singletons can fill every count from zero to their total size: singleton intervals starting at successive even counts overlap or touch. First take a column if necessary and make the working pair equal using a majority sign. When equalizing spare with bank parked, both pairs can simultaneously take the majority sign: for $q\ge7$ its count is at least $(q+1)/2\ge4$. At $j=0$ both take the pure sign. Wait through pure columns when necessary.

From equality one can move $z$ to $z+2\tau$, $\tau=\pm1$, restoring equality, whenever the destination is nonzero:

1. At a mixed opportunity split with first sign $\tau$ times its previous sign, obtaining $z_0=z+\tau$.
2. From signs $(o,-o)$ close with both signs $\tau o$, adding $\tau$. This fails only at the one-minority count $j=\tau o\bmod q$; at zero either pure closure works.
3. If blocked, split again with the same fillers for both new orientations $\tilde o=\pm1$. The value stays $z_0$; the next indices are $b-\tilde o z_0$. If both closures then failed, subtraction would give $-2z_0=2\tau\bmod q$, contrary to the destination. Choose a successful orientation and close.

The step-two cycle minus zero is connected since $q$ is odd; one can leave zero as well. Park the bank at $z=1$ and spare at $z=2$. At a mixed opportunity split the spare. The two next indices differ by four, so cannot both be in $\{-1,0,1\}$ for $q\ge7$. Choose a representative $2\le j\le q-2$. Now split **both** pairs, orienting the bank to reach $z=2$. The spare splits from $z=1$ or $3$, so the next alternatives differ by $2$ or $6$ up to sign, nonzero even at seven. Choose $1\le j\le q-1$.

**Core ball.** Keep $q-2$ lanes including the now opposite bank as core. Fix one column in the two outside lanes so the core must supply $1,\ldots,q-3$ pluses (subtract 0, 1 or 2 from $j$). The core covers that entire one-digit ball. For any target in it, split the bank, preserving $z=2$, and fill the rest. The two next **core** indices differ by four; the forbidden set $\{q-2,q-1,0\}$ cannot contain both. Iterate. Hence one may prescribe the outside tails after their fixed column and **then** solve for the core including its first column. We have not claimed that arbitrary changes preserve a fixed completion.

### 7.2. Programming an arbitrary slope at a common length

For $a\ge1$ set $S=b_+$, $T=b_+\circ b_-$, with fixed points $\xi,\zeta$ obtained by contraction. Write $\ell=S'(\xi)/u$, $\Delta=T'(\zeta)/u^2$. Since $\xi,\zeta\equiv1$ and $b_-(\zeta)\equiv-1\bmod q$,
$$
 \ell\equiv1+u,\qquad \Delta\equiv1-2u,\qquad
 \Delta/\ell^2\equiv1-4u\pmod{q^2}.
$$
Append $T^r S^{n-2r}$ to any incoming $U$ with
$n=n(a)=3a+2q^{a-1}$ and $a\le r<a+q^{a-1}$. The final normalized slope modulo $q^a$ is
$$
 U'(T^r\xi)
 \prod_{i=0}^{r-1}\frac{T'(T^i\xi)}{u^2}
 \ \ell^{n-2r-a}
 \prod_{i=0}^{a-1}\frac{S'(S^i0)}{u}.
$$
Indeed $n-2r\ge a$, $S^i0\equiv\xi$ and $T^i\xi\equiv\zeta\bmod q^a$ for $i\ge a$. Thus the incoming derivative is fixed at this precision and increasing $r$ multiplies the slope by $\Delta/\ell^2$. Its log has valuation $e$ because $p$ is odd, so its order in $G_a$ is $p^{ea-e}=q^{a-1}$, including the trivial case $a=1$. Every slope occurs once. The last $a$ pluses give the same normalized shape $Y_{S^a}$ by (2).

### 7.3. Exhausting the residual while retaining the maps

Choose precision $m\ge1$. Start the clock for the free pair just after the fixed outside column, or immediately when $k\ge q+1$. List digit positions $j_i=0,\ldots,m-1$ in order, each repeated $q-1$ times. For each event tune the two maps at precision $r_i+1$ to slopes $1+u^{r_i},1$ with common final shape, then immediately give them signs $+,-$. With $n_i$ the elapsed time **just before** these signs, require
$$
 U_1-U_2\equiv u^{r_i}x\bmod q^{r_i+1},\qquad n_i+r_i=N+j_i. \tag{15}
$$
The first follows from (2) since the shape reduces to $x\bmod q$. To realize the second, take $r_{\rm last}=m+1$, and write $l_i=n(r_i+1)$ for the tuning lengths. Work backwards by
$$
 r_i=r_{i+1}+1+l_{i+1}+j_i-j_{i+1}.
$$
Then $n_1=l_1$, $n_{i+1}=n_i+1+l_{i+1}$, $N=n_1+r_1-j_1$ work. The $r_i$ strictly decrease and $N-n_{\rm last}=2$. This finite construction needs no practical bound on its length. Pad the free lanes by one letter to exact length $N$ (the last event uses $(+,-)$ at step $n_{\rm last}+1=N-1$), complete the baseline with a core solution, and now keep that core fixed.

At each event optionally interchange the two incoming maps in **planned** order, equivalently exchange the remaining suffixes between the physical lanes. Earlier switches perturb the planned incoming maps at event $i$ by multiples of $q^{r_i+1}$: each switch swaps maps congruent modulo $q^{r_{\rm earlier}}$ and subsequent common planned updates preserve precision. This inductive comparison retains (15), and the terminal maps agree with baseline modulo $q^m$ up to permutation.

Compare schedules differing only by changing switch $i$ from off to on. The two planned arguments $x_+,x_-$ through the end start with opposite prescribed signs regardless of later switches. The change of summed centers measured from the clock origin is
$$
 u^{n_i}\big((U_1-U_2)(x_-)-(U_1-U_2)(x_+)\big)
 \equiv -2u^{N+j_i}\pmod{q^{N+j_i+1}} .
$$
All schedules therefore match the **same** target through $N$ and every earlier level. After subtracting and dividing by $u^N$ in (3) the residual changes by $+2u^{j_i}\bmod q^{j_i+1}$. At digit $j$ switching on successively $0,\ldots,q-1$ of its events advances by the unit $2d^j\bmod q$ in base $q$. Later groups preserve earlier digits. This realizes every residual modulo $q^m$ with the same terminal map precision.

Choose $m$ by joint uniform continuity so agreement of maps and target modulo $q^m$ changes $g$ by less than $1/2$. At the baseline terminal maps some target has $g\ge1$ by integration. Reach its residue by the switches; permutation does not matter. The attained density is positive and (13) propagates positivity back through the actual prefix. Compactness now gives a positive minimum over parameters and identity-root targets at $q\ge7$, and over parameters, **all** maps and targets at every smoothed $k\ge q+1$.

## 8. Geometry and the five lower obstructions

[PROVED — PAPER] For a starting state with $g>0$ put mass
$$
 \pi(P)=\beta_k^{-n}\,g(\mathbf U:P,t_P)/g(\mathbf U,t)
$$
on a compatible depth-$n$ product cylinder, zero otherwise. Here $t_P$ is the iterated residual. Identity (13) gives consistent probabilities supported on the exact fiber by nested congruences. At the roots of §7 the cylinder mass is $\ll\beta_k^{-n}$ uniformly, and $N_n\ll\beta_k^n$ by §6. Every set of positive diameter in the coding metric is contained in a cylinder at its diameter; point masses vanish. Summing the mass bound over any cover yields a positive lower bound on $\mathcal H^{s_k}$. Level covers give the finite upper bound, even at arbitrary states without positivity. Thus every root dimension is $s_k$ and the whole-fiber bounds are uniform.

At $k\ge q+1$ in the smoothed range, every occupied depth-$n$ ball is a copy of its updated fiber scaled by $q^{-n}$. The all-state estimates give measure comparable to $q^{-ns_k}$; for intermediate radii sandwich between consecutive block balls. This proves local Ahlfors regularity. As a separate consequence at the proved root arities, Assouad dimension also equals $s_k$: relative depth-$m$ counts are $\ll\beta_k^m$ inside every occupied ball, and a smaller covering exponent would contradict the whole-fiber lower bound.

**Sharpness.** The following lower tests work already for every odd $q\ge3$.

1. **Coverage.** For $k<q-1$, the residues $2r-k$, $0\le r\le k$, miss a digit (at $q-2$ they miss zero). At $q-1$ they exhaust the residues and (3) lifts. Thus $k_{\rm cov}=q-1$.
2. **Positive dimension.** For any $k\le q-1$ take $y=kx$, $x\in K$. At identical maps the common next sign of this diagonal is possible and its count in $[0,k]$ is unique modulo $q$. Inductively every lane is forced: the fiber is a singleton. At $q$ every node has at least two choices, so equal splitting gives cylinder masses at most $2^{-n}$ and dimension at least $\log_q2$. Thus $k_{\rm pos}=q$.
3. **Expected dimension.** At $q-1$ the same singleton has dimension zero but $s_{q-1}>0$ since $2^{q-1}>q$ (true at three and preserved on increasing $q$). At every smaller eligible arity the same test works: $2^k\ne q$ so nonnegative $s_k$ is positive.
4. **Critical measure.** Those singletons have $\mathcal H^{s_k}=0$ at each eligible $k<q$, violating even the lower bound. They also fail the local lower bound on occupied balls.
5. **Local obstruction at $q$.** From any actual prefix tune the $q$ maps to slopes $(1^{q-1},-(q-1))$ with common shape modulo $q^m$ by §7.2. Here $1^{q-1}$ denotes $q-1$ copies of the slope 1. The last slope is $1\bmod q$; it is not a negative lane. The common-input sum vanishes modulo $q^m$. Append $m$ common pluses and repeat for unbounded $m$. Fix **one target** as the exact sum of the resulting infinite tuple. At each tuned node its residual is zero modulo $q^m$, so every common word of length $m$ is compatible. At each pure subprefix a common continuation exists, forcing the next count to be $0\bmod q$, hence only the two pure choices are possible. All lift. There are exactly $2^m$ occupied relative depth-$m$ balls there. Comparing a local lower bound at the parent with the sum of local upper bounds at the children would require $1\le C(2/\beta_q)^m$, impossible since $\beta_q>2$. In the smoothed range the upper bound already holds at every state, so it is specifically the lower estimate that fails.

This proves the five minima without identifying a whole-fiber estimate with a local one.

## 9. Prime-power checks and the small boundary

[PROVED — PAPER] The analytic and pressure arguments use odd $p$ and arbitrary $e\ge1$. The following are the points where a calculation just over a prime field would not suffice.

| check | exact dependence |
|---|---|
| log and slopes | $v_p(2u)=v_p(4u)=e$; $G_a$ has order $p^{e(a-1)}$ and the step in §7.2 generates it |
| derivative comparison | $e(a+1)+v_p(x-y)$ even if $v_p(x-y)$ is not divisible by $e$ |
| rigidity | after reference subtraction and division, the noncancelled valuation is $e(r+1+s)$; exact subgroup order $q^{w-r-1-s}$ |
| shell stabilizer | $p^{\min(v_p(h),e(l-1))}$; the multiplicity cost is $\le q/p$ and the orbit-average cost is $\le q^2/p$, independent of depth |
| information vs parameters | (5) is law by law, not a uniform finite-block mixing estimate; compact submultiplicativity at an even order supplies the uniform bound separately |
| asymmetry | only the displayed jets are fixed; negative Fourier signs mean conjugation, the switches need one common system, and no reflection or independent choice of branch families across lanes is used |

**Small sizes.** $L$ fails the spare test at all three sizes in §1. At seven the order-six proof works, four is not a difference of two residues in $\{-1,0,1\}$, and $2,6$ are nonzero modulo seven. At three and five, $p_{q-1}=Q-(q-1)/2>0$, so no even zero-rate order at most $q-1$ is available. Also the split-core condition $1\le j\le q-3$ is empty at three, and at five both next indices can be forbidden (e.g. $3,4$ differ by $\pm4$). Neither observation disproves regularity. At both sizes Sections 6–8 give
$$
 k_{\rm cov}=q-1,\quad k_{\rm pos}=q,\qquad
 q\le k_*\le k_{\rm reg}\le k_{\rm loc}\le D+1=q+2,\qquad k_{\rm loc}\ge q+1 .
$$
For $x\in F_k(y)$, $F_k(y)\cap B(x,1)=F_k(y)$, giving $k_{\rm reg}\le k_{\rm loc}$ directly. With open balls the same implication holds up to a factor $2^k$: cover the fiber by at most $2^k$ occupied first-level cylinders and use one open unit ball per cylinder. At $D+1$ the two free lanes need no steering. The exact remaining small-size minima are [OPEN] here.

## 10. Literature and priority

Fan and Liao, [*Rational map $ax+1/x$ on the projective line over $\mathbb Q_p$*, Theorem 3(2)](https://arxiv.org/pdf/1612.01881#page=2), give the two-symbol invariant subsystem and escape outside it in the indicated rational regime. This source establishes the dynamical context, not these ordered additive-fiber conclusions. Section 2 derives the normalization directly.

* **Project-internal:** the five thresholds and their joint transition are the project's question. This proof generalizes the conditional angle argument of [R10-A](../../round10/r10-A/report.md) and the steering ideas of [R7-A](../../round7/r7-A/report.md) and [R8-A](../../round8/r8-A/report.md). No earlier conclusion is needed as a black box.
* **Literature-posed problem:** no attribution of this threshold question to Fan–Liao, and no claim to resolve the original Erdős problem.
* **Independent theorem:** (1) and the all-even pressure formula have standalone statements and proofs beyond the rational specialization. This describes mathematical scope, not historical priority or independent review of this generalization.
* **Transfer:** the two-lane lemma allows dependent stationary symbols, but general transfer to other jets, mixed systems or other local fields is [OPEN]. External priority, absence of equivalent work and publication acceptance are **unverified**.

## 11. Seven-point rigor summary

Each row records (1) status, (2) hypotheses, (3) infinite assertion, (4) proof mechanism, (5) limitation, (6) role in the conclusion and (7) external priority.

| result | 1 status | 2 scope | 3 assertion | 4 evidence | 5 limit | 6 use | 7 priority |
|---|---|---|---|---|---|---|---|
| Lemma 1 | [PROVED — PAPER] | fixed signs, compact updates | stationary ergodic entropy witness | padded paths, maximizing face | no finite extension premise | preserves one residual | unverified |
| Lemma 2 | [PROVED — PAPER] | (1), ergodic pair, $h>1$ | full conditional rate | ledger and exact table subgroup | not uniform mixing | controls relative slope | unverified |
| Lemma 3 | [PROVED — PAPER] | high-entropy pair, $b>0$ | pair log-rate bound | stabilizers and Jensen | not an arithmetic mean bound | removes angular loss | unverified |
| Theorem 4 | [PROVED — PAPER] | all odd prime powers | sharp even rates | balanced witness and induction | odd kink not settled by CS | spare factor for $q\ge7$ | unverified |
| Smoothing | [PROVED — PAPER] | $k\ge D+1$ | continuous bounded density | collision estimate, compact block cover | no optimal decay rate | uniform upper counts | unverified |
| Steering | [PROVED — PAPER] | $q\ge7$ at root; all states above $q$ when smoothed | positivity at every required target | programmable pair and delayed swaps | no all-state lower bound at $q$ | lower mass | unverified |
| Main theorem | [PROVED — PAPER] | (1), $q\ge7$ | five exact minima | cylinder law and five obstructions | no uniformity as $q$ varies claimed | whole vs local separated | unverified |

## 12. Open follow-ups and reproduction

[OPEN] Boundedness of the first even zero-rate moment $H_D(m)$ and summability of its uniform shell increments are not established. When $L>D$, $H_L$ **is** bounded by §6 with a spare factor; the unresolved dyadic endpoint is $L=D$. Other questions are the odd interpolation gap, the remaining minima at $3,5$, and a different formulation for $p=2$ (the sign residues, division by two and principal units cannot be used unchanged).

[EXACT COMPUTATION] Run from the workspace root:

~~~sh
python3 -B theory-exploration/round11/r11-A/verify_r11_a.py
~~~

Observed exit status **0**, final line `[EXACT COMPUTATION] PASS: finite checks only`. The standard-library verifier uses integers and fractions. It checks the cutoff and induction inequalities on odd integers through 4095, group orders and nonprimitive orbits on 14 prime powers, 1,694 derivative/table checks, 562 programmed slopes, finite collisions, controller cases, asymmetric and square-root models, and cyclic information ledgers and two adjacent switches at $q=7,9,11$ (relative $N=109,173,253$). The cyclic examples test identities, not positive entropy rate. The switch samples start after first tuning, using one switch per digit and a final split at $N$; the general schedule and its exhaustive digit choices are proved in §7.3. No large Fourier shell was enumerated.

## Revision history (post-R11-RT-A)

Four non-blocking clarifications: included seven via the separate order-six proof; justified simultaneous pair equalization; specified the single padding letter; and made the closed-ball convention and open-ball comparison explicit.
