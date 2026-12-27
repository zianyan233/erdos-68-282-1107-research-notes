<!--
SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
-->

# R10-A · Task 058 · Pressure at nine by conditional slope entropy

## 1. The external signal comes first

[PROVED — PAPER] Fan–Liao study the $p$-adic rational dynamical system $x\mapsto ax+1/x$ (see §8). This project asks how many summands are needed for the additive fibers of that system.

[PROVED — PAPER] Labels cover the statements, displays, proofs and table rows of their marked blocks. All infinite conclusions below are written arguments, not computer certification, formal verification, or claims of priority. The two tags in this section separate the finite arithmetic from the inference.

[EXACT COMPUTATION] With $A=5$, $u=9/(2A)$, $b_s(x)=ux+s\sqrt{1+u^2x^2}$ (root $1\bmod 9$), let $W=b_+^7$, $U_W=(W-W(0))/u^7$. At **each** depth $m$ independently, start at zero, prepend both signs $m$ times, then apply $W$, center and divide, working modulo $9^{m+7}$ before division. Write $c_m$ for the ordered four-sum histogram modulo $9^m$, formed by four ordinary cyclic convolutions starting at the point mass at zero. The following use $C_m=\sum_z c_m(z)^2$, $E_m=9^m C_m/2^{8m}$, $S_m=E_m-E_{m-1}$, $E_0=1$.

| $m$ | $C_m$ | cumulative $E_m$ | marginal $S_m$ |
|---:|---:|---:|---:|
|1|70|315/128|187/128|
|2|4900|99225/16384|58905/16384|
|3|249328|11360007/1048576|5009607/1048576|
|4|10141480|8317281285/536870912|2500957701/536870912|
|5|349724824|2581362641547/137438953472|452138632587/137438953472|
|6|11058087568|367295069701593/17592186044416|36880651583577/17592186044416|
|7|332353897048|198704798326221939/9007199254740992|10649722639006323/9007199254740992|

[EXACT COMPUTATION] In particular $E=E_7=332353897048\cdot 9^7/2^{56}$ satisfies
$22060664220526986389<10^{18}E<22060664220526986390$.
Thus the value rounds to $22.060664220526986$ at 15 decimal places; the supplied decimal differs in its final digit. With $a_0=257/250$ the integer comparisons are
$$
 a_0^{25}<2,\qquad a_0^{112}<E<a_0^{113},\qquad 2^{111}<E^{25}<2^{112}.
$$
For $1\le m\le7$, $E_m>a_0^m$ and $E_m^{25}>2^m$ (even $E_1$ exceeds both depth-seven thresholds). All comparisons use cross multiplication.

[PROVED — PAPER] Here $E_{2r}(U,m)$ sums the $2r$ powers of the absolute Fourier coefficients of the output law over all characters modulo $9^m$. By orthogonality this is $9^m$ times the ordered $r$-versus-$r$ match probability. The old characters reappear as $9\mid h$, so **at fixed output** $E$ is nondecreasing and $S$ sums only $9\nmid h$, including $3\mid h$ there. No monotonicity of $S$ follows.

[PROVED — PAPER] The recurrent extremum $A_k(m)$ is the maximum normalized ordered count over simultaneous limits of histories of lengths tending to infinity and over targets (definitions below). In the symmetric family the identity $A_{2r}(m)=\max_{U\ {\rm recurrent}} E_{2r}(U,m)$ of [R9-A, Theorem II (7)](../../round9/r9-A/report.md) follows by Fourier Hölder for the upper bound and repeating one past and its simultaneous sign reversal $r$ times each at target zero for the lower bound. A finite past is not itself assumed recurrent. Take a **single** subsequential limit of longer all-plus pasts. At every precision $m\le7$ it agrees with $U_W$ up to unit dilation by the window formula (2) below. Thus $A_8(m)\ge E_m$ up to seven and $A_8(m)\ge E$ thereafter.

[PROVED — PAPER] Therefore $A_8(m)\le1.028^m$ requires **$m\ge113$**, and $A_8(m)<2^{m/25}$ requires **$m\ge112$**, for this parameter and hence for any certificate including it. These are necessary depths, not successes at those depths or universal lower bounds for every other parameter. **Naive single-depth enumeration is dead as a research strategy here.** The obstruction is a prefactor, not a lower exponential rate. Everything below uses varying scales.

## 2. Main results and setup

[PROVED — PAPER] **Result.** For each system in (1) below, at $q=9$, write $Q=\log_2 9$. The worst normalized single-output Fourier moments over the history closure have rates
$$
 p_2=Q-1,\qquad p_4=Q-2,\qquad p_6=Q-3,\qquad p_8=0 .
$$
In particular $\Theta_8=\Theta_9=\Theta_{10}=1$. For the additive-fiber phase transition formulated in this project, the argument gives
$$
 \boxed{k_*=9,\qquad k_{\rm reg}=9,\qquad k_{\rm loc}=10.}
$$
The new step is an entropy balance for a pair of actual lanes under a stationary law, **not necessarily the fair law**. Sections 3–5 prove it and the pressure recursion. Section 6 gives a route at nine that does not use $p_8$, and a separate tenth-moment test. Section 7 supplies the positivity and geometry arguments, including the lower obstructions. The angular result and its application to pressure are the parts most in need of independent checking.

[PROVED — PAPER] **Class and normalization.** We work on $\mathbb Z_3$ with stationary branches, one common system in all lanes,
$$
 b_s(x)=s+ux+\tfrac{s}{2}u^2x^2+\sum_{i\ge3} c_{s,i}u^ix^i,\qquad
 u=9d,\quad d\in\mathbb Z_3^\times,\quad s=\pm1,\quad c_{s,i}\in\mathbb Z_3. \tag{1}
$$
This is the full asymmetric structural class of [R7-A (4)](../../round7/r7-A/report.md) at nine. For the admissible rational case $a=A/9$, $|a|_3=9$, $\sqrt{1-a}\in\mathbb Q_3$, first scale $x=z/\sqrt{1-a}$ in $ax+1/x$, then $z=Cx'$ with $C^2=1-1/a$, $C\equiv1\bmod 9$. The first map in $z$ is $az+(1-a)/z$; to stay bounded requires norm one and then $z^2\equiv1\bmod9$ (outside the unit ball norms grow, inside it the point escapes or is a pole). Solving the inverse quadratic after the second scaling gives the branches of §1 with $d=(2A)^{-1}$. The square-root series is integral by recursion dividing by 2. The second change is a unit isometry and divides the scaled target by $C$; zero stays zero. Geometric statements use the unit-disk normalization, or its corresponding image under the fixed scaling.

[PROVED — PAPER] Words compose outermost first. Divided differences show contraction by exactly $1/9$ per sign. Infinite coding is therefore isometric in the common-prefix metric; use the max product metric. Let $\nu$ be the fair coded law, $[f]=f-f(0)$, $U_W=[W]/u^{|W|}$, and $\mathcal C$ the coefficientwise closure of all $U_W$ including the identity. Write $U:W=[U\circ W]/u^{|W|}$. Members are centered, have linear coefficient in $1+9\mathbb Z_3$ and coefficient of $x^i$ in $9^{i-1}\mathbb Z_3$: substituting one branch into the integral Taylor expansion and dividing by $u$ gives these bounds and preserves the slope reduction. Thus the closure is compact with uniformly vanishing tails and closed under updates. Coefficientwise congruences are preserved under updates by centered differencing.

[PROVED — PAPER] If the last $j$ letters are $P$, the current map $U$ satisfies
$$
 U\equiv U'(0)Y_P\bmod 9^j,\qquad Y_P=[P]/P'(0). \tag{2}
$$
Indeed in an older map evaluated at $P(x)$, all centered terms of order at least two vanish to this precision after division by $u^j$. This is coefficientwise, hence also true on differentiation. $Y_P$ is a unit multiple of $U_P$, so has the same absolute moment sums. Empty words have shape $x$.

[PROVED — PAPER] For signs $\epsilon_i=\pm1$, a tuple $\mathbf U\in\mathcal C^k$ and target $t$, let $N_m$ count ordered $m$-word tuples satisfying $\sum_i\epsilon_i U_i(W_i(0))\equiv t\bmod9^m$. Divide by $\beta_k^m$, where $\beta_k=2^k/9$, to obtain $f_m$. The state after a compatible column $s$ is
$$
 \left((U_i:b_{s_i})_i,\quad (t-\sum_i\epsilon_i U_i(s_i))/u\right). \tag{3}
$$
Thus $m$-step paths have one coherent residual, not a new digit chosen separately at each branch. The usual fibers use all positive signs, $F_{\mathbf U}(t)$ for exact infinite solutions, $F_k(y)$ at the identity root. The expected exponent is $s_k=\log_9\beta_k$. The minima refer respectively to all-target dimension equality, uniform two-sided whole-fiber $\mathcal H^{s_k}$ bounds, and uniform local Ahlfors bounds at $s_k$; as in R7-A, nonnegative expected exponent is required.

[PROVED — PAPER] Put $\phi_{U,m}(h)=\int\exp(2\pi i h U(x)/9^m)\,d\nu(x)$ with residues understood. Set $H_b(m)=\max_{\mathcal C}\sum_h|\phi_{U,m}(h)|^b$ and $p_b=\limsup m^{-1}\log_2 H_b(m)$. These use only the compact class just defined. For even $k$, $H_k(m)$ is **exactly** the maximum of $f_m$ with $k/2$ positive and $k/2$ negative lanes: Hölder bounds any signed count and equality holds with identical maps at zero. Consequently it is submultiplicative by (3), and its rate is a limit equal to the infimum of the block rates (divide a long length by any fixed block length). The same holds for the maximum $B_k(m)$ of all-positive counts $f_m$ on $\mathcal C^k$. For the recurrent simultaneous closure $\mathcal R_k$ (limits of tuples of actual histories of common length tending to infinity) restrict this last maximum to obtain $A_k(m)$, again submultiplicative by update invariance. Each normalized maximum is at least one by averaging the target; $\Theta_k=\lim A_k(m)^{1/m}$. No reflected identification is needed in the asymmetric case.

## 3. From hypothetical excess to a stationary process

[PROVED — PAPER] **Lemma 1 (entropy witness).** Fix one sign pattern. Let $M_n$ be its maximum $N_n$ over $\mathcal C^k$ and targets, and $b=\lim n^{-1}\log_2 M_n$. There exists a two-sided stationary ergodic law on states $Z_i=(\mathbf U_i,t_i)$ and columns $D_{i+1}$ obeying (3) such that, with $H$ denoting Shannon entropy in bits,
$$
 H(D_1,\ldots,D_m\mid Z_0)\ \ge mb,\qquad
 \mathbb E\log_2 f_m(Z_0)\ \ge m(b-\log_2\beta_k) \quad(m\ge1). \tag{4}
$$
In particular the ordinary column entropy rate is at least $b$.

[PROVED — PAPER] **Proof.** At a maximizing initial state distribute probability uniformly over length $n$ paths. Include all their successive states; pad outside this interval arbitrarily in the compact product. Average the shifted laws over the $n$ starting positions. A subsequential limit is stationary and legal: fixed finite windows see padding with vanishing probability and the local constraint is closed. This does not require every finite match to extend at low arity. Compactness here and below follows by diagonal extraction on the countably many finite clopen partitions and consistency of the limiting probabilities.

[PROVED — PAPER] At a start $i\le n-m$, conditioning the next $m$ columns on the state gives at least the entropy conditioned on the entire preceding word, since the initial state was fixed. Summed over starts these latter entropies count each one-step chain term $m$ times except at the ends, costing $O(km^2)$. Conditional entropy is concave under mixtures, and for a finite alphabet conditioned on a compact profinite state it is upper semicontinuous: it is the infimum over increasingly fine clopen state partitions. Indeed conditional probabilities on such partitions converge in $L^2$ to the full conditional probabilities by orthogonal projection onto increasing subspaces with dense union in the limiting space; bounded continuous entropy then converges in mean. This proves the first inequality in the limit for each fixed $m$, simultaneously along the same subsequence. The support bound by $N_m(Z_0)$ gives the second.

[PROVED — PAPER] To select an ergodic law, the functional $\inf_m H(D_1^m\mid Z_0)/m$ on invariant legal laws (superscripts denote blocks here) is a limit by subadditivity, using determinism of the next state given state and column. It is upper semicontinuous and affine: the entropy of a two-law mixture differs from the weighted conditional entropies by at most one bit, by revealing the mixture label. Its maximum is $b$ by the support bound. The maximizing set is a compact face. Successively maximize probabilities of a countable list of cylinders determining the law, within the previous face. The intersection is a singleton extreme invariant law. A nontrivial invariant event would split it into two distinct invariant laws, so it is ergodic. This proves (4).

## 4. The angular entropy theorem

[PROVED — PAPER] **Lemma 2 (two-lane rigidity).** Take any two lanes in any stationary ergodic two-sided path of normalized maps with their sign updates. The pair-column process $D$ need not be independent, Markov, or fair. Write $P_j$ for its last $j$ columns through time 0, $V_j$ for its first $j$ future columns, and
$$
 c=\log\big(U_1'(0)/U_2'(0)\big),\qquad c_j=c\bmod9^j,\qquad X_j=(P_j,c_j).
$$
Here $\log$ of a principal unit is the 3-adic logarithm. If the ordinary pair entropy rate $h$ is **strictly greater than one bit**, then
$$
                 A'_m:=H(c_m\mid P_m)=mQ-o(m). \tag{5}
$$
The maximal possible entropy is $(m-1)Q$. This is a rate statement, not uniformity in variation distance, not independence of all lanes, and not mixing under an arbitrary finite match.

### 4.1. Analytic input and the transported angle

[PROVED — PAPER] On $1+9\mathbb Z_3$ the log series converges, converts products to sums by the formal identity, and preserves distance to 1 in valuation since all later terms have strictly higher valuation. Hence it identifies the finite principal-unit group modulo $9^j$ with $9\mathbb Z_3/9^j\mathbb Z_3$ by injectivity and counting.

[PROVED — PAPER] If two words of equal length differ just before a common inner suffix of length $a$, then the ratio $R$ of their normalized derivatives satisfies
$$
 v_3\big(\log R(x)-\log R(y)\big)=2(a+1)+v_3(x-y)\quad (x\ne y). \tag{6}
$$
This also holds with arbitrary older normalized outputs on the two words. Indeed cancel the common suffix derivative. At the differing signs $b_s'/u=1+sux\bmod81$ coefficientwise. Each older derivative evaluated on the branch is constant modulo 81, since its nonconstant coefficients are divisible by 9 and the branch varies by a multiple of 9. After division by its value at zero the ratio before suffix substitution is $1\pm2ux\bmod81$. The inverse series used here has unit constant term and all nonconstant coefficients divisible by 9. Factoring the difference at two inputs gives valuation $2+v_3(x-y)$ before the suffix, which adds $2a$. Constant normalizations cancel on taking log differences.

[PROVED — PAPER] Put $B_i=U_i/U_i'(0)$ and
$$
 T_m=c+\log B_1'(V_{m,1}(0))-\log B_2'(V_{m,2}(0))\pmod {9^m}.
$$
Here $V_{m,i}$ is the word in lane $i$. By the derivative chain rule, the new angle at time $m$ equals $T_m$ plus the log ratio of the two word derivatives, a known function of $V_m$. More explicitly, on adjoining a column $(s_1,s_2)$ the angle increases by $\log Y_{P_{J,1}}'(s_1)-\log Y_{P_{J,2}}'(s_2)\bmod9^J$, since $b'_s(0)=u$. This increment at precision $J$ uses only the $J$ previous columns and the new one. By stationarity,
$$
 H(T_m\mid V_m)=A'_m,\quad T_m\bmod 9^j=T_j\ (j\le m),\quad
 T_j=c_j+F_j(P_j,V_j)\pmod {9^j}. \tag{7}
$$
In $F_j$ replace $B_i$ by $Y_{P_{j,i}}$ using (2). Thus the correction in (7) involves no hidden angle. At level zero all variables are trivial.

### 4.2. The entropy budget

[PROVED — PAPER] The past plus angle cannot anticipate a positive rate of future pair symbols. In fact with $\mathcal P$ the whole pair past, for every fixed $J$,
$$
 H(V_m\mid\mathcal P,c_J)=mH(V_1\mid\mathcal P,c_J)\ge mh-JQ .
$$
Given the past and traversed columns, knowing the original angle modulo $9^J$ is equivalent to knowing the current one, by the invertible additive update (7). This proves the equality by the chain rule and stationarity. Without the angle the left side is $mh$, since conditional entropies given longer pasts decrease to the entropy rate by the chain rule. Let $m$ grow at fixed $J$ to get equality with $mh$ for every $m$. Passing through the increasing angle precisions shows the conditional future law given past and angle equals that given past alone (equality in conditional entropy, or strict concavity). In particular
$$
                 I(X_m;V_m)\le H(V_m)-mh=o(m). \tag{8}
$$

[PROVED — PAPER] Fix a block length $L$ and first take $m$ a multiple of $L$. Sum over $j=0,L,\ldots,m-L$, with $t=j+L$. Define
$$
 \begin{aligned}
 D_j&=I(c_j;P_t\mid P_j),&
 G_j&=I(T_t;P_t\mid X_j,V_m),&
 J_j&=I(X_t;V_m\mid X_j).
 \end{aligned}
$$
These are conditional mutual informations, all nonnegative by concavity. Since $X_j$ are nested, $\sum J_j=I(X_m;V_m)$. The key cancellation is
$$
 \begin{aligned}
 A'_m
 &=\sum H(T_t\mid T_j,V_m)\\
 &\ge\sum H(T_t\mid X_j,V_m)\\
 &=\sum\big[G_j+H(c_t\mid X_j,P_t,V_m)\big]\\
 &= A'_m+\sum\big[G_j+D_j-I(c_t;V_m\mid X_j,P_t)\big].
 \end{aligned} \tag{9}
$$
Indeed the translation in (7) is fixed given $P_t,V_m$ and $H(c_t\mid X_j,P_t)=A'_t-A'_j+D_j$. The last information loss is at most $J_j$. Thus $\sum(D_j+G_j+J_j)=o(m)$ for fixed $L$. The conditioning on the **entire** $V_m$ has been paid for, not discarded.

### 4.3. Why a block with small losses has almost full angular entropy

[PROVED — PAPER] We give the details because position-dependent concentration on sparse digits would otherwise remain possible. Given $\delta>0$, choose a fixed $R$ large enough for both of the following expected masses to be $<\delta$:

* the largest mass of any $2^R$ future pair words of length $R$ given the infinite past (also given past and angle);
* the largest mass of a single preceding length-$R$ pair word given the infinite later signs, in reversed time.

[PROVED — PAPER] To see this directly, the negative base-two log of the conditional probability of the observed $R$-word given the infinite past is the sum of $R$ translates of the one-step information. Its mean per step is $h$ and the average converges to $h$ in probability. Indeed the one-step information is square integrable since $\sum p_i(\log_2 p_i)^2$ is bounded on a finite simplex. On $L^2$ the closure of differences $g-g\circ{\rm shift}$ has orthogonal complement the invariant functions, constants by ergodicity. Averages of differences telescope and averaging is a contraction, proving the convergence. The reversed process has the same entropy rate by equality of block entropies. Only ergodicity of the pair symbols is needed here and nowhere else in this lemma is ergodicity used. Outside an event of probability tending to zero, the observed conditional probability is at most $2^{-(1+\eta)R}$ for $0<\eta<h-1$. The maximal $2^R$-set therefore has expected mass at most that exceptional probability plus $2^{-\eta R}$. This proves both assertions. The maximum mass on a given number of atoms is convex in the law, so coarser conditioning preserves the upper bounds in expectation.

[PROVED — PAPER] Now fix $L>2R$ and choose a block start $j$ uniformly from the grid in (9), then sample $X_j$. Let $B$ be the added $L$ older columns of $P_t$, $z=(c_t-c_j)/9^j$ in $\mathbb Z/9^L$ using canonical representatives, and $v=V_L$. For the conditional law given $X_j$:

1. The expected maximal $2^R$-set mass of $V_R$ is $<\delta$ by the first assertion.
2. The expected maximal atom of the **nearest** $R$ columns of $B$ is $\le\delta+o(1)$. Given $P_j$ alone this follows by the reverse assertion. Adding $c_j$ changes the averaged law in mean total variation by $o(1)$ since the averaged $D_j$ tends to zero. More explicitly, the average divergence of the conditional $B$ law from its $P_j$-only law is $D_j$; merging atoms where the first probability exceeds the second and the complementary atoms bounds it below by binary divergence at the total variation gap, by the log-sum inequality. Binary divergence at any fixed positive gap has positive infimum by strict convexity (or its second derivative). This proves the claim.
3. The conditional information between $(B,z)$ and $v$ tends to zero on average by $J_j$. There is also a table $K(B,v)\in\mathbb Z/9^L$ depending on the fixed $P_j$ such that the conditional information between $z+K(B,v)$ and $B$ **given $v$** tends to zero on average.

[PROVED — PAPER] For the last assertion subtract from $T_t$ the fixed low representative $c_j$ and $F_t(P_t^0,V_t)$ for a reference extension $P_t^0$ of $P_j$, and divide by $9^j$. The difference of corrections is divisible by $9^j$ by (2). After division it depends only on $V_L$: changing inputs by $9^L$ changes each difference by a multiple of $9^{j+L}$ by (6), with identical words giving zero difference. This gives exactly $z+K(B,v)$, a bijective change on the possible translated high digits with $X_j,V_m$ fixed. Writing $Z=z+K(B,v)$, the precise information comparison is
$$
 I(B;Z\mid X_j,v)
 \le I(B;V_m\mid X_j,v)+I(B;Z\mid X_j,V_m)
 \le J_j+G_j.
$$
In particular no independence of $(B,z)$ and the future has been imposed at individual finite scales.

[PROVED — PAPER] **Finite-table rigidity.** For fixed $L,R$ there are finitely many such tables. Suppose a limiting conditional law has both informations in item 3 zero, the nearest $R$ columns of $B$ not constant, and more than $2^R$ possibilities for $V_R$. Then
$$
                            H(z\mid B)\ge (L-2R)Q. \tag{10}
$$
Indeed $(B,z)$ is independent of $v$. If $\rho_b$ is the law of $z$ at $B=b$, then for each supported $v$, the translates $\rho_b+K(b,v)$ coincide over supported $b$ (notation for translating a law). For each supported $b$ choose a supported $b'$ differing in the nearest $R$ columns. Choose $i$ among the lanes having the **shortest** common inner length between $b,b'$. In this lane the two pasts have common inner length $j+r$ with $r<R$. Choose two supported futures $v,v'$ with **the same other lane through $R$** and lane $i$ differing within $R$, possible by cardinality. The other lane need not agree through $L$. If the chosen futures in lane $i$ have common length $s<R$, the rectangle
$$
 K(b,v)-K(b',v)-K(b,v')+K(b',v')
$$
has valuation exactly $2(r+1+s)$ by (6): the other contribution has valuation at least $2(r+1+R)$ or is zero. Here $r+1+s\le2R-1<L$. The law $\rho_b$ is invariant under this rectangle by the two translation identities. Its generated additive subgroup has size at least $9^{L-2R}$ (indeed its order is $9^{L-(r+1+s)}\ge 9^{L-2R+1}>9^{L-2R}$ and it lies in $9\mathbb Z/9^L\mathbb Z$ since $r+1+s\ge1$), so invariance forces uniformity on each occupied coset, proving (10).

[PROVED — PAPER] To make the limiting argument precise, apart from probability $\le4\delta+o(1)$ both maximal masses in items 1–2 are $\le1/2$ by Markov's inequality. On these closed constraints, if both informations tend to zero then (10) holds up to $o(1)$ uniformly: otherwise extract a fixed table and a convergent subsequence of its finite probability vectors; entropy is continuous even at zero atoms. By (8)–(9) and Markov the informations do tend to zero in probability. Averaging and using $H(z\mid B,X_j)=A'_t-A'_j+D_j$ (averaged for fixed $j$) gives
$$
 \liminf_{m\to\infty,\ L\mid m}\frac{A'_m}{m}
 \ \ge\ (1-4\delta)(1-2R/L)Q.
$$
Neighboring $A'_m$ differ by at most $Q+2$ since one angle digit and one pair column are added. First let $L$ grow with $R$ fixed, then let $\delta$ decrease to zero. This proves (5). The direction of the conditioning in (9) and the shortest-suffix choice in (10) are essential.

## 5. Global self-improvement and the negative test

[PROVED — PAPER] **Lemma 3 (cost of a high-entropy edge).** For a pair as in Lemma 2 write $a_i(h)=|\phi_{U_i,m}(h)|$. For every $b>0$,
$$
 \limsup_m m^{-1}\mathbb E\log_2\sum_{h\bmod9^m}(a_1(h)a_2(h))^b
 \ \le\ \max(0,2p_b-Q). \tag{11}
$$
Given $P_m$, formula (2) and a common change of frequency leave only the relative unit $\lambda=\exp(c_m)$ (inverse of log on the finite group). Write $J(\lambda)$ for the sum. For uniform $\lambda$ on $G_m=(1+9\mathbb Z_3)\bmod9^m$, the orbit of a depth-$l$ shell frequency has size at least $9^l/27$: multiplication on that shell modulo $9^l$ has stabilizer at most three in $G_l$, and reduction is uniform. Hence
$$
 \mathbb E_{\rm unif}J\le 1+27\sum_{l=1}^m 9^{-l}H_b(l)^2.
$$
For the true conditional law $\rho$, Jensen applied to $J/(\rho |G_m|)$ on its support gives
$\mathbb E_\rho\log_2 J\le\log_2\mathbb E_{\rm unif}J+\log_2 |G_m|-H(\rho)$.
The mean cost of the last two terms is $o(m)$ by (5). Taking upper rates proves (11); this controls **mean logarithms**, not arithmetic means under the true law.

[PROVED — PAPER] **Theorem 4 (pressure recursion).** For even $k\ge4$,
$$
 p_k>Q-k/2\quad\Longrightarrow\quad p_k\le\max(0,2p_{k/2}-Q). \tag{12}
$$
Use Lemma 1 for the balanced signs with $b=k-Q+p_k$. Under the hypothesis $b>k/2$. Partition the columns into $k/2$ pairs. Subadditivity of entropy across groups implies at least one pair has entropy rate $>1$. Use this pair, say $1,2$, in Fourier inversion at the **actual** residual. Hölder gives
$$
 f_m\le\sum_h\prod_i a_i(h)\le
 \left(\sum_h(a_1(h)a_2(h))^{k/2}\right)^{2/k} H_k(m)^{1-2/k}.
$$
Take mean logarithms, divide by $m$, use (4) and (11) and subtract $(1-2/k)p_k$. This proves (12) without any fixed-resolution rate extrapolation.

[PROVED — PAPER] The diagonal gives $p_{2r}\ge\max(0,Q-r)$ by taking identical words in each matching pair; $p_2=Q-1$ exactly by distinct residues. At four, if $p_4>Q-2$ then (12) gives $p_4\le Q-2$. At six, Cauchy–Schwarz gives $p_3\le(p_2+p_4)/2=Q-3/2$, so a strict excess again contradicts (12). At eight, $2p_4-Q=Q-4<0$, so even an arbitrarily small positive rate contradicts (12). This proves all four rates stated in §2. Every $A_8$ is bounded by $H_8$; the opposite rate bound needs only Haar averaging. This establishes $\Theta_8=1$ **without asserting bounded $H_8$ or decay of $S_8$**.

[PROVED — PAPER] **Two-sided test.** The argument assumed a persistent excess and supplied a stationary witness for it. Low-entropy pairings alone cannot supply the required total entropy; even one pair above the threshold forces (11). This excludes non-diagonal as well as diagonal positive-pressure sources at eight, with no periodicity restriction and no parameter exception in (1). At four and six positive pressure really occurs, exactly at the matching diagonal rate. The strict entropy threshold cannot be dropped from Lemma 2: two identical fair sign lanes with identical maps have pair rate one and constant relative slope (a stationary version follows by averaging shifts of their common path). The argument neither classifies zero-rate extremizers nor promotes a finite peak into a root Hausdorff lower bound.

## 6. Individual parameters: a signed-shell route at nine and a single fiber at ten

### 6.1. One-factor cancellation from six

[PROVED — PAPER] For $n=3m+i$, $0\le i<3$, and $9\nmid h$,
$$
 \sup_{U\in\mathcal C}|\phi_{U,n}(h)|^6\le 3(m+1)2^{-m}H_6(m)\qquad(m\ge1). \tag{13}
$$
Here is the two-block argument of R9-A (13) specialized to the rate just proved. Expose $i$ letters, then independent fair words $L,V$ of length $m$ in one lane. Absorb the first letters into the incoming map. After taking absolute values of the prefix phases, the suffix transform is evaluated on shape $Y_V$ at frequency $hd^{2m+i}$ times the final normalized slope $c_*$ by (2). Conditional on $V$ and the first letters let $\rho$ be the law of that slope modulo $9^m$. For two hidden $L$ draws with exactly $a<m$ common inner letters, probability $2^{-a-1}$, slope equality requires one residue of $V(0)$ modulo $9^{m-a-1}$ by (6), since the $V'$ factors cancel. This costs at most $2^{-(m-a-1)}$ when averaging $V$; equal words cost $2^{-m}$. Thus $\mathbb E\sum\rho^2\le(m+1)2^{-m}$. Apply Jensen to the third power, then Cauchy–Schwarz to the conditional slope sum of cubed absolute transforms and to the remaining average. The frequency multiplicity under unit multiplication is at most three. This proves (13). In particular for any
$$
        0<\gamma<(1-p_6)/18=(4-Q)/18
$$
there is a finite system-dependent constant with $|\phi_{U,n}(h)|\le C_\gamma 2^{-\gamma n}$ throughout the shell. The cancellation is inside the single-variable transform, before absolute values across lanes.

### 6.2. Direct dimension route without the eighth-moment rate

[PROVED — PAPER] **Theorem 5.** Using just $p_4=Q-2,\ p_6=Q-3$ and Lemmas 1–3, $B_9(m)=2^{o(m)}$. In particular the all-target upper dimension bound at nine does not require the worst eighth moment. Apply Lemma 1 at nine, with $b=9-Q+p$ where $p$ is the nonnegative count rate. For **any** pair with ordinary entropy rate $h$, condition first on the initial state and then on its two words. The remaining seven have at most $2^{7m}9^{-m}H_6(m)$ completions by inversion, leaving one factor bounded by one. Consequently
$$
 9-Q+p\le h+7-Q+p_6,\qquad h\ge2-p_6+p>1 .
$$
This uses the one residual of the actual nine-variable equation. In particular **every** pair among the first eight satisfies (11).

[PROVED — PAPER] With $a_i$ at depth $m$, define $J_{ij}=\sum_h(a_i a_j)^4$. On each shell of depth $l$, the signed Fourier contribution to the target density is
$$
 \sum_{9\nmid h\bmod 9^l}e^{-2\pi iht/9^l}\prod_{i=1}^9\phi_{U_i,l}(h)
$$
(where the sum ranges over residues not divisible by nine). Its absolute value is at most $C_\gamma 2^{-\gamma l}$ times the average over the 28 pairs in the first eight of their fourth-power pair sums on this shell, by AM–GM. Each factor appears in seven pairs. Writing $S_{ij}(l)$ for the pair sum on the depth-$l$ shell, disjointness gives $\sum_{l=1}^m S_{ij}(l)\le J_{ij}$, and $2^{-\gamma l}<1$ on every such shell. Thus $f_m\le 1+C_\gamma\sum_{i<j\le8}J_{ij}$. Each $J_{ij}\ge1$ and $\mathbb E\log_2 J_{ij}=o(m)$ by (11) at four. The logarithm of the displayed upper bound costs at most a constant plus the sum of these logs. Now (4) forces $p=0$. Even the trivial ninth bound suffices after this pair test; no cancellation of the displayed target phase is presumed. The carry condition was used to force all pairs above one bit. With the lower argument in §7 this gives the individual dimension conclusion.

### 6.3. Uniform smoothing, and what the zero fiber tests

[PROVED — PAPER] The stronger, uniform route now uses $p_8=0$. At nine or more the absolute product on the depth-$l$ shell sums to at most
$$
 C_\gamma 2^{-\gamma l}H_8(l)
$$
by (13) on one lane, Hölder on eight, and trivial bounds on any extras. This is exponentially summable. In particular $S_{10}(U,l)\le C_\gamma^2 2^{-2\gamma l}H_8(l)$, using two spare factors, independently of any claim of regularity at nine. Fourier inversion gives uniform convergence of $f_m$ to a jointly continuous, nonnegative density $g(\mathbf U,t)$, bounded above uniformly at each fixed arity: each finite function is locally constant and its integral over any fixed target ball agrees with the sum probability there once the precision is sufficient. In particular $B_9,B_{10}$ are bounded and $\Theta_9=\Theta_{10}=1$. The earlier condition $\Theta_8<2^{1/25}$ of R9-A is **only sufficient** in that argument, not a necessity test. Failure of that test would not by itself refute any proposed minimum. Here we prove the stronger rate conclusion directly.

[PROVED — PAPER] For the symmetric family $(-W)(x)=-W(-x)$, so the normalized descendant count at relative depth $m$ inside $(W^5,(-W)^5)$ (repeated lanes) in $F_{10}(0)$ equals $E_{10}(U_W,m)$: the centers cancel, and the last five laws are reflections of the first five. The tenth-shell estimate bounds all these counts uniformly. Conversely, local regularity of this one fiber would bound them by partition into occupied subballs; all compatible words at ten lift. By Hölder this single-output test gives the upper counts at every actual tuple, and §7 gives their lower bounds. This proves the single-fiber equivalence of [R8-RT-A, M1](../../round8/r8-redteam/report_A.md) here, and answers its moment test without needing a critical-measure assumption at nine. There is no analogous reflection claim for asymmetric branches.

## 7. From counts to actual fibers: positivity, geometry and obstructions

[PROVED — PAPER] We include the finite steering argument from [R7-A §§3–4](../../round7/r7-A/report.md) and [R8-A §4](../../round8/r8-A/report.md) in the notation needed here. The uniform density from §6 avoids any trimming for the main proof. Only the alternative dimension argument in §7.3 uses a restriction. Only all-positive sums are used in this section.

### 7.1. A programmable pair and a free pair

[PROVED — PAPER] We prove $g>0$ at every root target for $k=9$, and for every tuple in $\mathcal C^{10}$ and every target at ten. For $j=(k+t)/2\bmod9$ a column must have plus count $r\equiv j\bmod9$, by (3). Hence every compatible word lifts when $k\ge8$. After at least one column,
$$
 U_i(x)\equiv(1+uh_i)x+u\sigma_i x^2/2\bmod81,\quad
 h_i\longmapsto h_i+\sigma_i s_i,\quad \sigma_i\longmapsto s_i
$$
with $\sigma_i$ the last sign and $h_i$ taken modulo 9, by substitution starting at $x$ and passage to the closure. If two columns have the same actual plus count, their next indices differ by $-\sum h_i(s_i-\tilde s_i)/2$. In particular changing the orientation of a split pair changes that index by $\pm(h_i-h_j)$, using $i,j$ now as lane subscripts.

[PROVED — PAPER] At nine call $j=0$ pure (only two common-sign columns), and the other indices mixed. Starting at the root one can reach a mixed opportunity, and can do so again after any mixed column. Indeed the sum of the maps as a function of a **common** argument is nonconstant: initially $9x$, and after a mixed column its quadratic coefficient is $u(2r-9)/2\bmod81$, nonzero. Common pure composition, centering and scaling preserve nonconstancy: a nonconstant restricted series cannot be constant on an infinite compact set with an accumulation point, by translating to that point and using dominance of its first nonzero positive-degree term sufficiently nearby. If no mixed opportunity were reachable, all common tails would solve the same equation, contradicting this fact. This is not a uniform escape assertion for arbitrary limiting states at nine. At ten one may take an initial compatible column and thereafter can always split a chosen pair or prescribe either equal sign for it: the available total counts in the three cases include $1,\ldots,9$, $0,\ldots,8$ and $2,\ldots,10$, respectively.

[PROVED — PAPER] Park a pair with previous signs equal, recording $z=(h_i-h_j)/2\bmod9$. Keeping it equal preserves $z$, as does keeping an opposite pair opposite. Other parked equal pairs and at least one singleton as fillers realize all remaining counts from zero to their size (intervals of singleton counts starting at consecutive even numbers). At nine the working pair can first be made equal by taking the majority sign and one can wait through pure opportunities with parked pairs equal. From equal previous signs, change $z$ to $z+2\tau$, $\tau=\pm1$, whenever the destination is nonzero:

* Split with first sign $\tau$ times its previous sign, obtaining $z_0=z+\tau$.
* With previous signs $(o,-o)$, close equally at $\tau o$ to add $\tau$. At nine this can fail only at a one-minority count $j=\tau o\bmod9$.
* If blocked, split again. The two new orientations $\tilde o\in\{-1,1\}$ keep $z_0$ and give next indices $b-\tilde o z_0$ with the same fillers. If both subsequent closures were blocked then $-2z_0=2\tau\bmod9$, contrary to the destination choice. Close successfully and return to a mixed opportunity if needed.

[PROVED — PAPER] The step-two cycle with zero removed is connected and one can leave zero. Thus park a bank pair at $z=1$ and a spare at $z=2$. Split the spare: the two next indices have circular separation four, so one has distance at least two from zero. In that column both pairs can be split (use the representative between 2 and 7); move the bank to $z=2$. The spare, now splitting from $z=1$ or 3, gives next indices at circular separation at least two, so select one with representative $1\le j\le8$. The bank now has opposite signs and difference four.

[PROVED — PAPER] Keep seven lanes including the bank as the core. Fix a single column of the outside lanes so the core must supply between one and six pluses, possible with two or three outside lanes. The core covers the **entire** corresponding one-digit ball. For any target in that ball split the bank and fill the rest; the two orientations separate the next core indices by four and the forbidden residues $7,8,0$ cannot contain both. Repeat. Therefore after the fixed outside column two outside lanes can be planned arbitrarily, then a core solution chosen, including its first column. This does not assert that changing the outside lanes while keeping the core fixed normally preserves the target. The next construction controls exactly that change.

### 7.2. Reaching every residual digit with the same finite output data

[PROVED — PAPER] First, from any incoming map one can prescribe the slope modulo $9^a$ with final $a$ letters all plus at a common length $3a+2\cdot9^{a-1}$. Write $S=b_+$, $T=b_+\circ b_-$, with fixed points $\xi,\zeta$, and $L=S'(\xi)/u,\ D=T'(\zeta)/u^2$. Contraction gives the fixed points by iteration. Then
$L\equiv1+u,\ D\equiv1-2u,\ D/L^2\equiv1-4u\bmod81$.
Append $T^rS^{n-2r}$ at the stated length $n$, $a\le r<a+9^{a-1}$. Modulo $9^a$ the normalized slope is
$$
 U'(T^r\xi)
 \prod_{i=0}^{r-1}\frac{T'(T^i\xi)}{u^2}
 \ L^{n-2r-a}\prod_{i=0}^{a-1}\frac{S'(S^i0)}{u}.
$$
Indeed $S^i0\equiv\xi$ and $T^i\xi\equiv\zeta$ at that precision for $i\ge a$. Consecutive slopes have ratio $D/L^2$, of order $9^{a-1}$ since its logarithm has valuation two. This visits every principal unit once. All final shapes agree by (2).

[PROVED — PAPER] Fix a desired precision $m\ge1$. Measure time from just after the fixed outside column. Use an ordered list $j_i=0,\ldots,m-1$, each value repeated eight times. At time $n_i$ require for the two planned lanes
$$
 U_1-U_2\equiv u^{r_i}x\bmod 9^{r_i+1},\qquad n_i+r_i=N+j_i. \tag{14}
$$
Tune their slopes to $1+u^{r_i}$ and 1 with the same end window at precision $r_i+1$, length $L_i=3(r_i+1)+2\cdot9^{r_i}$. The common shape reduces to $x\bmod9$. Immediately after tuning use $+,-$. Set $r_{\rm last}=m+1$, and backwards $r_i=r_{i+1}+1+L_{i+1}+j_i-j_{i+1}$. Then $n_1=L_1$, $n_{i+1}=n_i+1+L_{i+1}$, $N=n_1+r_1-j_1$ give (14) with strictly decreasing $r_i$ and all splits before or at $N$. Pad freely and choose a baseline core completion as above. Hold the core fixed from now on.

[PROVED — PAPER] At each event optionally exchange the incoming maps between the two planned suffixes, equivalently exchange the whole remaining suffixes in physical coordinates. In planned order, any earlier exchanges perturb incoming maps at event $i$ by multiples of $9^{r_i+1}$, since congruences persist under updates and all earlier exponents are larger. Thus (14) still holds there. Toggle just this event with all other switches fixed. The two subsequent arguments begin with opposite prescribed signs, regardless of later switches. The final sum center changes by
$$
                     -2u^{N+j_i}\pmod {9^{N+j_i+1}}
$$
by evaluating the difference of the two maps at those arguments and restoring $u^{n_i}$. Thus all schedules match through $N$, and the final maps in planned order agree modulo $9^m$. Dividing by $u^N$ in the residual update, eight switches give all nine possibilities for the current digit (step 2 is a unit in base $u$); later groups leave it fixed. This proves exhaustion of the residual modulo $9^m$.

[PROVED — PAPER] The density $g$ from §6 is uniformly continuous in the compact map and target variables. Choose $m$ so agreement through this precision changes it by less than $1/2$. At the final baseline maps some target has density at least one by integration. Reach it modulo $9^m$ as above. Permutations do not matter for the sum. The resulting density is positive; restoring each traversed column keeps positivity because the density decomposes as $\beta_k^{-1}$ times the sum of the compatible child densities by finite conditioning and continuity. This proves the claimed positivity. Compactness gives a positive minimum over root targets at nine and all tuples and targets at ten.

### 7.3. Keeping the dimension route independent of $p_8$

[PROVED — PAPER] The density $g$ just used for critical measure came from $p_8$. For **dimension alone** the following gives the lower half without it. We spell out this alternative to avoid an implicit dependence in §6.2. It uses the restriction idea of R8-A §3, with a different entropy input from (11).

[PROVED — PAPER] Take four independent fair codes and any $\mathbf U\in\mathcal C^4$. For their sum law $\mu$ let $d_m$ be its depth-$m$ density ($9^m$ times ball probability), and $e_m(\mathbf U)=\int\log_2 d_m\,d\mu$. This nonnegative entropy deficit is continuous in the tuple, bounded by $mQ$. If $P$ is a fair four-lane prefix of length $n$,
$$
 e_{n+m}(\mathbf U)\le e_n(\mathbf U)+\mathbb E_P e_m(\mathbf U:P).
$$
Indeed in the entropy chain rule one can condition the next sum digits on all the individual prefixes rather than just the previous sum digits; the residual change is affine with unit multiplier. We claim $\sup_{\mathbf U}e_n=o(n)$. Otherwise along a subsequence with deficit $\ge\eta n$ for some $\eta>0$, average shifted fair trajectories as in Lemma 1. For each fixed $m$, block the inequality with each of the $m$ possible starting offsets, bounding the first and last pieces by $2mQ$ in total per offset. Specifically $m e_n\le\sum_{i=0}^{n-m}\mathbb E e_m(\mathbf U:P_i)+2m^2Q$ for fair prefixes $P_i$ and $n\ge2m$. The limiting stationary law then has $\mathbb E e_m\ge\eta m$ for every $m$, and its columns are i.i.d. fair. Lemma 2 uses ergodicity only of the **pair symbols** in the information-average step, so (11) applies to each pair even if the stationary map extension is not ergodic. Jensen and finite orthogonality give
$$
 e_m\le \log_2\int d_m^2\,d{\rm Haar}
      =\log_2\sum_h\prod_{i=1}^4 a_i(h)^2
      \le \tfrac12(\log_2 J_{12}+\log_2 J_{34}).
$$
By (11) and $p_4=Q-2$ its expectation is $o(m)$, a contradiction.

[PROVED — PAPER] Choose $0<\alpha<\gamma$ from (13). For some $t>0$,
$\sup_{\mathbf U}\int d_m^t\,d\mu\le C2^{\alpha tm/2}$.
Indeed the supremum is submultiplicative: after a fixed sum prefix the tail law is a mixture over individual prefixes, and the Haar integral of the $(1+t)$ power of its density is convex. At a fixed large block length $l$ with $\sup e_l<\alpha l/4$, the right derivative at zero of the base-two log of the supremum is $\sup e_l$ (finitely many residue laws). Take small $t$ and iterate.

[PROVED — PAPER] In each of two independent four-lane groups remove all paths for which, below any length-$n$ prefix $P$, the untrimmed depth-$l$ density of the updated group at its own tail sum exceeds $K(n+1)^a2^{\alpha l}$ for any $l\ge1$. By the preceding moment bound the removed probability is at most
$CK^{-t}\sum_{n\ge0}(n+1)^{-at}\sum_{l\ge1}2^{-\alpha tl/2}$.
Choose $at>1$ and then $K$ large so at least half remains. Do not renormalize. Under any prefix, after dividing out its original fair mass, the restricted tail density is everywhere bounded by the same threshold, since an offending ball retains nothing. Its squared Fourier sum through $l$ is therefore at most the threshold by Parseval and mass at most one. Cauchy–Schwarz across the groups and (13) on the untrimmed ninth code give absolute shell bound $C_\gamma K(n+1)^a2^{-(\gamma-\alpha)l}$ for their combined projection.

[PROVED — PAPER] Thus the restricted starting density is continuous with integral at least $1/4$, and the restricted tail densities below prefixes are continuous and bounded by $C'(n+1)^a$ after the same fair-mass division. The starting density is jointly continuous in maps and target: for each fixed Fourier coefficient truncate the removal tests to finitely many, giving a locally constant function, then use the summable removal bound for uniform convergence of that coefficient. The full restrictions have the uniform shell tail just proved. Apply the residual exhaustion in §7.2 with oscillation $<1/8$ for this starting density, beginning the restriction **only at the reached node**. The ordered maps may be assigned to the two groups in the planned order. At that node the restricted density is positive, so the cylinder formula below, with its restricted prefix densities, gives mass $\ll(n+1)^a\beta_9^{-n}$ by continuous finite decomposition. This bounds the mass by a constant times $9^{-ns}$ for each $s<s_9$. Restoring the one finite entrance prefix proves the lower dimension at every root. Together with §6.2 and the lower obstructions this proves $k_*=9$ independently of $p_8$. No critical bound follows from dropping the polynomial factor.

### 7.4. Separate geometric conclusions

[PROVED — PAPER] For a compatible length-$n$ prefix $P$ assign probability
$$
 \pi(P)=\beta_k^{-n} g(\mathbf U:P,t_P)/g(\mathbf U,t)
$$
with $t_P$ from (3), and zero for incompatible prefixes. The density decomposition gives consistency, hence a probability on the exact fiber (equivalently take a limit of the cylinder laws). The upper bound is $O(\beta_k^{-n})$ at both root arities, while the level counts are $O(\beta_k^n)$ by uniform upper densities. Ball mass and covers give positive lower and finite upper bounds on whole-fiber $\mathcal H^{s_k}$ uniformly in the target. Indeed every positive-diameter set in the code metric lies in a cylinder at its diameter and singleton masses vanish. At ten the same argument from every state gives two-sided estimates in each occupied ball after restoring its scale; at arbitrary radii interpolate between consecutive block radii. At nine this argument does **not** give a uniform positive lower density from all states.

[PROVED — PAPER] For clarity the five objects give the following different assertions.

| object | conclusion and reason |
|---|---|
| Recurrent-closure extremum | $\Theta_8=\Theta_9=\Theta_{10}=1$. At nine and ten the maximal recurrent fiber dimension is $s_k$: the upper counts apply to the closure; at any fixed recurrent tuple a target with $g>0$ exists by integration and yields the lower dimension by the same cylinder law. At eight the maximum is also $s_8$ by the argument below. |
| Root Hausdorff dimension | $\dim_H F_k(y)=s_k$ for **every** $y$ at nine and ten, by root positivity and upper counts, not by identification with a recurrent fiber. |
| Assouad dimension | At nine and ten it equals $s_k$ in every root fiber. Indeed the number of relative depth-$m$ cylinders inside any occupied ball is at most $C\beta_k^m$ by the uniform upper estimate at its actual state. The lower bound follows from the whole-fiber lower estimate, since a smaller uniform covering exponent would give zero $s_k$ measure. |
| Critical Hausdorff measure | At nine and ten the **whole-fiber** measure lies between two positive system-dependent constants independent of $y$. |
| Local Ahlfors bounds | At ten they hold uniformly. At nine they fail even on one fixed root fiber as shown below. Equality of the two dimensions does not remove this obstruction. |

[PROVED — PAPER] At eight, on the recurrent family, use unnormalized maxima $\beta_8^n A_8(n)$. There are $n_i\to\infty$ and $C<\infty$ with $A_8(n_i-j)\le C A_8(n_i)$ for $0\le j\le n_i$, by taking records if unbounded, otherwise by $A_8(n)\ge1$. Uniform probability on maximizing words, extended into their fibers by lifting, gives every depth-$j$ cylinder mass at most $C\beta_8^{-j}$ by update invariance. Take a simultaneous subsequential limit of tuples, targets and probabilities. Compatibility is clopen at fixed precision and the bound persists, giving one recurrent fiber of dimension at least $s_8$; the rate gives the upper bound by level covers. In contrast an actual root fiber at eight can be a singleton.

[PROVED — PAPER] **Lower obstructions.** Below eight some first residues are missing. At eight use the target eight times one coded point: the required plus count lies in $[0,8]$ and is unique modulo nine, forcing the common sign, then the same argument at the identical updated maps forces the entire diagonal. This dimension is zero whereas $s_8>0$. At nine, from any simultaneous prefix tune all lanes as in §7.2 to a common shape modulo $9^m$, choosing eight slopes 1 and the last $-8\equiv1\bmod9$. Then $\sum U_i(x)\equiv0\bmod9^m$ for common $x$. Follow by $m$ common pluses and repeat with unbounded $m$. Use the exact sum of this infinite tuple as a **single** target. Just after each tuning every common length-$m$ word is compatible. Conversely only pure choices are possible at each of these $m$ steps, since a common extension is possible and its count is $0\bmod9$. There are exactly $2^m$ occupied subballs at that relative depth. Two-sided local estimates would force $1\le C(2/\beta_9)^m$, impossible. This is a local loss, not a whole-fiber cover. These obstructions and the preceding estimates give the three stated minima, without a monotonicity assumption on dimension equality.

## 8. External status and scope of verification

[PROVED — PAPER] **Source check, not priority.** I checked the statement of Shilei Fan and Lingmin Liao, [Rational map $ax+1/x$ on the projective line over $\mathbb Q_p$, Theorem 3(2)](https://arxiv.org/pdf/1612.01881#page=2). Their paper [arXiv:1612.01881](https://arxiv.org/abs/1612.01881) supplies the dynamical setting. The thresholds $(k_*,k_{\rm reg},k_{\rm loc})=(9,9,10)$ concern our additive-fiber problem. Theorem 3(2) gives the invariant two-symbol system and escape in the relevant regime, not the ordered fiber conclusions here. I also checked the stated settings of [Shmerkin's inverse theorems for discretized convolution](https://arxiv.org/abs/2308.09846) and [Rossi and Shmerkin on improvement of $L^q$ dimension](https://arxiv.org/abs/1812.05660). Their Euclidean statements are not being applied as 3-adic results. No external projection, inverse, or mixing theorem is needed for (5)–(12).

[OPEN] Targeted searches concerning the rational map, additive fibers, and nonlinear convolution dimensions did not establish external priority, absence of equivalent results, or independent acceptance of the argument. R7–R9 supply the internal setting, earlier pressure tests, derivative comparison, and steering ideas; their relevant steps are included here. The entropy balance and the deduction of exact minima have not undergone independent review. The verifier does not adjudicate them.

## 9. Seven-point rigor summary

[PROVED — PAPER] For each row the seven columns after the name are respectively strength, scope, infinite content, evidence, unresolved issue, bearing on the three minima, and priority. The last column is a caveat, not a novelty assertion.

| result | strength | scope | infinite content | evidence | remains open or unchecked | bearing on $(9,9,10)$ | priority |
|---|---|---|---|---|---|---|---|
| §1 obstruction | necessary only | $A=5$ and tests including it | monotonic persistence | [EXACT COMPUTATION] table plus [PROVED — PAPER] recurrence realization | success at the first unexcluded depths not tested | rules out short cumulative tests, not the triple | external signal supplied |
| Lemma 1 | unconditional | signed compact history system | stationary witness to growth | [PROVED — PAPER] | uniqueness not asserted | permits contradiction without changing targets within a tree | unverified |
| Lemma 2 | implication for $h>1$ | all (1), stationary ergodic pair | full conditional entropy **rate** | [PROVED — PAPER] | independent audit, quantitative deficit | excludes persistent angular concentration on high-entropy pairs | unverified |
| Lemma 3 and Theorem 4 | unconditional | all (1) | sharp rates through eight | [PROVED — PAPER] | boundedness of $H_8$, marginal decay at eight | resolves sufficient rate test; no converse needed | unverified |
| Theorem 5 | independent upper route | all (1), actual coherent sums | subexponential nine-count excess | [PROVED — PAPER] | no uniform constant from this route alone | with §7 lower side targets $k_*$ separately | unverified |
| §6 smoothing and zero test | unconditional | all (1); reflection only symmetric | exponential absolute tails from nine, uniform tenth moment | [PROVED — PAPER] | no optimal exponent claimed | upper counts for regularity and the single-fiber local test | M1 internal; external priority unverified |
| §7 geometry | unconditional given preceding proofs | all (1) with scaled rational specialization | all targets, plus one local counterexample at nine | [PROVED — PAPER] | independent verification | three exact minima, distinct meanings | steering from R7–R8; priority unverified |

## 10. Round 11 stop/go and reproduction

[PROVED — PAPER] The deduction above leaves no additional numerical or pressure hypothesis for the three minima in (1). In particular neither a deeper fixed window nor a better crude smoothing index addresses its logical risk.

[OPEN] **Go first to a falsification audit of Lemma 2.** Check (i) the conditioning in (8) with the pair past alone, (ii) the sign and joint leakage budget in (9), (iii) centering by a reference past before truncating $V_m$ to $V_L$, and (iv) the shortest-suffix valuation in (10) when the other future agrees only through $R$. If any fails, the exact missing bridge is (5) for a pair with rate $>1$ under the stationary maximizing law, not a bound on fair independent rotations. Then separately audit the nonextendible finite paths in Lemma 1 and the real-target switches (14). Stop the single-depth search. If the argument survives, a distinct problem is whether the **eighth** moments stay bounded or even have summable uniform marginal shells; zero exponential rate alone does not answer it.

[EXACT COMPUTATION] From the workspace root:

~~~sh
python3 -B theory-exploration/round10/r10-A/verify_r10_a.py
~~~

[EXACT COMPUTATION] Exit status **0**, final line `[EXACT COMPUTATION] PASS`. The verifier rebuilds the seven histograms, asserts the table and endpoint inequalities, checks 3,168 finite derivative rectangles in rational and asymmetric examples, tests the entropy chain and leakage identity on a finite nonstationary sample (encoding $N H$ as a log of a rational), and checks finite orbit, reflection and controller facts. No floating-point proof claim is used. These are consistency tests only. Separate Markdown checks (exit 1 for single display delimiters, then for prose on a closing delimiter line) passed after correcting the formatting; neither was part of the Python verifier.


## Audit Revision Log (Post R10-RT-A)

M1 makes the disjoint-shell summation explicit. M2 separates the new orientation $\tilde o$ from the previous $o$. M3 sharpens the subgroup order and records containment. For M4 the extended checks remain in the red-team verifier. Sections 1, 2 and 8 distinguish the source system from the project’s threshold problem.
