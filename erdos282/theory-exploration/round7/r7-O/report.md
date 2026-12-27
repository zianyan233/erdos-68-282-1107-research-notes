<!-- SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude -->
<!-- Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved. -->

# R7-O · What a single seed would have to encode

[OPEN] I do not have an infinite Odd Greedy seed or a termination proof. In particular there is no proof here that the unrestricted index-5 minima diverge.

[PROVED — PAPER] **Fixed-seed result.** On any infinite trajectory the rejected reciprocal sum, the rejected/actual product ratio, the normalized product of the R6 quadratic factors, and an arbitrary finite independent family of masked actual sums are **jointly algebraically independent** (Theorem 1). The qualification on the masks is exact. It does not require bounded gaps between changes. At index 5 one can use the actual signs at 13 and 43, with no templates. Each signed half-orbit has irrationality exponent exactly three. A separate reset argument rules out the squarefree-fee version of the Pauzner staircase at every period, including variable returns (Theorem 3).

[CONDITIONAL] A two-coordinate argument gives separation of the rejected factor from the entire actual product through $2j+C$ for every fixed $C$, on capped words with early escape of the rational comparison. The exceptional-curve exclusion is unconditional; the gcd estimate needs a surface case of Vojta. It is not used in Theorems 1–3.

[PROVED — PAPER] Tiers used throughout, with a label governing the derivation that follows: [LEAN VERIFIED], [PROVED — PAPER], [PROOF CANDIDATE], [EXACT COMPUTATION], [CONDITIONAL], [CONJECTURE], [OPEN]. No new kernel claim. All trajectories below start on the fresh tail: a never-ending consecutive odd tail has divergent reciprocal sum; at a fresh choice $n\ge5$ the next positive threshold exceeds $n(n-2)/2>n$. We can shift further at will.

## 1. An independence theorem for the rejected boundary and the actual sum

[PROVED — PAPER] Use R6-O notation with $x_i=b_i/a_i>3$, $a_i/b_i$ reduced, $n_i$ the least odd integer at least $x_i$, and
$$
 d_i=a_i n_i-b_i=g_i a_{i+1},\quad g_i=(d_i,b_i n_i),\quad
 b_{i+1}=b_i n_i/g_i,\quad s_i=d_i/a_i\in(0,2).
$$
Write $f_i(X)=X+X^2/s_i$ **in threshold coordinates**, so $x_{i+1}=f_i(x_i)$, $n_i=x_i+s_i$. In particular
$$
 \frac1{x_i}-\frac1{x_{i+1}}=\frac1{n_i},\qquad
 \log x_i=\lambda 2^i+O(i+1),\qquad \lambda>0.                 \tag{1}
$$
Indeed $a_i\le 2^i a_0$ and the deviation from log doubling is $O(i+1)$; positivity follows by iterating $x_{i+1}>x_i^2/2$. This is a single fixed path, not a sequence of finite lifts.

[PROVED — PAPER] **Theorem 1.** Take finitely many distinct integers $h\ge2$, and start far enough along that $n_0>\max h$ if needed. For each such $h$ take
$$
 C_h=\prod_{i\ge0}\frac{n_i-h}{n_i},\qquad
 S_{h,l}=\sum_{i\ge0}(n_i-h)^{-l}\quad(1\le l\le L_h).
$$
Also take
$$
 U=\prod_{i\ge0}\left(1+\frac3{x_i^2}\right),\qquad
 Z_\nu=\sum_{i\ge0}\frac{w_{\nu,i}}{n_i}\quad(1\le\nu\le r),
                                                               \tag{2}
$$
where $w_i=(w_{1,i},\ldots,w_{r,i})$ ranges over a finite subset of $\mathbb Z^r$. All limits exist and the products are nonzero. These numbers together are algebraically independent over $\mathbb Q$ **if and only if** no nonzero rational linear combination of the weight streams is eventually constant. With no streams the condition is empty. For instance it suffices to use $h=2,l=1$ and the even-slot indicator. At $h=2$ the numerator in $C_2$ uses precisely $D_i/a_i$ from R6-O Theorem 5, and the factors in $U$ are $U_i/b_i^2$ from R6-O Theorem 4, before stripping any primes.

If the jumps $v_i=w_i-w_{i-1}$ ($w_{-1}=0$) span $\mathbb Q^r$ on every sufficiently late block of some fixed length, then for each fixed degree $d$ there is $A<\infty$ such that every nonzero integral polynomial $P$ of degree at most $d$ satisfies
$$
             |P(\Theta)|\ge (2+\|P\|_\infty)^{-A},             \tag{3}
$$
where $\Theta$ is the vector just specified and the norm is maximum coefficient. No uniform $A$ over the degrees or paths is asserted.

**Why this is about joint values.** By (1) the actual unmasked sum is rational. Partial summation gives $Z_\nu=\sum_i v_{\nu,i}/x_i$. A linear combination with eventually constant weights therefore has rational sum. Conversely the jumps occurring infinitely often span exactly when the condition holds. Only this span will be needed for qualitative independence. Finite prefixes change the limits by rational translations and nonzero rational scalings. We prove sufficiency next.

### 1.1 A finite obstruction to transporting a relation

[PROVED — PAPER] Work first on intervals with a fixed bound $B$ on the length needed for the jumps to span, testing only length-$B$ windows contained in the interval. Let $Y_i$ consist of the products and sums in (2) and above it stopped **before** $i$, using the jump version for $Z$. Write $Y=(V,W)$ for product and sum variables. They update as
$$
  (X,V,W)\longmapsto
   ( f_i(X),\ Q_i(X)V,\ W+T_i(X) ),                            \tag{4}
$$
with componentwise multiplication, where
$$
 Q_i=\left(\left(\frac{X+s_i-h}{X+s_i}\right)_h,\ 1+3/X^2\right),
 \qquad T_i=\left(((X+s_i-h)^{-l})_{h,l},\ v_i/X\right).
$$
Use any graded lex order on monomials in $V,W$. A nonzero polynomial in these variables with coefficients in $\mathbb Q(X)$ keeps its leading monomial under pullback; lower sum terms drop total degree. Normalize by dividing by its leading coefficient.

**Claim.** There cannot be arbitrarily long consecutive strings of normalized polynomials of bounded variable degree and bounded rational-function degree, all with the same nonconstant leading monomial, each the normalized pullback of the next. Bounds on length depend only on the degrees and $B$. In this claim a common monomial factor in the product variables must first be removed, and a lone product monomial is excluded: it cannot vanish on the positive orbit. Equivalently the claim concerns polynomials that vanish at the corresponding $(x_i,Y_i)$, with the normalization defined there.

Here are the details. Write the leading monomial as $V^\alpha W^\beta$.

* For each product exponent $\gamma$ occurring, its highest sum monomial within that group is preserved. If $\gamma\ne\alpha$, its nonzero coefficient $R_i$ obeys
$$
          R_i=Q_i^{\gamma-\alpha}\,R_{i+1}\circ f_i.            \tag{5}
$$
The groups, and these highest sum monomials, agree along the whole string.
* Otherwise factor out $V^\alpha$. If the remaining degree in $W$ is $k>0$, consider its homogeneous degree-$k$ part $H(W)$. Since (4) translates $W$, each coefficient $g_i(X)\in\mathbb Q(X)$ of $W^{\beta'}$ with $|\beta'|=k$ satisfies $g_i=g_{i+1}\circ f_i$; a nonconstant coefficient doubles in degree at each pullback ($f_i(X)=X+X^2/s_i$ has degree two with $\infty$ totally ramified), exceeding $D_X$ in $\lfloor\log_2 D_X\rfloor+1$ steps, so deleting this fixed right margin leaves the same $H(W)$ over $\mathbb Q$ throughout. Some coefficient of $\nabla H(W)\cdot T_i$ has a nonzero constant vector $c$ of rational multipliers (before evaluating $T_i$). The corresponding degree-$(k-1)$ coefficient gives
$$
             R_i=c\cdot T_i+R_{i+1}\circ f_i.                 \tag{6}
$$
The zero rational function is allowed here. If $k=0$ the polynomial is a single monomial, as excluded above.

**The negative preimage test.** At late positions inside a string (5) has no positive real zeros or poles, and (6) has no positive real poles. Indeed a positive point $y$ has a negative preimage $z<-s_i$ under the preceding $f_i$. At $z$ there is no forcing divisor or pole. All further backward preimages of $z$ also avoid forcing: positive points stay positive, zero stays zero, $-s_t$ maps to zero. In (5) first remove the exponent of $1+3/X^2$: the orders at zero in (5) differ by the same $-2(\gamma_U-\alpha_U)$ on every row because $f_i$ has local degree one there. Bounded degrees on a long string force that exponent to be zero. Thus no nonreal forcing points need be avoided. Pulling the negative point back $q$ further times gives total order at least $2^q$, counting multiplicities even at critical points. No cancellation is possible at those preimages. This exceeds the degree bound for fixed large $q$. For (6) the identical argument without taking the negative twin also excludes any negative real pole at sufficiently late positions.

Now in (5) compare at $X=h-s_i>0$, where the different $h$ give distinct points and $f_i(X)>0$. All remaining exponent differences must vanish. In (6) the same comparison, using the highest nonzero pole order at each point, kills all shifted-sum coefficients. A pole of $R_{i+1}$ at zero would give a negative pole of $R_i$ at $-s_i$, now impossible. On an interior block both sides' $R$ terms are therefore regular at zero, so $c_{\rm jump}\cdot v_i=0$ there. A length-$B$ block kills this vector too. This proves the claim. The strict sign of $h-s_i$ is essential. For comparison, forcing $1/(X+s_i)$ admits exactly the obvious telescoping solution $R_i=1/X$.

### 1.2 From small values to a string of exact zeros

[PROVED — PAPER] We give the quantitative detail because a different rational polynomial at every cut is not automatically a functional identity. Let $L_i=\log x_i$. Suppose there are intervals $[a,b)$ (here $a,b$ are indices), $a\to\infty$, $b-a\to\infty$, with the above spanning property for one $B$, and nonzero integral polynomials $P$ of bounded degree, one per interval, such that
$$
 \log(2+\|P\|_\infty)=o(L_a),\qquad |P(\Theta)|\le e^{-L_b/2}. \tag{7}
$$
We will derive a contradiction. The same argument applies to a fixed rational linear projection of the jump coordinates, keeping the other coordinates; just use the projected dimension and its spanning condition. All little-oh bounds below are uniform on the intervals after deleting a fixed number of end slots.

The rational vector $Y_i$ has sum of logarithmic heights $\le C L_i$ for some fixed $C$. For products use the product of numerator and denominator bounds, for sums use a product common denominator and bounded real sizes. Each row costs $O(\log b_t+t+1)$ and these costs sum geometrically by (1). Also $x_i$ has denominator $\le a_i$ of log size $O(i+1)=o(L_i)$.

To any fixed order $D$, express $Y_i$ in terms of the limits $T=\Theta$ and $z=1/x_i$. For sums subtract the future tail, for products multiply by the inverse future product. Modulo $z^D$ all coefficients are affine in $T$ with rational data of log height $O_D(i+1)$. Indeed the subsequent reciprocal arguments follow
$$
                   z\longmapsto s_t z^2/(1+s_t z).
$$
Only the first $\lceil\log_2 D\rceil+1$ rows matter; all power-series denominators after extracting the leading powers have constant term one. The truncation error is $O_D(z^D)$ uniformly: $s_t\le2$, shifts and weights are bounded, and for small positive $z$ subsequent arguments are at most $2z^2$. The finitely many rational expansions also have a uniform neighborhood of regularity at zero. This uses no lower bound on $s_t$.

Let $m=\dim Y$, take $N$ large but fixed, and $D=\lceil(C+4)N\rceil+2$. Seek a nonzero integral $A_i(z,Y)$ of degree at most $N$ in $z$ and total degree at most $N$ in $Y$. Require every coefficient through $z^{D-1}$ after substitution of the preceding expansions to vanish **modulo the polynomial $P(T)$**. If $P$ is constant (7) is impossible. Otherwise among polynomials of degree $\le N$ the quotient has dimension
$$
 \binom{N+m}{m}-\binom{N-\deg P+m}{m}=O_{m,\deg P}(N^{m-1})
$$
by multiplication by $P$. Thus $D$ times this number is smaller than $(N+1)\binom{N+m}{m}$ for sufficiently large $N$. Graded polynomial division by the leading term and minors of the resulting fixed-size rational matrix give a nonzero integral solution of log height $o(L_i)$. This follows since all dimensions and degrees are fixed before the interval limit; each operation uses numbers of log height $O_N(i+1+\log(2+\|P\|_\infty))$. The quotient coefficients multiplying $P$ have the same bound.

Deleting a fixed right margin makes $L_b/2>(D+1)L_i$. At the true values this gives
$$
 |A_i(1/x_i,Y_i)|\le \exp(-D L_i+o(L_i)).
$$
A nonzero rational evaluation has absolute value at least $\exp(-(C+1)N L_i-o(L_i))$ by using $b_i^N$ and the $N$th powers of all prefix denominators. Hence it vanishes exactly. Clearing $z=1/X$ by $X^N$ gives a nonzero polynomial at each slot with bounded degrees and integral coefficients of log height $o(L_i)$, vanishing on $(x_i,Y_i)$.

**Elimination on finite intervals.** A nonzero coefficient polynomial in $X$ of bounded degree and log height $o(L_i)$ cannot vanish at $x_i$: the leading term dominates, or use the rational root bound. Hence normalization is legitimate and a lone product monomial is impossible. The same holds after any fixed number of rational operations and bounded-length pullbacks in (4), after clearing denominators: $L_{i+t}/L_i\to2^t$ for fixed $t$. Use the following induction on the largest allowed leading monomial in the finite graded list.

At each slot take a window of fixed length large enough for the claim in §1.1 for the current degree bounds. If a smaller leading monomial occurs anywhere in the window, pull it back to the start. Otherwise all are maximal, and at some adjacent pair the two normalized predictions differ. Subtract there and pull the nonzero difference back to the start. The leading monomial has dropped, the relation still vanishes, and degrees are bounded by a new fixed constant. Clear and normalize again. This works at every start except for a fixed right margin. Iteration uses only finitely many such margins, independent of interval length. The final nonzero relation in $X$ alone is impossible. This proves the assertion against (7), without passing a polynomial identity through a moving limit.

For global bounded-window spanning this proves independence and (3): a fixed zero gives (7) immediately. If (3) fails without a zero, take polynomials with $-\log |P(\Theta)|/\log(2+\|P\|_\infty)\to\infty$. By (1) one can choose $L_a$ near the geometric mean of these two positive scales and $L_b$ near, and no larger than, the larger scale, giving (7).

### 1.3 Removing every spacing restriction on the masks

[PROVED — PAPER] Suppose a nonzero relation $P(\Theta)=0$ of minimum total degree exists. Discard the finite jump letters occurring only finitely often. Among rational subspaces spanned by subsets of the remaining finite alphabet, choose one $E$ of least dimension containing all jumps on arbitrarily long late intervals. On these intervals the jumps span $E$ in every window of some bounded length: otherwise one of the finitely many proper spans works on arbitrarily long subintervals. If $E$ is full, §1.2 applies. Otherwise complete a basis of $E$ to rational coordinates, writing the jump sums as active and transverse coordinates. The polynomial after this invertible change, with denominators cleared, still has minimum degree.

Extend such intervals to the right up to but excluding the first jump outside $E$, at index $b$. This index exists by the infinite-occurrence span condition. Denote the starting index by $a$. The transverse sums through the prefix before $a$ form a rational vector $r_a$ of log height $O(L_a)$, unchanged until $b$. The transverse limit differs from it by
$$
                  v_b^\perp/x_b+O(1/x_{b+1}).
$$
Here $v_b^\perp$ denotes the transverse projection, not an orthogonal normalization. Substitute $r_a$ for the transverse variables in $P$. If the resulting polynomial is nonzero infinitely often, clear denominators at cost $O_P(L_a)$ in log height. Its value at the remaining limits is at most $\exp(-L_b+O_P(L_a))$. Start the new intervals halfway from $a$ to $b$ so the height is little-oh of the new starting scale. This contradicts §1.2, including the case of no active jumps.

Thus the specialized polynomial is identically zero eventually. If $E\ne0$, every partial derivative in an active variable vanishes at $\Theta$ by taking limits of those identities. By minimality these derivatives are zero polynomials. Consequently $P$ is independent of the directions in $E$. This by itself is not a contradiction. Remove those active variables and repeat the argument in the smaller jump dimension, retaining the full infinite-occurrence span in the quotient.

If $E=0$ and jumps remain, pass to a subsequence with one fixed next nonzero jump $v_b=v$. Taylor expansion at $\Theta$, since the polynomial is zero both there and with jump variables replaced by $r_a$, gives $\partial_v P(\Theta)=0$ after multiplication by $x_b$. Hence $\partial_v P$ is identically zero, again by minimality. A rational coordinate change now removes this direction too. After finitely many reductions no jumps remain and §1.2 is unconditional. This proves Theorem 1. In particular one cannot presume a power measure for arbitrary masks: isolated nonzero weights with successively unbounded spacing can give Liouville approximations.

### 1.4 What this costs on the actual integers

[PROVED — PAPER] Let $Y_j^0$ contain just the prefix values of $C_2,S_{2,1},U$. For every fixed $d$ there is $\delta_d>0$ such that **every** nonzero integer polynomial of degree $\le d$ vanishing at $Y_j^0$ has coefficient height at least $b_j^{\delta_d}$ at all late cuts. Indeed the vector differs from its limit by $O(1/x_j)$, so a relation of height $H$ gives $|P(\Theta)|\ll_d H/x_j$. Combine with (3) and $\log x_j\sim\log b_j$. This also works with bounded-window masks appended. The exponent need not be large.

In particular for any fixed nonzero integer triple $(u,v,w)$ the reduced rational
$$
 \left(\frac{\prod_{i<j}(n_i-2)}{\prod_{i<j}n_i}\right)^u
 \left(\sum_{i<j}\frac1{n_i-2}\right)^v
 \left(\frac{\prod_{i<j} U_i}{\prod_{i<j} b_i^2}\right)^w,
 \qquad U_i=b_i^2+3a_i^2,
$$
has denominator $\ge b_j^{\delta}$ eventually, for some $\delta>0$. Cross-multiply its reduced form, clearing negative powers; the rational stays in a compact positive interval. This charges **all cancellations at once**, including overlap with arbitrarily early rows. At index 5, with $S=\{2,3,13,43,7,1423,19,31,3877\}$, the prime-to-$S$ part of $\prod_{i<j}U_i$ is precisely $M_j^*/M_0^*$ by R6-O Theorem 4 when a label at $j$ exists ($M_i=n_i^2+3$). This is not a result about the stripped product in isolation. The cost is compatible with the available $O(\log b_j)$ log height. It does not force spending of any particular base.

## 2. The unrestricted sign cost

[PROVED — PAPER] On an infinite index-5 word write $u_t=n_{2t}$. By R6-O §1 the two marks are $u_t\bmod13\in\{6,7\}$ and $u_t\bmod43\in\{13,30\}$. Give each pair the signs $+1,-1$ in that order, denoted $\sigma_{p,t}$. Neither sign word can be eventually periodic. Indeed a common length-$l$ prefix of signs at one prime forces equality of the two inputs modulo $p^l$ by the expanding branches of $J$; an infinite agreement at a positive lag contradicts strict real growth. This uses the infinite returning convention, not a terminal 13-unit.

For the two observables
$$
 Z_{13}=\sum_{t\ge0}\frac{\sigma_{13,t}}{n_{2t}},\qquad
 Z_{43}=\sum_{t\ge0}\frac{\sigma_{43,t}}{n_{2t+1}},                \tag{8}
$$
the masks are independent modulo eventually constant streams even after adjoining any family of periodic masks independent modulo constants. Indeed restrict a proposed relation first to even and then to odd slots. A nonzero coefficient would make the corresponding sign eventually periodic. Thus (8) together with the even subseries, $C_2,S_{2,1},U$ are algebraically independent. The staggered placement is deliberate; no independence of simultaneous CRT signs is assumed. Each of the two signed masks alone has bounded-window jump span, so it also has (3) jointly with the non-mask quantities.

[PROVED — PAPER] **Theorem 2 (sharp scalar cost).** On either parity $e$ of any infinite Odd Greedy path let $z=\sum_{t\ge0}\epsilon_t/n_{2t+e}$ for arbitrary signs. Then $\mu(z)=3$, where $\mu$ is the supremum of exponents for infinitely many distinct reduced rational approximations. In particular any rational $A/B$ with $B>0$ within $O(1/n_{2t+e})$ of $z$ must have
$$
                   \log B\ge (1/3-o(1))\log n_{2t+e}.           \tag{9}
$$
The true partial sums attain this rate. This is a cost in ordinary rational height, not in sign-description length.

**Proof.** Write $q_t$ for the reduced denominator of the partial sum before slot $2t+e=j$, and $G=\prod_{i<j}g_i$. Then
$$
   \left(\prod_{i<j,\ i\equiv e\ (2)} n_i\right)/q_t\mid G^2.
$$
For each prime, list the selected valuations with sum $T$ and maximum $M$. On the full prefix the output denominator valuation cannot exceed the maximum of all source valuations (including $b_0$), since the remainder is obtained by subtraction. By $b_jG=b_0\prod_{i<j}n_i$, $v_p(G)$ dominates the sum except for one largest source, hence dominates $T-M$. A unique positive maximum in the selection survives in $q_t$ because the signs are units. With a tie, $T\le2(T-M)$. This proves the divisibility, even with erasures. Now $G\le2^j a_0$ and (1) yields
$$
 \log q_t=(1/3+o(1))\log n_j,\quad q_{t+1}=q_t^{4+o(1)},\quad
 |z-P_t/q_t|=(1+o(1))/n_j=q_t^{-3+o(1)}.
$$
The tail is dominated by its first term. These nonzero errors prove irrationality and $\mu\ge3$. For large $B$ choose the first sufficiently late $t$ with $B\le(2q_t|z-P_t/q_t|)^{-1}$. Failure at the preceding index implies $q_t\le B^{2+o(1)}$. If $A/B$ differs from that partial sum its distance from $z$ is at least $1/(2Bq_t)$; equality with the partial sum gives the same exponent bound by the error formula. This proves (9) and the upper bound.

[OPEN] The sign sum is an observable, not the seed. Both parts of (8) can have the required arithmetic cost while the unweighted total is rational. This bypasses a template assumption for a necessary condition; it does not extend R6-O (1) to an ordinary height bound on the initial $u_0$ for all words.

## 3. Counterexample attempt: a family of variable-length reset loops

[PROVED — PAPER] I used the actual [PR #7716 diff](https://github.com/google-deepmind/formal-conjectures/pull/7716/files), fetched with `gh pr diff 7716 --repo google-deepmind/formal-conjectures`. Pauzner's local remainder $m/(3mq-1)$ chooses $3q+1$, hence has raw gap $m+1$. Its heads go $1,2,3,4,5,6,1$, fees $1,1,1,1,1,7$. A natural attempt is to shift the bottom above one, admit more than one possible return, and let the critical residues decide the length. The appeal of the $+1$ rows is real: before the division by $g$ the map in denominator coordinates satisfies
$$
             g b'+1=(b+1)(b+a)/a .
$$
In particular $-1$ is fixed on unpaid rows, and at primes dividing $a-1$ it is critical modulo that prime when $a$ is a unit. The obstruction below does not assume the trajectory takes this branch.

[PROVED — PAPER] **Theorem 3.** Suppose eventually $d_i=a_i+k_i$, $1\le k_i\le K<a_i$ and there are infinitely many nonunit fees. Suppose a prime occurs in infinitely many fees, and let $p$ be the least such prime. If all late $k_i$ have one common nonzero residue modulo $p$, then $p$ must be **fully erased from the denominator infinitely often**, at fees divisible by $p^2$. In particular no infinite path with one fixed positive increment $k$ and eventually squarefree fees exists, with any number or lengths of switching loops. The conclusion is about the raw gap, not the reduced rise.

**Proof.** Eventually every nonunit fee is at least $p$, since only finitely many smaller primes exist. When $p\mid g_i$, both $b_i,n_i$ are divisible by $p$ by reducedness and $d_i=a_i n_i-b_i$. If a denominator with order $E>0$ loses $p$ completely, the choice must have order $E$ too, and the fee has order $2E$. Thus if the asserted erasures cease, $p$ is eventually permanent. No later head can be divisible by it.

Start just after a paid row with head $c$ and let the next paid row end at $c'$, counting $l$ rows including that last row. Before division on the last row the heads advance modulo $p$ by the common unit increment. The first multiple of $p$ in this progression must be avoided or paid for by that point, so $l\le p-1$. Consequently
$$
                    p c'\le c+(p-1)K < p c.                  \tag{10}
$$
An infinite strictly decreasing sequence of positive return heads is impossible. With fixed $k$, $k<a_i$ follows from the strict greedy gap, and $p\mid k$ is impossible at a payment of $p$ by $(a_i,d_i)=1$. For the squarefree corollary, existence of a recurrent fee prime need not be assumed. If infinitely many fees are nonunit, take the **smallest prime dividing any fee on the squarefree tail**, at its first such payment. It is permanent from then on, and every subsequent nonunit fee is at least that prime, so (10) applies unchanged. Finally if all late fees are one, the heads form an arithmetic progression of step $k$. Any prime dividing a late choice stays in all later denominators and hence must divide $k$ to avoid a later head. But late choices are pairwise coprime since $(n_i,b_i)=1$ on unpaid rows. Infinitely many of them cannot be supported on the primes of $k$.

[PROVED — PAPER] **Sharp boundary for the attempted construction.** For modulus three the head $1$ can continue: $1/(6c-1)$ cannot choose $6c-1$ in the class $1\bmod3$. The strict inequality in (10) becomes equality at $c_{\rm head}=K=1,p=7,l=6$. Indeed $7\mid6c-1$ at $c\equiv6\bmod7$ and the payment does not erase it. In the odd problem a reduced head $1$ terminates and the $+1$ raw gap would also violate $d_i<2a_i$. The square-fee loophole is real locally: $(a,b)=(97,581)$ chooses $7$, has gap $98$, fee $49$ and returns to $(2,83)$ with the next gap $3$. It erases $7$ rather than carrying it. This does not give a closed loop.

[EXACT COMPUTATION] The script checks the six actual rows for $c=20$ and $118$, covering both alternatives $c=0\bmod5$ and $c=18\bmod25$ with $c=6\bmod7$. It checks the intermediate tables for $q_3=c^2(36c^2+1)(9c^2(36c^2+1)+1)$, $v=q_3/10$, $u=v(40v+1)$, $k_5=u(45u+2)$ and $7c'=36k_5^2+5k_5+1$. The tables separate the two divisions rather than dividing residues by nonunits. The first labels are $121,709$ and the return denominators have $396,560$ bits. The reset inequality check covers 52,272 finite tuples and the square-fee example. The infinitude benchmark is the PR's proof, not these samples.

## 4. Moving the rejected/actual comparison to twice the index

[PROVED — PAPER] Write $F_i(B)=B(B+d_i)/(a_i g_i)$ in denominator coordinates. For a row $j$ let $y_j^{(j)}=r_j=2a_j-d_j$ and $y_{t+1}^{(j)}=F_t(y_t^{(j)})$. Call a cut escaping within $H$ if some $y_{j+l}^{(j)}$, $1\le l\le H$, is nonintegral. On a fixed capped infinite path use any subsequence of such cuts for fixed $H$. At a prime of nonintegrality the magnitude of the negative valuation at least doubles each row. This is the opposite of the behavior of the actual $b_t$.

[EXACT COMPUTATION] At the two phases of index 5 the first nonintegers are $576/43,16/3$; at the eight phases of cycle 0 they are
$$
 260/11,\ 75/4,\ 2052/13,\ 155/4,\ 2100/11,\ 287/2,\ 84/13,\ 423/2 .
$$
All escape by two rows. This tests denominators, not the time at which the positive normalized comparison exceeds two.

[PROVED — PAPER] **Exceptional-curve lemma.** Fix integers $C$ and $k\ge1$, and put $t=2j+C+1$. On the escaping cuts the pairs
$$
                   X=b_{j-k},\qquad Y=y_{t-k}^{(j)}           \tag{11}
$$
lie only finitely often on any fixed proper algebraic subset of the affine plane. Indeed $h(X),h(Y)\ll 2^{j-k}$ with constants independent of $k$ for fixed $C$, using logarithmic rational height and $h(F_i(y))\le2h(y)+O(1)$ on the capped alphabet. Some prime from a fixed finite list has $-v_p(Y)\gg_{H,C}2^{j-k}$. If a fixed relation $\sum_{l=0}^D A_l(X)Y^l=0$ with integral polynomials and $A_D\ne0$ holds, division by $Y^D$ forces $v_p(A_D(X))\ge -v_p(Y)$ when $D>0$. This contradicts R6-O Theorem 3 applied to $A_D$ at the actual moving input $b_{j-k}$, since $\log X\asymp2^{j-k}$; zeros and $D=0$ are immediate. A relation with algebraic coefficients would give one over $\mathbb Q$ by taking conjugate products. One can also use rational linear independence of a coefficient basis. This argument works without repeating the word or assuming dynamical Mordell–Lang.

[CONDITIONAL] **Theorem 4.** Assume the height inequality for the canonical **divisor** on smooth projective blowups of $\mathbb P^1\times\mathbb P^1$ at reduced finite grids, in the sense of [Huang, Conjecture 2.6 and §3](https://arxiv.org/pdf/1702.03881#page=5) (Vojta, not a dynamical canonical height). On the above escaping cuts, for every fixed integer $C$,
$$
 \log\gcd\left(n_j-2,\ b_0\prod_{i=0}^{2j+C}n_i\right)=o(\log b_j). \tag{12}
$$
Thus the R6-O rejected lcm increment remains unchanged up to $o(\log b_j)$ on adjoining that product by lcm. The saving versus the R6 horizon is unbounded in rows. This gives no uniform rate for growing $C$.

**Proof.** By transport the second argument is $b_t\prod_{i<t}g_i$; fees cost $O(j)$ in log. Outside a fixed finite set of primes containing those of the row divisors, $b_j\equiv r_j\pmod{n_j-2}$ transports with full prime-power precision, i.e. $b_t\equiv y_t^{(j)}$ at those powers. We can discard any additional fixed finite prime set for fixed $k$: the part of $n_j-2$ there costs $o(\log b_j)$ by R6-O Theorem 3 for the finitely many $B-r_j$. This use of the fixed-place theorem relies on its long **preceding** block, as required by the revised statement and the R6 audit.

Pull the two tests back $k$ rows separately. At (11) use the polynomials
$$
 A=F_{j-1}\circ\cdots\circ F_{j-k}-r_j,\qquad
 D=F_{t-1}\circ\cdots\circ F_{t-k}.
$$
They evaluate to $b_j-r_j$ and $y_t^{(j)}$. For fixed lookback $k$, discard finitely many cuts and partition the escaping subsequence into the finitely many recurring word-pair classes $(A,D)$ on the capped alphabet. Apply Huang’s Conjecture 2.6 separately on each fixed blowup surface $\widetilde X_{(A,D)}$ below. Their root multiplicities are at most two: a critical input $-d_i/2$ maps to $-d_i^2/(4a_i g_i)$, escaping at an odd prime of $a_i$ or with 2-order at most $-3$ when $a_i$ is a power of two. It cannot meet another critical input, as in R6-O Theorem 3. Thus off finitely many primes the local minimum of the two valuations is bounded by twice the corresponding minimum for the two squarefree parts. Enlarge the set to exclude primes of leading coefficients, denominators and discriminants of the squarefree parts. Both inputs are integral there.

For clarity, blow up the reduced grid of the two squarefree zero sets, with exceptional divisor $E$ and projection $\pi$. This grid is defined over $\mathbb Q$ and smooth of dimension zero. Away from the excluded primes the ideal is generated by the two squarefree polynomials on the affine chart. The local height of $E$ is the minimum of their orders times $\log p$ there (pullback of the ideal); other local contributions are bounded below in total by a constant since $E$ is effective. The lifted points avoid $E$ since both evaluations are positive. With $H_0$ the sum of the two ruling classes,
$$
 K_{\rm blowup}=-2\pi^*H_0+E,\qquad
 h_E\le3(h(X)+h(Y))+O_k(1)
$$
outside a proper closed subset by the stated conjecture. Indeed use a very ample multiple of $m\pi^*H_0-E$ for large $m$, whose smooth Bertini representative over $\mathbb Q$ satisfies the ample normal-crossing divisor hypothesis of Huang’s Conjecture 2.6, and choose the conjectural epsilon small enough to pay at most one more copy of $h(X)+h(Y)$, using a constant lower bound on $h_E$. The exceptional subset projects into a proper closed subset and is avoided eventually by the lemma. The coefficient three is independent of the grid size. This is the blowup argument, not an application of an autonomous orbit theorem to a nonautonomous word.

Consequently the limsup after division by $\log b_j$ is $O_C(2^{-k})$ with a path-dependent constant independent of $k$. Take the limit in $j$ first, then $k\to\infty$. The lcm assertion follows since the extra loss divides the gcd with the adjoined product. This proves (12).

[OPEN] Neither (12) nor nonintegrality of all comparison starts is established unconditionally in general. Even the conditional result does not require any prime ever to be spent. Its proof fails for a moving uncapped alphabet at the finite-list and fixed-place steps.

## 5. Four-way adversarial gate

[PROVED — PAPER] Each column below tests a different input, not just the logical fact that the comparison is not a solution. The non-exclusion claims for numerical conditions are intentional.

| Mechanism | Pauzner $1/119$ | R4-P Theorem 5 | R5-O Theorem 5 | R6-O Theorem 5 |
|---|---|---|---|---|
| Theorem 1, sparse masks, (3) and §1.4 | Passes for its genuine rejected boundary $h=3$, since $s_i=1+1/m\le2<3$. The same height cost with shift three does not exclude a rational total. | Exact state and jump identity fail across each perturbed return, as computed below. Local signs and genuine separate starting blocks are insufficient. | Prefix products exist, but the prescribed phases give neither the real arguments nor the jumps. The error is a nonzero rational of known sign, not a missing valuation bound. | Strict extra conclusion about *values* and reduced combinations, even on a nonperiodic path. The numerical lcm law alone cannot imply it; see the example below. The exact polynomial transport is reused. |
| Theorem 2 and the two independent sign observations | Scalar exponent three holds also for either parity of this six-cycle by the same fee budget with $3$ in place of $2$. There is no index-5 sign code here. | The original 13-marker here is for cycle 0, not $u\bmod13$. Approximate returns do not supply the global product budget identity. The scalar conclusion alone is not an error detector. | In fact the scalar proof still works with the model's multiplicative transport, pairwise fresh factors off 3 and its growth. But $N$ cannot be identified with $u$ for the sign calculation. | Costs actual selected denominators instead of rejected lcms. It gives a new sharp rational approximation exponent but not a new minimum-seed bound. |
| Theorem 3 | Exactly the equality case in (10). Head one and the different residue class are indispensable. | The head word includes downward unpaid rows and no payments. There is no fixed positive increment to test. | The two formal increments are $17,35$. The cap would require $35<26$. Using the actual computed gaps instead also fails the hypotheses. | Independent restriction on allowable reset words using *loss of a base*, invisible in the lcm increment asymptotic. It adds no exclusion of index 5. |
| Theorem 4 and (11) | A positive comparison uses $3a_i-d_i$. Escape holds already in phase 6 after one step ($33/7$). The result where applicable is only non-spending, consistent with the six-cycle. | The first required transported congruence already fails modulo $B-5$. | The first required transported congruence fails modulo $B-9$. | Uses (7) of R6-O, but adds a distinct grid-height hypothesis and the two-coordinate curve exclusion. Only conditionally does it beat the old time horizon. |

[PROVED — PAPER] **Details on the benchmark.** Theorem 1 at modulus three uses shifts $h\ge3$; $h=2$ is not the rejected choice and would collide with zero at $m=1$. The unshifted sum corresponds to an excluded constant mask, not to any of the shifted sums. For (11) the only possible exception to the earlier multiplicity proof is $a=1$: its critical point $-1$ stays $-1$ through the unpaid steps, never equals $-(m+1)/2$ at $m=2,\ldots,6$, and maps to $-1/7$ on payment. Thus there is no second critical encounter. The fixed-place proof of R6-O Theorem 3 (fixed lookback, multiplicity at most two, [Hsia–Silverman Theorem 10](https://msp.org/pjm/2011/249-2/pjm-v249-n2-p04-p.pdf#page=14)) works here as well. The numerical separation would not entail termination.

[PROVED — PAPER] **Exact errors.** For R4-P use the first genuine eight rows from $B$ with return $R=\Phi(B)$. Replacing it by $R+hB^2$ changes the telescoping calculation by $8/R-8/(R+hB^2)>0$. With $\Phi=P/L$ as in R6-O, the new $L B_{\rm next}-P(5)$ is $25Lh\bmod(B-5)$, eventually nonzero since $h$ grows at most exponentially and $B$ doubly exponentially. For R5-O a 26-row with $\delta=26N-B-43$ gives
$$
 \frac{26}B-\frac1N-\frac{43}{BN}=\frac{\delta}{BN},\qquad
 26BN-9(9+43)\equiv9\delta\pmod{B-9}.
$$
The second error is strictly between zero and the modulus eventually by $\delta\asymp B^{15/16}$. The first is of order $B^{-17/16}$, not an arbitrarily high order error. These controls do not purport to prove algebraic dependence of either model's limits.

[PROVED — PAPER] **A test of the numerical lcm conclusion alone.** Take $X_0=4$, $X_{i+1}=X_i^2$, $n_i=X_i+3$. The odd $n_i-2=X_i+1$ are pairwise coprime. Every future actual $n_t$ is $4$ modulo $X_i+1$, and $n_i$ is $2$ there. For earlier $t<i$, a common divisor divides both $X_t+3$ and $3^{2^{i-t}}+1$. Splitting at $i/2$ shows that even after adjoining the whole actual product to any finite horizon $\ge i$, the incremental log is $\log X_i+O(2^{i/2})$. Yet
$$
 \sum_i\left(\frac1{n_i-2}+\frac1{n_i-4}\right)
 =2\sum_i\left(\frac1{X_i-1}-\frac1{X_{i+1}-1}\right)=2/3.
$$
So the no-hit log conclusion with its error, even in that enlarged form, does not suffice for Theorem 1. This is **not** a model of the exact R6 transport identities or of its separate $O(i)$ past-loss proof. In this example zero is totally ramified, unlike the simple zero in (4).

[EXACT COMPUTATION] From the lab root with assertions enabled:

    python3 -B theory-exploration/round7/r7-O/verify_r7_o.py

The script checks 43 genuine odd rows across five starts, including the 5024 excursion, the nine consecutive payments, cycle 0 and index 5. It checks individual transported residues, selected-denominator losses, the jump identity, the index-5 norm update, and at three starts the reciprocal-variable expansions through degree seven and a nine-column auxiliary null vector. The R4-P check uses the perturbation shape with $h=1$, not the infinite conjugacy. The R5-O check uses the first eligible progression term at $9\cdot5^{100}$, not an infinite existence test. The lcm-only model reaches a 1023-bit product. The verifier ends with `[EXACT COMPUTATION] PASS` and exit status zero. The finite computations do not validate the limit proofs or Vojta.

[PROVED — PAPER] **Provenance and boundaries.** R4-O and revised R5-O distinguish full integer transport from projected or balanced data. R6-O and its OX audit supply the returning-sign convention, the correct lookback for fixed-place estimates and the comparison identity. The read-only archive's `updates/2026-12-20/core-transcendence/STATUS.md` motivates high-order expansion and forcing a relation by height; its waves and critical-value count are not used as a black box. The December 20 dynamics2 and spectral reports separate expansive sign codes from critical trapping. The December 19 source inventory and December 22 carried-fee analysis distinguish exposure from erasure. The factorial-anchor result in note 01 has no such family of anchors here. The square-terminal constructions, lattice counts and determinant bounds in notes 02–05 do not count the rational prefixes on this path. No change of the finite minimum depth is needed.

## xhigh / Next-Step Recommendation

[OPEN] **No for a general escalation on the present evidence.** Theorem 1 pinpoints what a second global identity would buy: even a single nonzero polynomial relation among $C_2,S_{2,1},U$ would contradict infinite survival. Telescoping the actual sum does not give one. For a narrower counterexample search, the next test is whether the compulsory equal-order erasures in (10) admit a closed return with raw increment one, allowing square fees. The row $97/581$ prevents simply banning the local erasure. For the gcd route, removing Vojta would still leave the absence of compulsory spending.

## Mechanism Classification

[PROVED — PAPER] **Self-developed here, without a priority claim:** the negative-preimage test for simultaneous product and sum relations, finite leading-monomial descent across moving anchors, and deletion of sparse jump directions by specialization and differentiation. The reset descent applies an existing valuation fact to a variable-length family, not a new general prime-inventory theorem.

[PROVED — PAPER] **Natural applications and reorganizations:** the parity denominator estimate and rational spacing in Theorem 2; using the two local sign streams as masks; the fixed-place exclusion of curves in (11). The height-forcing idea has an archive antecedent. No new local sign tree, Roth theorem or minimum certificate is claimed.

[CONDITIONAL] The grid bound is an application of the existing conjectural blowup method. Its use at two different cuts of a nonautonomous path and the escape test are the adaptations here.

## Handoff Candidates

1. [PROVED — PAPER] **Theorem 1 first.** Independently check the order at zero in (5), absence of interfering divisors on the negative backward tree, normalization after elimination, and the transverse specialization when the masks have unbounded gaps. Try the actual telescoping pole as a negative control.
2. [PROVED — PAPER] **Theorems 2 and 3.** Verify the $G^2$ loss with tied sources and the first-payment argument when no fee prime is known to recur. Compare $1/119$ with the local $49$-fee erasure.
3. [CONDITIONAL] **Theorem 4.** Audit the reduced grid, the constant independent of $k$, and the order of limits separately from the unconditional exceptional-curve lemma. Do not record (12) as an unconditional extension of R6-O.


## Post-Audit Revision Log (R7-RT-GOX)

- **O1.** Used degree doubling to justify rational constant coefficients of $H(W)$ after trimming.
- **O2.** Fixed the blowup by recurring word pair and checked the ample normal-crossing hypothesis via Bertini.
