SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


# R81-X | Endpoint chains, rational rays, and a quadratic resonance

**Paper argument only. No resolution of Erdős #282.** This concerns the original distinct-root square greedy rule. For a small positive input y its first root is $n=\lceil y^{-1/2}\rceil$, its new value $y-n^{-2}$, and all subsequent choices are ordinary too. Use $N(y)$ for the last root if finite, $+\infty$ otherwise. Put
$$
 \Delta_a=a^{-2}-(a+1)^{-2},\qquad
 H(T)=T^{(\log\log T)^{1/4}},\qquad W=\log T .
$$

**Theorem.** Consider any one of the following integer-parameter families $y_t$:

1. $x/t^2$ for **every fixed** positive rational x. Omit those t for which $t/\sqrt x$ is already an integer, exactly the one-term cases.
2. $\Delta_{P(t)}$ for **every fixed** integer-valued polynomial P in $\mathbb Q[t]$ of degree one or two with positive leading coefficient. More generally P may be of any odd positive degree or of even degree with twice its leading coefficient not a rational square.
3. $\Delta_{A(B(t))}$ where A is quadratic as in 2 and B is integer-valued of odd positive degree with positive leading coefficient. No extra exclusions are made.

Uniformly over integer intervals $J\subset[T,2T]$ of length at least $T^{3/5}$,
$$
 \#\{t\in J:N(y_t)\le H(T)\}\ll |J|\exp(-\sqrt W).
 \tag{1}
$$
The omitted one-term cases in 1 are not counted on either side as exceptions. For each fixed C, replacing $H(T)$ by $T^C$ gives $\ll_C |J| T^{-\epsilon_C}$ for some $\epsilon_C>0$. Constants may depend on the family. These are thin curves of input rationals; an exceptional-set estimate for each denominator grid alone need not imply anything here.

**Relevance of endpoints.** There is an exact reformulation using an auxiliary map with digit $\lfloor y^{-1/2}\rfloor+1$ (strictly smaller reciprocal square), **not** a claim about solving a variant. Starting at $1/a^2$ for $a\ge5$, the next state is $\Delta_a$. Thereafter, until the next exact reciprocal square, every digit equals the original ordinary greedy digit. Thus the next reciprocal-square state is exactly $1/f(a)^2$ with $f(a)=N(\Delta_a)$, when finite; otherwise $\Delta_a$ is a counterexample to the original problem. If all original rational inputs terminate then every endpoint has an infinite forward chain of finite successors. Indeed $f(a)>a$ since $\Delta_a<(a+1)^{-2}$. More generally, universal termination is equivalent to infinitely many reciprocal-square hits on **every** such strict orbit from a rational $0<y\le1/25$: if hits stop one has an original rational infinite suffix, and any original infinite rational word eventually enters this range without equality (see [R80 §1](../../round80/r80-X/report.md)). Assertion (1) rules out short returns on most of the indicated endpoint labels. It does not exclude a sparse exceptional chain or indefinitely many very large finite returns.

## 1. Two entrance estimates

For the first tested coordinate $X(t)$ take either

* **H:** $X(t)=\lambda t^{D+1/2}(1+O(t^{-1}))$ with fixed integer $D\ge1$ and $\lambda>0$;
* **I:** $X(t)=F(t)+O(t^{-1})$ where F is a real polynomial of degree $D\ge1$ with positive **quadratic irrational** leading coefficient $\lambda$.

Require holomorphic expansions at infinity in each case (after taking out the displayed half-power if needed, in the slit right half-plane). A fixed progression of t may first be selected; in that case write $t=b+mw$ with fixed positive m and use w in place of t, with its new leading coefficient. This preserves the hypotheses. At tested integers the coordinate is the actual inverse square root of a positive rational remainder. There is no constraint on the other coefficients of F. In both cases (1) and its fixed-C version hold, counting from this coordinate. A stronger form will be useful:

*After the entrance transformations, with r maximal as in §2, let the next r ordinary roots be $n_1,\ldots,n_r$, padded by zero if necessary. On each progression in J the vector $(w,n_1,\ldots,n_r)$ modulo any specified $b_0\le\exp(W^{0.75})$ has total variation distance at most $\exp(-W^{0.78})$ from uniform.* This is one modulus at a time, not all moduli jointly.

For clarity we give the additional estimates needed to transfer the [R80 comparison argument](../../round80/r80-X/report.md), including the unsmoothed survival and smoothed [residue](../../round80/r80-X/joint.md) versions. The new issue is case I: the highest Taylor coefficient can be **constant**, so a mean-square argument over the parameter alone fails. In the following, the parameter interval contains $M\gg T^{3/5}$ integers and lies between fixed positive constant multiples of T. Use $\alpha_i=X^{(i)}/i!$.

### H

The fixed-order estimates of [R80 mean §3](../../round80/r80-X/mean.md) apply with $R=T$ and constants depending on the family: $\alpha_{D+1}\asymp T^{-1/2}$ in magnitude by the nonzero binomial coefficient, and the holomorphic upper bound holds on a fixed relative neighborhood with size $O(T^{D+1/2})$. For a nonzero integral frequency vector of size at most $T^\kappa$ for sufficiently small fixed $\kappa>0$, the normalized sum of $e(\sum_{i=0}^D m_i\alpha_i)$ is $O(T^{-c})$ for some fixed $c>0$. Indeed with d as in that proof use its block lengths for $d\ge2$ ($\le T^{1/3}$), and for $d=1$ use length $\lfloor T^{11/20}\rfloor$: the linear sum saves $T^{1/20-\kappa}$, its Taylor error is $O(T^{-2/5+\kappa})$, and the incomplete block is $O(T^{-1/20})$ in proportion. All powers may be reduced to absorb constants. For the single term $m_0=l/b_0$, $1\le |l|\le T^\kappa$, the same bound holds even adding any real linear phase: the top degree of the Taylor block is $D+1\ge2$ and $b_0=T^{o(1)}$ does not alter the coefficient margins.

### I

We record an elementary fixed-degree estimate. For a polynomial of degree $k\ge1$ with leading coefficient $m\lambda/b$, where $m\ne0$ is integral, b a positive integer and $|m|b\le L^{1/4}$, its normalized sum on any L consecutive integers is $O_{\lambda,k}(L^{-c_k})$, uniformly in all lower coefficients, for some $c_k>0$. The quadratic minimal polynomial gives $\|j\lambda\|\gg_\lambda 1/|j|$ for integral $j\ne0$ by evaluating it at the nearest fraction. Hence
$$ \|k!m j\lambda/b\|\gg_{\lambda,k}(|m|b|j|)^{-1}. $$
For $k=1$ use a geometric sum. Otherwise square the normalized sum and group pairs by their difference; apply Cauchy and repeat on each differenced polynomial $k-1$ times in total. The $2^{k-1}$-st power of the normalized sum in magnitude is at most
$$
 C_k\left(L^{-1}+L^{-k}
 \sum_{1\le h_1,\ldots,h_{k-1}<L}
 \min(L,\|k!m\lambda h_1\cdots h_{k-1}/b\|^{-1})\right).
$$
Zero shifts cost $O_k(1/L)$; negative shifts can be reflected since only the absolute linear-sum bound remains. Group the products $j\le L^{k-1}$ using the fixed-order divisor bound $O_k(L^{1/8})$. The residues are separated from zero and each other by $\gg (|m|b L^{k-1})^{-1}$, so their sum of inverse distances is $O(|m|b L^{k-1}\log(2L))$. This proves the estimate.

In particular the single-coordinate sums for $l X(w)/b_0$ have a fixed power saving for $1\le |l|\le T^\kappa$, including an added linear phase $j w/b_0$ with integral j. If $D=1$, use $\|(l\lambda+j)/b_0\|\ge\|l\lambda\|/b_0$ directly. The remainder in X contributes $O(T^{-1+\kappa})$. This suffices for both the initial offset and initial joint residue tests.


## 2. The comparison at the entrance

Use the symbols $\delta,M_0,Y',R',L$ for a dyadic offset, a dyadic X-scale, the next phase amplitude, its radius, and its comparison length, respectively. Write $d_0=b_0$ in the residue proof and $d_0=1$ in the survival proof. Take $H_0=\lfloor T^\tau\rfloor$, $F_0=\lfloor H_0^{1/10}\rfloor$ with $\tau>0$ sufficiently small depending only on the fixed family; use shifts $h=d_0 v\le H_0$. For any nonzero integer vector $(l_1,\ldots,l_D)$ of size at most $F_0$, the mean absolute value over w of the h-average of
$$
 e\!\left(\sum_{i=1}^D l_i h^i\alpha_i(w)/d_0\right)
$$
is $O(T^{-c_*})$ for some fixed $c_*>0$.

In H this follows by expanding the mean square and applying §1 to the off-diagonal multipliers $l_i(h^i-\tilde h^i)/d_0$, integral of size $\le T^\kappa$ when $\tau$ is sufficiently small. In I, replace derivatives by those of F, at cost $O(T^{-1} F_0 H_0^D)$ by Cauchy. If the least nonzero index i is below D, use the same mean square: the off-diagonal phase polynomial in w has degree $D-i$ with leading coefficient
$$
 \lambda {D\choose i} l_i(h^i-\tilde h^i)/d_0 .
$$
The multiplier of $\lambda$ is a nonzero integer of magnitude $\le M^{1/4}$. Otherwise only index D occurs. Average **directly in v** using the fixed-degree bound with leading coefficient $\lambda l_D d_0^{D-1}$ and length $\lfloor H_0/d_0\rfloor$. The multiplier satisfies the required quarter-power bound since $d_0=T^{o(1)}$. This treats the constant top coefficient without any averaging claim about its distribution in w.

Choose a fixed $\beta>0$ so small that $100\beta<\min(c_*,\tau/10,c)$, where c is also reduced to cover the single-coordinate savings in both cases. Use $\sigma_0=\beta/(100(D+1))$. In the survival proof discard offsets $\theta=\lceil X\rceil-X<2T^{-\sigma_0}$; in the residue proof discard $\theta<2\eta$ where $\eta=\exp(-W^{0.8})$. The single-coordinate estimate and the triangular majorant or smoothed interval of [R80 §§2, joint §1](../../round80/r80-X/joint.md) give respective costs $O(T^{-\sigma_0})$ and $O(\eta)$ in proportion. They also give the one-letter bound
$$
 \Pr(w\equiv a,\ \lceil X(w)\rceil\equiv b\bmod b_0)
 \le b_0^{-2}+O(\eta)
$$
by orthogonality in w and smoothing $X/b_0$ in the circle interval $((b-1)/b_0,b/b_0]$. The extra linear phase is precisely $j w/b_0$.

Form the dyadic groups as in R80, $\delta\le\theta<2\delta$ and $M_0\le X<2M_0$, allowing shifted dyadic X-bands in the residue proof. Choose a **fixed** $D'$ sufficiently large, with
$$
 Y'=M_0^{3/2}\delta^{-1/2},\qquad R'=(Y')^{1/(D'+1/2)},\qquad
 0<c_1\le\frac{\log R'}{\log T}\le \frac{\beta}{100(D+1)^2}.
$$
This is possible as $X\asymp T^p$ for fixed $p\ge1$ and $\delta\ge T^{-\sigma_0}$ for large T. Use the centered errors $c_i$ of $h^i\alpha_i$ modulo $d_0$ and mark
$$
 -2\delta/R'\le c_1^{\rm mark}\le-\delta/R',
 \qquad |c_i|\le\delta(R')^{-2i}\quad (2\le i\le D).
$$
Here $c_1^{\rm mark}$ denotes the first error, not the lower bound on the radius exponent. The volume in the unit torus after division by $d_0$ is at least $T^{-\beta}$, since its loss in base-T log is at most $D\sigma_0+D(D+1)\log R'/\log T+o(1)$.

The mark comparison now has power-saving margins. In the survival proof use the triangular minorant and majorant of [R80 §2](../../round80/r80-X/report.md). For the residue proof use the expanded/contracted interval convolutions of [R80 joint §1](../../round80/r80-X/joint.md) with relative width $\eta$. At each side of length b the Fourier tail beyond $F_0$ is $O((\eta b F_0)^{-1})$ and the absolute coefficient sum is $O(1+\log(1/\eta))$ for the latter smoothing; the former has smaller bounds up to constants. Thus the h-average differs from its integral in mean absolute value by $O(T^{-20\beta})$ for each product test. Removing a set of relative size $O(T^{-10\beta})$ per group leaves the stated R80 mark counts, with relative error $O_D(\eta)$ for the residue comparison and constant-factor bounds for survival. Even the trivial shift counts on the removed translated bases cost only $O(T^{-9\beta})$ after division by the mark volume.

Here are details ensuring that the following stage **really is** in the R80 class. Use $L=\lfloor R'/200\rfloor$ in the survival proof and $L=\lfloor\eta^2 R'\rfloor$ for residues. Boundary removals of $2H_0 L$ cost $O(T^{-1/2})$ in proportion (take $\tau<1/100$). On $|z|\le R'/20$, translating back $j h$ with $1\le j\le L$, the ceiling polynomial is
$$
 P_*(z)=\lceil X(w)\rceil+
 \sum_{i=1}^D(h^i\alpha_i(w)-c_i)(z-j)^i .
$$
For $X_*(z)=X(w-jh+hz)$ its difference $P_*(z)-X_*(z)$ equals $\theta(w)-\sum c_i(z-j)^i+O(T^{-1/3})$. In H this follows from the Cauchy Taylor error $O(T^{-1/2}(H_0R')^{D+1})$; in I the polynomial part is exact and the remainder $O(1/T)$ by Cauchy. The sign of the linear term makes the difference increasing on $[0,j]$, so at zero the actual ceiling is $P_*(0)$ too. The errors in positive degrees at zero are the translated errors plus $O(T^{-1/3}(20/R')^i)$; higher marked terms affect the widths by $O_D(1/R')$. These are inside the outer marks, including the $\eta$ margins, and all coefficients of positive degree of $P_*$ are divisible by $d_0$. Hence the translated base and shift determine $P_*$ uniquely.

As $X_*(R'v)/X_*(0)=1+O(T^{-1/2})$ for $|v|\le1/20$, the phase on this disk for the next coordinate, defined by the analytic expression $(X_*^{-2}-P_*^{-2})^{-1/2}$ with the positive real branch, after division by $Y'$ equals
$$
 B(t_0+\xi v)^{-1/2}+O(1/R'),
 \qquad 0.65\le B\le2.1,\quad 0.9\le t_0\le2,\quad 1/2\le\xi\le3 .
$$
This follows by applying the identity of R80 (4) with offset $P_*-X_*$. The phase agrees with the actual transition at the target j. Thus all the derivative lower bounds through $2D'+2$ in [R80 boost §2](../../round80/r80-X/boost.md) hold by its Cauchy argument, for the shortened interval too.

Counting triples (target, shift, j) as in R80 bounds the survival failure fraction by $O(W)(T^{-\sigma_0}+E)$ with E the supremal next-interval failure fraction. For the residue proof the two initial letters agree modulo $b_0$ at target and translated base. The mark counts have relative ratio $1+O_D(\eta)$, and possible multiple counting across bands costs $O(\eta W)$ by the offset estimate and averaging the common $\log M_0$-shift as in R80 joint §1. Thus the fixed-string upper bound is $(b_0^{-2}+O(\eta))$ times the next-string supremum plus $O(\eta W^3)$. No equality of actual branch decisions away from the target j is required.

Now use the R80 results from this next interval onwards, with $u_1=D'+c_0$, $u_{i+1}=\lceil u_i^{101/20}\rceil$. Test r roots including the entrance, r maximal with $u_{r-1}\le W^{1/500}$. We have $\log R_i\gg W/u_i$ as the amplitude starts at least a fixed power of T and never decreases; all upper bounds used in R80 are unchanged up to fixed factors. The cumulative survival failure is $O(\exp(-\sqrt W))$ by R80 (7)–(8) with the improved parameters, or a fixed power saving for fixed r. The residue bound on each string is $b_0^{-r-1}+O(r\eta W^3)$, so summing the positive excess proves the claimed total variation bound. As $(3/2)^r\asymp(\log W)^{\log(3/2)/\log(101/20)}$ with exponent strictly larger than $1/4$, ordinary growth $n_{\rm next}>n^{3/2}/2$ gives a root above $H(T)$ **within** the r tested roots upon survival. A sufficiently large fixed r suffices for fixed C.


## 3. Entering from actual rational inputs

For $y=x/t^2$ with $\sqrt x$ irrational, the coordinate $t/\sqrt x$ is I of degree one. If $\sqrt x$ is rational, the offset c of this coordinate is constant on each of finitely many progressions. Delete the cases $c=0$ as stipulated. On the others, substitute the exact first root $t/\sqrt x+c$ into R80 (4): the next coordinate is H with exponent $3/2$.

For $\Delta_{P(t)}$ put $u=2P(t)+1$. Then the coordinate is exactly
$$ X=\frac{u^2-1}{4\sqrt u}. $$
Odd degree of P gives H. Even degree with twice the leading coefficient nonsquare gives I by the Laurent expansion (the leading coefficient is the cube of a quadratic irrational square root divided by four).

For a quadratic $A(z)$ left over, write
$$
 2A(z)+1=s^2 (z+c)^2+b,\qquad s,c,b\in\mathbb Q,\quad s>0.
$$
Put $v=s(z+c)$ and $z=t$ or $B(t)$ as appropriate. On large positive v,
$$
 X=\frac{v^3}{4}+\frac{3bv}{8}+\frac{3b^2-8}{32v}+O(v^{-3}). \tag{2}
$$
Write $F=v^3/4+3bv/8$ and split t into finitely many progressions so the fractional part of F is constant. Since $3b^2\ne8$ for rational b, on each progression there are just two cases.

* If F is nonintegral or if $3b^2>8$ and F is integral, then the first offset tends to a strictly positive constant (possibly 1). The root is F plus a fixed rational constant, and the next coordinate is H with exponent $9\deg(z)/2$, since $\deg(z)$ is odd.
* If F is integral and $3b^2<8$, then the first root is F itself and the offset is $(8-3b^2)/(32v)+O(v^{-3})$. Hence the next coordinate has a Laurent expansion with leading term
$$
 \frac{v^5}{2\sqrt{8-3b^2}} . \tag{3}
$$
It is I, **not** another rational polynomial resonance. In fact $d^2+3b^2=8$ has no rational solution: clearing to a primitive triple gives $D^2+3B^2=8C^2$, forcing $3\mid D,C$ modulo 3 and then $3\mid B$.

The expansions are holomorphic outside a fixed disk on the indicated branch: all come from a fixed polynomial or rational function times a power and an analytic square root with nonzero limiting argument. These cases cover all inputs in the theorem. The testing starts at the entrance phase, not at any deliberately peeled deterministic root.

## 4. Arithmetic obstruction to an unrestricted finite return

This consequence costs no uniformity in a moving family of polynomials. Outside $O(|J| W^{-1/50})$ labels in each family, omitting the stated one-term cases, there are simultaneously:

* at least $(\log W)/100$ private primes $p\equiv3\bmod4$ in $\exp(W^{0.55})<p\le\exp(W^{0.70})$ per tested root, each dividing it to order one, not dividing the input denominator, the peeled root if any, or any other tested root;
* at least that many such primes per positive remainder **after two or more tested roots**, each giving valuation exactly one there and zero at every other state from the entrance through the tested block, and dividing none of the input denominator or roots.

In particular every finite return requires at least two later occurrences per root prime after all r tests, with no bound assumed on later heights. The latter state witnesses also preclude one or two reciprocal squares as the entire continuation there. We do not require a state witness at a prescribed rational square input.

To see this, on each progression the entrance remainder is a fixed nonzero rational function $U(w)/V(w)$ with integer polynomial numerator and denominator. Include all polynomial denominators, the numerator, the original denominator and any deterministic peeled root in a nonzero product G after clearing fixed constants. For all sufficiently large p the condition $G(w)\not\equiv0\bmod p$ fails on $O(1)$ residues. In the uniform residue model modulo $p^2$ for $(w,n_1,\ldots,n_r)$ a root witness as in the first bullet (with this extra condition) therefore has probability $1/p+O(r/p^2)$.

For the second bullet consider the j-th post-test state with $2\le j\le r$. Fix a good w and impose that all tested roots are units. Their inverses modulo p are then independent uniform nonzero residues, say $a_i$. For any $C\ne0$ the number of solutions of $a^2+b^2=C$ with nonzero coordinates is $p+O(1)$: in $\mathbb F_{p^2}$ the norm has kernel of size $p+1$ since the multiplicative group is cyclic, and at most four solutions have a zero coordinate. For $C=0$ there are none. Conditioning on the first $j-2$ values leaves $C=U/V-\sum_{i\le j-2}a_i^2$ nonzero with probability $1-O(1/p)$ (for $j=2$ always, otherwise fix all but one). Thus the j-th state vanishes modulo p with probability $1/p+O(1/p^2)$. Simultaneous vanishing at any other state costs $O(1/p^2)$: a strictly earlier state of positive index vanishes with probability $O(1/p)$ by fixing all but one inverse, and its disjoint intervening sum vanishes with probability $O(1/p)$ likewise; use the same reasoning for a later index. The entrance is a unit. Finally the lift of the last involved root to $p^2$ makes the j-th value uniform among lifts of zero because the derivative of $-n_j^{-2}$ is a unit. This gives the second type probability $1/p+O(r/p^2)$.

Apply the even moment comparison of [R80 joint §2](../../round80/r80-X/joint.md): products of squares of at most $10\log W+2$ primes in the indicated interval lie below $\exp(W^{0.75})$, and the uniform model probabilities sum to $(0.075+o(1))\log W$ for each label. The total variation estimate above and the Chinese remainder theorem supply its moment hypotheses unchanged. The lower-tail bound is $W^{-0.029}$ per label, sufficient since $r=O(1+\log\log W)$. The actual tests survive outside the smaller exception in (1). At a root witness p, the highest positive p-order among **all** roots of a finite word must occur at least three times, since clearing its square would otherwise yield one or two nonzero squares summing to zero modulo p. This proves the return requirement even when the highest order increases later.

**Checks and limit.** Run python3 -B check.py in this directory with assertions enabled. It tests exact integer/rational identities and local finite-field counts, not limiting estimates. No estimate above forces one fixed rational input to remain nonterminal at every height.

