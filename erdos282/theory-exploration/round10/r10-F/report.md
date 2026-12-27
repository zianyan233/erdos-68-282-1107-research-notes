SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Task 059 · R10-F | Endpoint weights, relative slopes and Frobenius sections

## 1. Executive summary

[PROVED — PAPER] **F → A, full asymmetric class.** Instead of optimizing the next carry, put a positive weight on the *end* of a word. Return its low frequencies to the preceding time and its primitive frequencies to an earlier time, using the same prefix-match measure for both returns. The two costs need only fit a single pointwise budget **after** summing over time. At block base nine this gives the following upper bases, uniform over the structural branches in §2. An entry $L$ means $O(L^n)$ with fixed arity. The last row is proved in §3 including its finite integer inequalities.

| bound | $H_4$ | $H_6$ | $H_8$ | $A_9$ | $H_{10}$ |
|---|---:|---:|---:|---:|---:|
| [PROVED — PAPER] R8-A §5 (numerical benchmark) | — | — | 1.931 | 1.768 | 1.633 |
| [PROVED — PAPER] R9-F (7) | — | 2.240 | 1.823 | 1.675 | 1.550 |
| [PROVED — PAPER] here | 2.861 | 2.044 | **1.603** | **1.476** | **1.359** |

[PROVED — PAPER] **B, high energy.** Positive pressure forces coherent primitive increments at a fraction tending to one of intermediate cuts of long maximizing matches, in the order of limits of §4. At the same cut the relative slopes must lie in an explicit set of exponentially small counting fraction, even after all terminal sign windows are fixed. The exponent has a factor $k-1$, obtained by a tree of simultaneous pair tests, not one exceptional pair. At eight and ten the test can be imposed on *every* pair. This is a necessary resonance theorem, not a claim that slopes of constrained prefixes are independent.

[PROVED — PAPER] **B, Fourier failure.** For arbitrary finite-degree vector polynomials over $\mathbb F_p(t)$ on products of uniform and nonuniform independent digit streams as specified in §5, there is a terminating algebraic alternative. Either there is uniform power decay or a finite sequence of row operations and digit sections leaves only an additive function of biased variables in one output. In the latter case a bounded number of moving output digits witness failure. For all-Haar inputs the dichotomy includes arbitrary integral local-field coefficients. The test can give power when the entire formal Jacobian vanishes.

[PROVED — PAPER] **C, individual arithmetic.** The usable part at an individual seed is exact separation of signed sums, not a Fourier decay rate. On the unit-fee odd word, order-$d$ time differences have a compulsory $(d+1)$st power divisor, with an explicit next residue. This gives a simultaneous height budget for non-diagonal collisions. For square greedy a squarefree-part test on the seed tightens the congruence budget, and late root windows have a deterministic cutoff to the diagonal.

[OPEN] None of these proves $\Theta_9=1$, bounded $H_{10}$, or termination. The new bounds concern the unrestricted **asymmetric** class at nine. They do not improve R9-A's 1.326 or 1.109 on its smaller parameter families, or lower R9-F's smoothing endpoint 20. No claim about other current tracks is made.

[PROVED — PAPER] **Reading convention.** Each tag governs its paragraph, display, table entries or indented derivation through the next tag. “Paper” includes deductions using the exact inequalities identified below; it does not mean machine verification. All terminating decimals are rational. The archived comparisons are to round8/r8-F §§A–C, round8/r8-A §§2,5–6, round9/r9-F §§1,3–5, round9/r9-redteam/report_F probe 4, round9/r9-A §§1–4,7, round9/r9-O §4 and round9/r9-X setup, relative to theory-exploration. The arguments below do not require accepting the archived proofs.

## 2. A two-return inequality on the actual tree

### 2.1 Definitions

[PROVED — PAPER] Work on $\mathbb Z_3$ with levels modulo $q^n$, $q=9$ (not the residue field size), and $u=9d$ with $d$ a 3-adic unit. The law $\nu$ is the image of independent fair signs under the outermost-first branches
$$
 b_s(X)=s+uX+\tfrac{s}{2}u^2X^2+\sum_{j\ge3}c_{s,j}u^jX^j,\qquad c_{s,j}\in\mathbb Z_3 .
$$
An output $U$ is an integral restricted series (coefficients tend to zero) formally affine of unit slope modulo 9. If $W$ is a word, use its composition as a map, put $[F]=F-F(0)$ and $U:W=[U\circ W]/u^{|W|}$. Divided differences give exact contraction $9^{-1}$ per letter and isometry for $U$; here $|3|_3=1/3$. Substitution about the center shows that $U:W$ is an allowed output: the linear part stays a unit and each degree $i\ge2$ in a one-step update has a factor $u^{i-1}$. Indeed $b_s(X)-s$ is a series in $uX$ without constant term. Thus depth $n$ uses precisely $n$ letters for evaluation modulo $9^n$.

[PROVED — PAPER] Write $e_M(x)=\exp(2\pi i(x\bmod M)/M)$, $\widehat U_n(h)=\mathbb E e_{9^n}(hU(X))$ for $X\sim\nu$, and
$$
 H_k(n)=\sup_U\sum_{h\bmod9^n}|\widehat U_n(h)|^k .
$$
The shell of depth $n\ge1$ is $9\nmid h$, so it includes $3\mid h$, $9\nmid h$. For a signed tuple of $k$ outputs and a target $t$, $F_n$ is $9^n$ times the probability of $\sum_i\epsilon_i U_i(X_i)=t\bmod9^n$ on independent inputs. This is the count divided by $\beta_k^n$, $\beta_k=2^k/9$. The project's $A_9(n)$ is the supremum for nine positive signs over recurrent history tuples and targets (simultaneous limits of updates from identity with common lengths tending to infinity). All count upper bounds here apply even to arbitrary allowed starting outputs. Inversion and Hölder give $F_n\le H_k(n)$. For even $k=2r$, equality in the supremum is obtained by using the same output $r$ times on each side at zero, in the sense of suprema. This follows from $\sum_h e_M(hx)=M{\bf1}_{M\mid x}$ by the geometric sum. No reflection symmetry of the branches is needed.

### 2.2 The endpoint test

[PROVED — PAPER] Fix an even $k=2r$, a terminal memory $l\ge1$, a positive real function $f$ of the last $l$ signs, and $D\ge l$. Write $w$ for a history, $f(w)$ for the function of its ending, $Pf(w)=\frac12\sum_s f(ws)$. Define a second return from the **complex** suffix sums,
$$
 (G_D f(w))^k=
 \sum_{9\nmid h\bmod 9^D}
 \left|2^{-D}\sum_{|V|=D}f(wV)e_{9^D}\big(h(U:w)(V(0))\big)\right|^k . \tag{1}
$$
It uses the actual history at its input. It is not assumed order-preserving. More generally a positive homogeneous estimate of its right side may be used at the single test $f$. For $\lambda>1$ the sufficient condition is, uniformly in histories beyond some fixed length,
$$
 \frac{(Pf(w))^k}{\lambda}+\frac{(G_D f(w))^k}{\lambda^D}
 \ \le\ f(w)^k .                                                        \tag{2}
$$
Then the $k$-th moment is $O(\lambda^n)$; strict uniform slack gives even summability after discount by $\lambda^{-n}$. Uniformity in $U$ gives the same growth bound for $H_k$ (the summability assertion as stated is for each fixed $U$).

[PROVED — PAPER] **Proof.** With one fixed $U$, let $M_n(g)$ denote $9^n$ times the expectation on $k$ independent length-$n$ words of the signed match indicator ($r$ against $r$) times $\prod_i g(w_i)$. Here $g$ can depend on the full history. Inversion makes $M_n(f)$ a sum of $k$-th powers of absolute weighted transforms. Frequencies divisible by 9 give exactly $M_{n-1}(Pf)$, since the last sign disappears from the phase. For the remaining sum expose $n-D$ letters of each lane. Summing over lifts $h+9^D a$ forces **one** prefix match, with multiplier $9^{n-D}$. Indeed the suffix increment in the original output is divisible by $u^{n-D}$ and the sum in $a$ kills exactly incompatible centers. The remaining common phase has modulus one and the suffix frequencies are permuted by $d^{n-D}$. Applying Hölder only to this primitive sum gives
$$
 M_n(f)\le M_{n-1}(Pf)+M_{n-D}(G_D f).                                  \tag{3}
$$
No target digit was selected afresh, and the functions on the right live on different levels.

[PROVED — PAPER] Multiply (3) by $\lambda^{-n}$ and sum up to $N$. At a common earlier level $j$ the two incoming products, including their discounts, sum to at most
$$
 \prod_{i=1}^k
 \left(\lambda^{-1} (Pf(w_i))^k+\lambda^{-D}(G_D f(w_i))^k\right)^{1/k}
 \le \prod_i f(w_i)
$$
by Hölder on **two return times**. This is inside the *same* positive match integral $M_j$. Missing terms at the top cost nothing. Thus the right side is bounded by the partial sum up to $N-1$ plus bounded initial terms. Subtract to obtain $\lambda^{-N}M_N(f)\ll1$; a factor $<1$ in the product gives a bounded partial sum. Since $\min f>0$, $M_N(1)\le(\min f)^{-k}M_N(f)$. This proves (2). The proof works on any block tower with the same divisibility, unit rescaling, product extension and exact character lifting, with the corresponding level size in place of 9.

[PROVED — PAPER] **Why the comparison is strict.** At $f=1$ this is a maximum terminal-shell test with requirement $G_D(1)^k\le(\lambda-1)\lambda^{D-1}$. §3 exhibits actual histories violating that requirement at $D=5$ for both new low rates while (2) succeeds. In R8-F tangent transport and R9-F (1) a constant phase can be dropped before testing transported points. That procedure by itself does not implement (3): the lift phases here are needed to annihilate incompatible *joint* prefixes. In particular two point masses at distinct centers mod $9^{n-D}$ have zero lift cross term, whereas absolute values of the individual phases give the full lift cardinality. R9-A uses shell subtraction but its unweighted maximum is exactly the flat comparison above. These are comparisons of specific inequalities, not impossibility results for all refinements.

[PROVED — PAPER] **Boundary.** No fixed $D,l$ and strictly positive terminal-sign weight can give (2) at $\lambda=1$ in this class. At a minimizing ending, $Pf\ge f$ and every terminal state is attainable. The primitive cost is positive: the positive weighted suffix measure is not constant on the nine lifts of an occupied depth-$(D-1)$ point, since it occupies only two. Vanishing of all primitive coefficients would make it constant by inversion. Thus even optimizing this finite certificate does not resolve zero pressure. The unbounded-scale inverse below is a separate assertion.

[PROVED — PAPER] There is also a distinct obstruction in the R9-F relaxation. Suppose that at each node only the next sum residue is retained and the next higher digit can be picked separately there, common to immediate children. At nine let $W$ count compatible first columns, so $1\le W\le512$ by the ten possible plus counts modulo 9. Uniform higher choices make the expected sum of the child weights $W\,512/9$: each child sees a uniform next digit, even though siblings need not be independent. Three iterations give expectation $W(512/9)^3$, not an integer since $9^3>512$ and $512$ is coprime to 9. Some choices give a strictly larger integer, with a uniform multiplicative gain over the finitely many possible $W$. Repeat separately below every third level. This is exponential excess in the relaxed problem, not a lower bound for actual counts. The lift orthogonality in (3) cannot be justified by those independent higher choices.

## 3. C · F → A, a uniform certificate without symmetry

### 3.1 Reducing the five-place phase

[PROVED — PAPER] Use $l=2,D=5$. Set $C_a=c_{a,3}$ and $c=(C_+-C_-)/2\bmod9$. Simultaneously reflecting input and output replaces $b_a$ by $-b_{-a}(-X)$, negates $c$, and preserves the moment supremum by changing all signs and the initial output. We may therefore choose the representative $0\le c\le4$. In this orientation denote the last two past signs by $(t,s)$, older first. For calculation only, reflect once more if $s=-1$ so the innermost past sign is $+1$; actual future signs are $s(x,z,w,y,v)$ for new signs $(x,z,w,y,v)$. The weight in (1) is **$f(sy,sv)$**, not $f(y,v)$.

[PROVED — PAPER] Remove the derivative at zero of the current output by a unit dilation. Denote the resulting centered output in the new orientation by $Y$. Put $C_a=C_0+C_1a$ in this orientation (here $C_0$ is the average), so $C_1\equiv sc\bmod9$. The following expansion uses $u$-adic orders, not uniqueness of digits:
$$
 Y(X)=X+(u/2+u^2 A+u^3 B)X^2+(u^2 C_++u^3 E)X^3+u^3 J X^4
       \pmod {u^4},\qquad 2A\equiv st\bmod9 .
$$
In this formula coefficients of degree $\ge5$ start at order four. The output immediately before the final letter, say $I$, has $I''(1)/(2I'(1))\equiv u st/2\bmod u^2$: the previous letter gives the displayed quadratic term at order one, all older nonlinear corrections have coefficients divisible by 9 before substitution, and terms of degree $\ge3$ after that letter have order at least two. Taylor-expand $I$ at 1 in $b_+(X)-1$ and divide by $uI'(1)$. This gives the formula, including $J=c_{+,4}$ in this orientation. Any order-four contribution from $Y$ at precision five depends only on $x$.

[PROVED — PAPER] In a signed match of $r\le5$ terms on each side at depth four or five, the counts of $x=+1$ must agree, then those of $z=+1$ must agree: the first two places are $x+u(z+1/2)$, and the possible count differences have modulus below nine. At fixed margins remove all pure functions of $x$ and of $z$. The remaining atom divided by $u^2$, up to a common unit factor, is the following polynomial modulo $729$:
$$
 \begin{aligned}
 T={}&w+xz+u(y+xzw+xw+a xz)\\
    &+u^2\big(v+(zw+xz+x)y+g zw+(a+2g-4)xw+b xz\big),\\
 &a=s(c+t),\qquad g=sc+2,\qquad b\in\mathbb Z/9 .                         \tag{4}
 \end{aligned}
$$
Use modulus 81 at depth four. The value of $b$ is common to all atoms of one history. It is not a free variable per atom.

[PROVED — PAPER] **Derivation.** Write $D_x=c_{x,4}$ in the local orientation. Substitution of the inner letters gives the code value
$$
 \begin{aligned}
 X={}&x+u z+u^2(w+x/2)+u^3(y+z/2+xzw+C_x z)\\
    &+u^4\big(v+w/2+zwy+C_z w+x(1+zy)+3C_x w+D_x\big)\pmod {u^5}.
 \end{aligned}
$$
In $X^2$ the successive coefficients through degree three are $1,2xz,2xw+2,2xy+2xz+4zw+2xC_x z$; in $X^3$ through degree two they are $x,3z,3w+9x/2$; in $X^4$ the first correction is $4xz$. Thus the coefficient of $xz$ in the order-three output is $C_1+2A$. At order four the coefficients of $zw,xw,w$ are $C_1+2,3C_1+2A,L$ respectively, with $L=1/2+4C_0+3C_+$. Multiplying the divided atom by $1-u^2L$ removes $Lw$ and changes only the unspecified $xz$ coefficient at that order. Replacing $C_1+2A$ by $a$ at order three changes the same unspecified coefficient because $9/u$ is a unit. This proves (4) without any higher-jet assumption.

### 3.2 The precision loss when replacing the unit

[PROVED — PAPER] In the program $d$ is represented by $d_0\in\{1,2,4,5,7,8\}$ modulo 9. This is exact for $r\le4$, but needs an error term at five. For a signed difference let $T_0,T_1,T_2$ denote the differences of the three coefficients of (4) **divided by two** (integral since signs are odd). Modulo 81 the test is independent of the lift of $d$. For a match there, $9\mid T_0$; if $T_0=0$, then $9\mid T_1$, so the depth-five test is also unchanged. For $r\le4$, $|T_0|\le 2r<9$.

[PROVED — PAPER] For $r=5$ the only remaining possibilities are $T_0=\pm9$. At fixed margins $i,j$ of $x,z$, the plus count of $xz$ is $5-i-j+2h$, with $h$ the joint plus count. Its range has width at most four. Hence a difference of nine requires opposite constant $w$ columns and the two extreme $h$ values at $i,j\in\{2,3\}$. For each margin pair the two ordered multiplicities are 10 and 30, by counting arrangements of the four cells $(h,i-h,j-h,5-i-j+h)$. Including both orientations gives $2400$ assignments of the first three columns out of $2^{30}$. At the next column a prescribed sum residue has probability at most $252/1024$: the ten signed bits give a binomial count, and the two wrapped classes have total multiplicity only 11 each. The last column has the same bound conditionally. Thus the extra **positive** part of the weighted shell at the true unit is bounded by
$$
 9^5\,\frac{2400}{2^{30}}\left(\frac{252}{1024}\right)^2\max(f)^{10}
 <\frac{\max(f)^{10}}{120}.                                               \tag{5}
$$
Only the depth-five positive count needs this addition. This comparison neither splits a shell into two independently maximized counts nor discards matches of unequal marks.

### 3.3 Integer tables

[PROVED — PAPER] For each $r,c,d_0,t,s,b$ accumulate $r$ ordered copies of the 32 atoms (4), with weights $f(sy,sv)$, in bins $(i,j,T\bmod729)$ for the two margins and the **sum**, without division by two. Let $N$ be the sum of squared bin weights and $M$ the corresponding sum after folding the last index modulo 81. By inversion and the margin argument a bound for (1) is
$$
 B_f=\frac{9^4(9N-M)}{2^{10r}}+{\bf1}_{r=5}\frac{\max(f)^{10}}{120}.      \tag{6}
$$
The packed integer computation uses 64-bit slots; even the whole mass $(32\cdot200)^5$ is below $2^{64}$. Every shift and cyclic fold adds subsets of that mass, so there are no slot carries. The two three-way folds for modulus 81 add nine disjoint lifts. The verifier checks a separate direct ordered triple count and evaluates actual pasts and branches before any formal simplification.

[EXACT COMPUTATION] The following weights are in order $--,-+,+-,++$; each row uses a single $\lambda$ for all five systems of weights, one system per residue $c$. The verifier checks all $5\cdot6\cdot4\cdot9=1080$ tests per row. The final column is the ceiling of $10^9$ times the largest left side of (2) divided by $f(t,s)^k$, using (6) and $Pf(t,s)=(f(s,-1)+f(s,1))/2$.

| $k,\lambda$ | $c=0$ | $c=1$ | $c=2$ | $c=3$ | $c=4$ | ceiling |
|---|---|---|---|---|---|---:|
|4, 2.861|200 200 200 200|199 199 200 198|200 199 197 196|197 199 198 200|194 196 197 200|999539799|
|6, 2.044|200 200 200 200|197 197 200 197|200 196 194 191|195 198 197 200|191 194 195 200|999694129|
|8, 1.603|200 200 200 200|196 197 200 197|200 195 194 190|195 198 196 200|191 194 194 200|999354987|
|10, 1.359|200 200 200 200|197 198 200 198|200 196 195 191|196 199 197 200|193 196 195 200|998864848|

[EXACT COMPUTATION] A flat failure is realized with $d=1$, identity start, past $(+,-,-)$, $c_{a,3}=3+2a$, $c_{a,4}=8+2a$, $c_{a,5}=7-a$, higher terms zero. Direct derivative normalization gives $b=0$ in (4). At $f=1$ the actual primitive sums are
$$
 \frac{760862984013}{137438953472}\quad(k=8),\qquad
 \frac{271138902591393}{140737488355328}\quad(k=10).
$$
Both exceed $(\lambda-1)\lambda^4$ for the respective new rates. No lift allowance is used for this witness.

[PROVED — PAPER] This failure is not restricted to short initial histories: prepending arbitrary allowed histories to the same last three letters does not change the shell at depth five. Indeed after the three-letter contraction the centered, divided map is a unit multiple of the old three-letter output plus a quadratic term divisible by $9^4$ and higher terms divisible by $9^7$, by Taylor and the outer affine reduction. The square of the three-letter output after centering and dividing is constant modulo 9 on the code, so the correction is a common translation.

[PROVED — PAPER] Equation (2) now proves the four even rates. Cauchy–Schwarz gives $H_9(n)\le\sqrt{H_8(n)H_{10}(n)}$ and $1603\cdot1359=2178477<1476^2$. Thus $A_9(n)\ll1.476^n$. Ordered $r$-against-$r$ collision counts at one output are at most $2^{2rn}9^{-n}H_{2r}(n)$. These assertions concern all depths, not fits to the finite examples.

## 4. B → C · What positive pressure would force

### 4.1 A persistent relative-slope test

[PROVED — PAPER] Fix the branches and $k\in\{8,9,10\}$. Take any nonempty class of signed output tuples closed under all word updates, and allow all targets. Examples are the full class, actual histories and the simultaneous recurrent class (appending words preserves limits by substitution). Write $A_n=\sup F_n$ on this class, $P=\lim_n n^{-1}\log A_n$. The average over targets is one, and conditioning on prefixes gives $A_{m+n}\le A_m A_n$. Dividing into blocks of any fixed length and a remainder proves that the limit exists and equals the infimum. For all allowed tuples with $r$ signs on each side the even supremum is $H_{2r}$. A positive limsup exponent for any such signed energy forces $P>0$ for that full class. In the ninefold recurrent positive class $P=\log\Theta_9$.

[PROVED — PAPER] At a cut after $a$ letters $W_i$, use the current outputs $J_i=U_i:W_i$ and the actual residual $T=(t-\sum_i\epsilon_i U_i(W_i(0)))/u^a$. On a compatible prefix this is integral, and the next $j$-level condition is exactly the depth-$j$ condition for this state by substitution. Put $c_i=J_i'(0)$, $Y_i=[J_i]/c_i$. For $j\ge1$ write $a_{i,j}(h)=|\widehat{Y_i}_j(h)|$. For an edge $i b$ define the relative-slope test
$$
 R_{ib,j}(v)=\sum_{9\nmid h\bmod9^j} \big(a_{i,j}(h)a_{b,j}(vh)\big)^{k/2}.
                                                                            \tag{7}
$$
Signs and common units do not matter for (7). The functions $a_{i,j}$ use only the last $j$ input signs at cuts with at least $j$ past letters: if $V$ is this suffix, Taylor expansion of the older output gives $Y_i\equiv[V]/V'(0)\bmod9^j$. The slopes themselves still depend on the earlier past.

[PROVED — PAPER] **Inverse theorem.** Suppose $P>0$. For each $N$ take any starting tuple and target with normalized count $\exp(NP-o(N))$ (meaning logarithm $NP+o(N)$). Choose uniformly a compatible length-$N$ product word, then uniformly a cut from $0,\ldots,N-D$. Fix $0<\eta<1$ and $0<\delta<\eta P/4$. With probability tending to one, first in the lower limit $N\to\infty$, then as $D\to\infty$, there is **one** $j$ with $(1-\eta)D<j\le D$ such that
$$
 \begin{aligned}
 Z_j&=\sum_{9\nmid h}e_{9^j}(-hT)\prod_i\widehat{J_i}_j(\epsilon_i h)
                   \ \ge e^{(P-2\delta)D},\\
 \prod_{ib\in\mathcal T}R_{ib,j}(c_b/c_i)&\ \ge e^{(k-1)(P-2\delta)D}
                    \quad\text{for some spanning path }\mathcal T.         \tag{8}
 \end{aligned}
$$
Here and below frequencies at depth $j$ range modulo $9^j$. The signed sum is real. The path may be obtained by deleting one edge of **any prescribed** cyclic ordering. At even $k$ for the full signed class there is also the simultaneous conclusion for all pairs
$$
 \log R_{ib,j}(c_b/c_i)\ \ge (P-k\delta)D-o(D).                           \tag{9}
$$
(Taking $\delta<P/k$ makes $(P-k\delta)D-o(D)$ strictly positive for all sufficiently large $D$.) The same conclusion holds if $\limsup n^{-1}\log H_k(n)\le P$. No analogous identification of a restricted asymmetric count with its unrestricted moment is needed in (8).

[PROVED — PAPER] **Frequency of cuts.** Use natural logarithms for entropy. For any offset $0\le a<D$, split into initial $a$ columns, full $D$-blocks and a remainder. Conditional on the entire past, each block has entropy at most $\log(\beta_k^D F_D)$ at that actual state, since this is the logarithm of the number of locally allowed choices. The at most $2D$ discarded columns cost at most $2Dk\log2$. The whole word has entropy $N(\log\beta_k+P)+o(N)$. These facts follow by writing a word probability as the product of conditional probabilities and using concavity of log for the bound by log support size. Summing the $D$ inequalities counts each cut once, hence
$$
 \liminf_{N\to\infty}\mathbb E\,D^{-1}\log F_D\ \ge P .
$$
The integrand is at most $D^{-1}\log A_D=P+o_D(1)$. The probability of being below $P-\delta$ therefore tends to zero in the stated order. Initial cuts with fewer than $D$ past letters have vanishing probability. The argument also holds for any fixed finite list of diverging block lengths by a union bound with $N$ taken large first; this is not an interchange of limits.

[PROVED — PAPER] **Common phase.** Put $a=\lfloor(1-\eta)D\rfloor$. At a good cut $F_D\ge e^{(P-\delta)D}$, while $F_a\le e^{(1-\eta)PD+o(D)}$. For the *same* state and target, inversion gives $F_D-F_a=\sum_{j=a+1}^D Z_j$. Some $Z_j\ge F_D/(2D)$ for large $D$. In particular the large shell must pass a signed phase test, not just a support or variance test. In the sum of absolute products, use the $k$ edges of a cycle: each lane occurs twice, so Hölder gives the upper bound $\prod_{ib\in{\rm cycle}} R_{ib,j}^{1/k}$ at the actual ratios. Drop a smallest edge; the geometric mean cannot decrease. This proves (8). For any pair, Hölder instead gives $Z_j\le R_{ib,j}^{2/k} H_k(j)^{1-2/k}$, proving (9).

### 4.2 Counting the permitted slope tuples

[PROVED — PAPER] With any fixed $D$-windows, fix the residue class modulo 9 of each unit slope. Give each slope an independent uniform lift modulo $9^D$ as a **counting reference only**. Define
$$
 L_8=2.861,\quad L_9=2.861^{3/4}2.044^{1/4},\quad L_{10}=(2.861\cdot2.044)^{1/2}.
$$
The fraction of tuples passing even just the path test for some allowed $j$ is at most
$$
 C D\exp\left(-(k-1)D\big[P-2\delta+(1-\eta)\log(9/L_k^2)\big]\right).     \tag{10}
$$
All three logarithms are strictly positive. The constant is uniform in the windows, residue classes and $D$. Thus positive pressure forces an exponentially thin arithmetic constraint on the relative slopes at most cuts. For example the conditional Shannon entropy of the tuple of slopes modulo $9^D$ given the windows and slope residues, under the actual cut law, is at most
$$
 k(D-1)\log9-(k-1)D\big[P-2\delta+(1-\eta)\log(9/L_k^2)\big]+o(D)
$$
in the same iterated sense. A cut before the first $D$ symbols can be marked separately. To see the entropy bound, include the success bit (cost at most $\log 2$), use the cardinality bound on success and the full space on failure, and average. The failure probability tends to zero.

[PROVED — PAPER] **Proof of (10).** By §3 and Hölder interpolation between powers 4 and 6, $\sum_h a_{i,j}(h)^{k/2}\ll L_k^j$. A random relative unit in a specified coset modulo 9 moves each shell point over an orbit of size at least $9^{j-1}/3$: the stabilizer has at most three elements because the frequency has 3-adic order zero or one. Thus $\mathbb E R_{ib,j}\ll 27(L_k^2/9)^j$. On any tree the edge ratios are independent uniform lifts in their respective cosets: the root and oriented ratios bijectively recover all vertices, also after reduction to depth $j$. Markov's inequality for the product and a union over paths and depths prove (10). In particular $2.861^2<9$ and $2.861\cdot2.044<9$ suffice for all three strict gaps.

[PROVED — PAPER] **Benchmarks and failure boundary.** The one-digit fourth-moment charge $9(6/16)=27/8$ gives $(27/8)^2/9>1$ in the eight-lane edge test, so does not supply a strictly positive thinning term for arbitrarily small pressure. The new fourth moment does. Unconditioned slope convergence at fixed precision does not prove (10) under the match law, and (10) itself does not supply an upper probability there. In the flat model $b_s=s+9X$ outside the curved class, all ratios are one and an eight-lane equal-margin match has normalized mass $(9\binom84/2^8)^n$: each cut requires exactly equal sign counts and leaves zero carry. This includes paths with changing permutations. Conversely changing the target can reduce the count to one without changing the slopes: eight individual signs realize all residues at the first place but prescribing extremal plus count zero for the signed digits at every place leaves just one word at each level. Large unsigned overlaps alone do not force high counts for a specified target.

[PROVED — PAPER] **A non-diagonal check inside the curved class.** At the identity start modulo $9^2$, signs $(x,z)$ give $x+uz$. The two words $(+,+),(-,-)$ and the two words $(+,-),(-,+)$ have the same sum and different multisets. One can append identical lanes to both groups. The energy in the inverse counts all these collisions, not just equality of words after a fixed permutation.

[OPEN] To rule out positive pressure it would suffice to prevent concentration as in (8)–(10) under **near-maximizing constrained** paths. In particular, relative entropy $o(D)$ from the uniform lifts conditional on the windows and residues on such paths would contradict (10). There is no proof of that premise. At $P=0$ the subtraction of shorter depths need not leave an exponentially large positive shell; the inverse does not exclude subexponential divergence.

## 5. B · An algebraic inverse including inseparability

### 5.1 Class and alternative

[PROVED — PAPER] Let $K=\mathbb F_p((t))$, $\mathcal O=\mathbb F_p[[t]]$. For a vector law on $\mathcal O^b$, $B_n$ is the maximum modulus of the expectation of an additive character trivial on $t^n\mathcal O^b$ but not on $t^{n-1}\mathcal O^b$. Rajchman means $B_n\to0$, power means $B_n\le C e^{-\gamma n}$ for some $\gamma>0$. Use independent scalar streams $X_1,\ldots,X_m$, all digits independent. Some streams are Haar (uniform digits). For the others require each digit law to belong to a fixed finite set with at least two support points and **no zero Fourier coefficient** on $\mathbb F_p$. Call these biased. The choice of law can vary with time. Take a fixed vector polynomial $F$ with coefficients in $\mathcal O\cap\mathbb F_p(t)$, of arbitrary finite degree. For all-Haar inputs allow coefficients in all of $\mathcal O$.

[PROVED — PAPER] **Theorem.** The algorithm below terminates with exactly one of two outcomes.

1. [PROVED — PAPER] Full row rank at the terminal test. The law of $F(X)$ has power decay.
2. [PROVED — PAPER] A zero retained row. The law is not Rajchman. For rational coefficients a bounded number of output digits witness failure, at indices given by a fixed finite list of forms $p^a L+b$ with integer $b$ and $a\ge0$, as $L$ runs through all sufficiently large integers (combine repeated positions). For all-Haar inputs even with arbitrary coefficients, there are unbounded conductors with modulus one.

[PROVED — PAPER] Thus failure of power forces an exact additive relation after finitely many digit sections. With rational coefficients this is an effective test by polynomial arithmetic. With arbitrary coefficients it is algebraic, not a claim to decide equality of arbitrary infinite series computationally.

### 5.2 The array and termination

[PROVED — PAPER] Remove constants. In the rational case multiply the entire output first by a common nonzero polynomial clearing denominators, a unit at zero since all entries are integral. A nonzero monomial exponent vector is uniquely $p^r\alpha$ with some entry of $\alpha$ not divisible by $p$. Put all columns $(\alpha,r)$ with $\alpha=e_i$ for a biased variable into a separate additive remainder. This remainder is an $\mathbb F_p$-linear function of the biased streams. Retain all other columns, including the first powers of uniform variables. Write
$$
 P_i(X)=\sum_{\alpha,r} C_{i,\alpha,r}(t)\,(X^\alpha)^{p^r}
$$
for each retained row. Use linear algebra over $K$ (over $\mathbb F_p(t)$ in the rational case). Let $C^{(0)}$ be the $r=0$ submatrix. All tests use formal coefficients.

* [PROVED — PAPER] If the full array has dependent rows, replace one row by a nontrivial dependence with nonzero coefficient at that row and stop with a zero retained row. If $C^{(0)}$ has full row rank, stop at full rank.
* [PROVED — PAPER] Otherwise replace one row by a dependence of $C^{(0)}$, with a nonzero pivot coefficient. In **either** replacement clear denominators so that the matrix is integral, polynomial in the rational case, and invertible over $K$. Apply it also to the additive remainder. All exponents of the new retained row are divisible by $p$.
* [PROVED — PAPER] In the nonterminal case replace this one output by the $p$ digit sections
$$
 \mathcal S_a\left(\sum_{j\ge0} z_j t^j\right)=\sum_{j\ge0}z_{pj+a}t^j,\qquad 0\le a<p .
$$
Since $\mathcal S_a(cZ^p)=(\mathcal S_a c)Z$, each retained column of this row drops one Frobenius level. The additive remainder remains continuous and additive but need not be polynomial in the original variables. Continue.

[PROVED — PAPER] Include all possible smaller levels for each initially retained $\alpha$. Their total number $M$ is finite and never increases. Every nonterminal pass increases the row count by $p-1$. More than $M$ rows force a dependence. This proves termination, also when no columns are retained. On the **ambient outputs** the transformation ignoring constants is injective and maps every ball at zero onto a subgroup containing a ball. Indeed an integral matrix invertible over $K$ maps the depth-$j$ ball over a ball of depth $j+C$ by bounding its inverse, and the sections on one row make an additive homeomorphism onto $p$ streams whose image of the depth-$j$ ball contains the depth-$j$ ball. Compose these assertions.

### 5.3 Why the rank outcome gives power

[PROVED — PAPER] **Small values.** For each fixed degree bound $E\ge1$ and number of streams there are $C,\gamma>0$ such that any integral polynomial $Q$ of degree at most $E$ with some unit coefficient satisfies
$$
                   \Pr\big(v_t Q(X)\ge h\big)\le C e^{-\gamma h}.          \tag{11}
$$
In one variable put $a=\lceil h/E\rceil$. If the small-value set met $E+1$ different residues modulo $t^a$, interpolate at representatives in the set. Each Lagrange denominator has order at most $E(a-1)<h$ and the numerators are integral polynomials. All coefficients would be divisible by $t$. Thus at most $E$ balls occur, each of mass at most $\rho^a$ with a common $\rho<1$ by the digit hypotheses. In several variables choose a coefficient polynomial in the other variables with some unit coefficient. Except on an exponentially small set by induction it has order below $\lceil h/2\rceil$. Fix those variables and divide the resulting univariate polynomial by its content power of $t$. At least $\lfloor h/2\rfloor$ digits remain, so independence gives (11). A bounded initial content costs only a constant factor.

[PROVED — PAPER] At a full-rank stop the output is $P(X)+L(X_{\rm biased})$ plus constants, where $L$ is continuous and additive. Every primitive character has the form
$$
 \exp\big(2\pi i\, [t^{n-1}](h\cdot Z)/p\big)
$$
with a primitive vector $h$ modulo $t^n$ (reverse the digit coefficients and identify field elements with residues). The $r=0$ coefficients of $hP$ include one of bounded order independently of $h,n$: invert a fixed nonsingular minor. If this coefficient is nonlinear, some partial derivative contains a nonconstant term of that order. No other monomial in the same derivative gives that term. If it is linear, the variable must be Haar and the derivative has a constant term of bounded order. Higher Frobenius levels have zero derivative. Thus in some coordinate $i$, $\partial_i(hP)$ retains bounded content even after adding **any** constant when $i$ is biased; when it is uniform, no such shift is needed.

[PROVED — PAPER] Reveal the first $a=\lceil n/2\rceil$ digits of each stream, with truncation $x$. On the next $m'=n-a$ digits the polynomial phase is exactly linear since $2a\ge n$. The additive remainder contributes fixed digit twists only on biased streams, independently of $x$. A character composed with an additive map is a linear digit functional of finite support: continuity gives a finite quotient and additivity gives $\mathbb F_p$-linearity. In the selected coordinate the $m'$ twists are the reversed digits of $\partial_i(hP)(x)$ modulo $t^{m'}$ plus a fixed vector. The derivative may equally be evaluated at $X$ at this precision.

[PROVED — PAPER] For a Haar variable, nonzero twist gives zero and the probability of the zero vector is exponentially small by (11). For a biased variable (11) applies to any prescribed twist vector by subtracting a constant from the derivative. The number of vectors with at most $\varepsilon m'$ nonzero entries is at most
$$
 [z^{-\varepsilon}(1+(p-1)z)]^{m'}\qquad (0<z<1),
$$
by weighting each vector by $z$ to its support size. Choose $z$ small, then $\varepsilon>0$ small so this cost is below the exponential saving in (11). Outside that exceptional set the conditional modulus is at most $\theta^{\varepsilon m'}$ for a fixed $\theta<1$: a nontrivial digit character is injective on $\mathbb F_p$ and each law charges two different digits. The other independent twists only decrease the modulus. Averaging proves power at the terminal output.

[PROVED — PAPER] To recover power before a row operation $A$, express a character on the original output space at depth $n$ as a character of $AZ$ via $A^{-1}$. Coefficient extraction is well-defined on Laurent series and needs at most $n+C$ places of $AZ$ for a fixed $C$. Its conductor cannot be below $n$ because $A$ is integral. Before a section operation an original primitive digit at index $n-1$ has new index at least $\lfloor(n-1)/p\rfloor$, with no cancellation since sections partition digits. Finitely many operations leave at least a fixed positive fraction of the depth up to constants. This proves the power assertion for $F$ itself.

### 5.4 Why the other outcome forces arithmetic resonance

[PROVED — PAPER] At a zero retained row read digit $L$ of that output. Pull the test back through the ambient operations. Its conductor tends to infinity: for any fixed input depth $j$, the image of that ambient depth-$j$ ball contains a ball, on which this test is nonconstant for all sufficiently large $L$. Over rational coefficients, reversing a section sends an index $i$ to $pi+a$; reversing a polynomial matrix duplicates and shifts indices by a bounded finite list. Thus the pulled-back test is a bounded packet of digits of the claimed form. The same rules applied to the discarded additive part, including $X_i^{p^r}$ which selects at most one input digit per requested place, leave boundedly many biased digit tests. Each nonzero test has modulus bounded **below** by a common $\xi>0$ by hypothesis. After collecting equal positions and using independence, the modulus is at least $\xi^C$ for fixed $C$. Constants contribute only a phase. For all-Haar inputs the remainder is zero, so modulus one follows without rationality. This proves the dichotomy and shows why different valid pivots cannot change the verdict.

### 5.5 Stress tests and boundaries

[PROVED — PAPER] **Inseparability.** On one Haar stream $X^p$ misses every digit outside one congruence class; a zero section gives modulus one at unbounded conductors. On $p$ independent Haar inputs, $\sum_{a=0}^{p-1}t^a X_a^p$ has the same zero Jacobian but its sections are the individual streams, so the output is Haar. For the vector $(X,X^p)$ the second coordinate has zero sections; its nonzero section also duplicates $X$. Single-coordinate derivatives do not decide the question.

[PROVED — PAPER] **Entry switch with no derivative dispersion.** Over $\mathbb F_2[[t]]$ take independent Haar $X,Y,Z$ and biased $E$ with mean digit sign $1/2$. Hold fixed the digit-appending branches on these four streams. Observe either $E$ alone, or the last coordinate after a triangular polynomial change adding
$$
 t\big((X^3Y^3)^2+t(X^3Z^3)^2\big)                                      \tag{12}
$$
to $E$. The first law has $B_n=1/2$ for all $n$. The second has power: the odd section gives retained part $X^3Y^3$, the even section $tX^3Z^3$, independent rows of $C^{(0)}$ over $K$. This also works keeping the first three coordinates since their linear columns are distinct. The derivative of the observed last coordinate is the same constant row before and after the switch, so every comparison of this row on equal-length prefix derivatives is zero. Neither R8-F's separated-row condition nor a saving from R9-F's derivative-difference score can give this estimate. R9-F's mixed-characteristic analytic-image converse does not apply. The assertion here does not require recasting digit phases as bilinear forms.

[PROVED — PAPER] **Cross-index cancellation.** Replace $Z$ by $Y$ in (12). The two sections now have dependent rows. Reading digits $2L+1$ and $2L+2$ together cancels the nonlinear part exactly, leaving modulus $1/4$. This is a moving two-digit witness. For another type of collision, outputs $X^3,(X^3)^2$ admit a relation between digits $L$ and $2L$, not just nearby indices.

[EXACT COMPUTATION] For scalar (12) the complete primitive maximum at depth nine is $1/8$; the duplicate version has the $1/4$ witness. The verifier enumerates the necessary low input digits and uses integer Walsh sums and the exact independent noise factor. This check is not the proof of power.

[PROVED — PAPER] **Affine conjugacy and rational rotations.** Invertible integral affine changes with integral inverse permute primitive tests up to phases, so preserve $B_n$. In the preceding example one may swap the two tail coordinates $Y,Z$ on any chosen subset of the digit branches: this finite rational rotation fixes the conditional product Haar tail law. Induction on depth gives the same joint law, hence the same switch and duplicate obstruction. For a mixed-characteristic control, use rotations $I,R,-I$ on $\mathbb Z_{19}^2$, $R(x,y)=(-y,x)$, with translations $(0,0),(1,1),(2,3)$ respectively and contraction 19. The residues affinely span and all rotation differences between distinct choices are invertible. Every first coordinate of a depth-$n$ center has an integer representative of absolute value at most $3(19^n-1)/18$ by the signed permutations. The first-coordinate character of numerator one therefore has real part at least $1/2$, for any law. Full uniform residue digits instead give Haar for any digit-dependent invertible rotations by induction. The elimination theorem is **not** applied to a general mixed-characteristic or history-dependent rotation process.

[PROVED — PAPER] **Sharp law boundary.** If the nonzero Fourier floor is dropped on a variable treated as biased, take the identity on independent binary digits with mean signs $1/(i+2)$, $i\ge0$. The primitive maximum is $1/(n+1)$ by using only the last digit, so Rajchman need not imply power. Treating a uniform stream as biased would even declare a false zero-row obstruction for Haar. If coefficients are arbitrary power series with biased inputs, pulling back one digit may use unboundedly many biased digits; the proof does not give the lower bound in that case.

## 6. C · F → O/X, constraints on an individual integer

### 6.1 Exact shells and ordinary separation

[PROVED — PAPER] The bridge that survives is the **identity** behind (3), not its averaged upper bound. For an integer list $z_0,\ldots,z_J$, nonnegative weights $a_i$, and $r\ge1$ the identity
$$
 \frac1M\sum_{h\bmod M}\left|\sum_i a_i e_M(hz_i)\right|^{2r}
 =\sum_{\mathbf i,\mathbf j}\left(\prod_{\ell=1}^r a_{i_\ell}a_{j_\ell}\right)
 {\bf1}_{M\mid\sum_\ell(z_{i_\ell}-z_{j_\ell})}                          \tag{13}
$$
follows by expansion. For $M=p^h$, subtracting the unnormalized frequency sum at $p^{h-1}$ isolates the primitive increment as in §2. The diagonal consists of pairs of equal multisets. Any strict excess of the normalized left side over the diagonal forces a **particular non-diagonal congruence**. If $z_i>0$ and $z_{i+1}>r z_i$, unequal multisets cannot have equal sums: cancel common entries and compare the largest remaining entry to the entire opposite side. Thus $M>r z_J$ leaves exactly the diagonal. Without a separation hypothesis, true integer collisions can occur, for example $1+3=2+2$ on the list $(1,2,3)$. No distribution on possible seeds is used.

### 6.2 Odd greedy: higher-order time relations

[PROVED — PAPER] Consider an ordinary infinite fresh tail with reduced fraction $a/b$, odd $b$, first eligible label the least odd $n\ge b/a$, and with repeating heads
$$
 (a_0,\ldots,a_7)=(8,11,16,13,16,11,8,13),\qquad a_8=a_0
$$
starting at the indicated phase, raw gap $a_i n-b=a_{i+1}$, fee one. Indeed subtraction gives $b'=bn=b(b+a_{i+1})/a_i$ on this specified word. Every denominator divides all later ones and is coprime to all heads since each recurs and fractions are reduced. Take $Y_j=b_{8j}$ starting at any phase-zero cut. The ordinary $Y_j$ strictly increase; in fact each step has $b'<b^2$ for $b/a>3$, since $n<b/a+2<b$. Also $n\ge b/16$ so $Y_{j+1}>rY_j$ eventually for each fixed $r$.

[PROVED — PAPER] Let $\Delta Y_j=Y_{j+1}-Y_j$, $d\ge1$, and let $\operatorname{fact}(d)=\prod_{i=1}^d i$. Then
$$
 \Delta^d Y_0\equiv \operatorname{fact}(d)\,C^d Y_0^{d+1}
       \pmod {Y_0^{d+2}},\qquad
 C=\tfrac18\sum_{i=0}^7 a_i/a_{i+1}=2439/2288.                          \tag{14}
$$
The denominator of $C$ is invertible modulo $Y_0$. More generally, for any integer vector $m=(m_0,\ldots,m_J)$ with $\sum_j m_j\binom j\ell=0$ for $0\le\ell<d$, put $Z=\sum_j m_jY_j$. For any positive $M$ coprime to $Y_0$, if $M\mid Z$ and $Z\ne0$ then
$$
 M Y_0^{d+1}\le |Z|\le \|m\|_1 Y_J < \|m\|_1 Y_0^{256^J}\qquad(J\ge1).    \tag{15}
$$
One may replace $Y_0^{d+1}$ on the left by $Y_0^{d+1}\gcd(Y_0,\operatorname{fact}(d)\,2439^d\sum_j m_j\binom jd)$.

[PROVED — PAPER] **Proof.** The coordinate $x=b/a_i$ advances by $x\mapsto x+(a_i/a_{i+1})x^2$. Thus the full lap in the $Y$ coordinate is a polynomial $\Phi(y)=y+Cy^2+\cdots$ over the rationals with only head primes inverted. On polynomials let $Dg=g\circ\Phi-g$. A leading term $A y^h$ with $h\ge1$ yields leading term $hAC y^{h+1}$ in $Dg$, by the binomial theorem. Consequently $D^d y$ has the leading term in (14), and evaluation at $Y_0$ equals the time difference by the binomial formula. Higher terms are valid modulo powers of $Y_0$ by coprimality. Expand $\Phi^{\circ j}(y)=(1+D)^j y$ with $1$ the identity operator. The moment cancellations in $m$ leave at least the $d$th difference, with leading coefficient multiplied by $\sum_jm_j\binom jd$. This proves the divisibility including the gcd. Ordinary growth over eight steps gives the upper bound. In particular $d=2$ tests three-term arithmetic progressions, not just two identical orbit entries. For the pure difference $\Delta^d$, nonvanishing even without a late cut follows from the positive coefficients of the lap and of each successive difference polynomial.

[PROVED — PAPER] **Local meaning.** In (15) one may take $M=13^h$ or a simultaneous product of prime powers coprime to $Y_0$. A residue itinerary on this odd word determines the $Y_j$ modulo $13^h$ from the next $h$ four-step symbols starting there. For clarity, through the three heads preceding each 13-head, iterate $z\mapsto z(z+a_{i+1})/a_i\bmod13$. The next denominator at the 13-head must be $-a_{i+4}\bmod13$ for integrality and reducedness. The two lists of initial residues are $4,11$ at phase zero and $6,9$ at phase four, obtained by testing $1,\ldots,12$. The products of the four derivative numerators $2z+a_{i+1}$ are $9,4$ and $8,5$ modulo 13 respectively. Two points on the same branch therefore lose exactly one digit of agreement per four rows: their secant factors are $(z+\tilde z+a_{i+1})/a_i$, all numerators units, with exactly one denominator factor 13. Iterating backward proves the precision claim.

[PROVED — PAPER] Hence even a single proposed itinerary giving a congruence above (15) for a nonzero difference is excluded for the specified starting denominator. For $d=1$ this includes the same-phase square factor of R9-O; for $\Delta^2$ it charges a cube and an explicit next residue even if one has only a congruence on the **sum**. At late cuts any unequal pair of $r$-multisets in (13) has nonzero difference, and the time moments can be checked on its multiplicities. A long string of locally possible symbols alone does not supply such a congruence.

[EXACT COMPUTATION] A genuine lap starting at $8/24292165005$ has final denominator of bit length 7984 and satisfies the square divisibility. Separately, (14) is checked at $Y_0=17$ modulo $17^{d+2}$ for $1\le d\le6$. Those modular lap iterates are not asserted to be greedy starts.

### 6.3 Square greedy: a seed-dependent restriction on low height

[PROVED — PAPER] For fixed positive rational $R_0=A/B$ take positive nonterminal steps $n_i=\lceil R_i^{-1/2}\rceil$, $R_{i+1}=R_i-1/n_i^2$. Write $D_j=\operatorname{lcm}(B,n_i^2:i<j)$ and
$$
 Z_j=D_j A/B-\sum_{i<j} D_j/n_i^2.
$$
This is a specified signed sum of integers. At any set of distinct primes, if $Z_j\equiv0\bmod p^{h_p}$ for each, then for $n_j>1$
$$
 \prod_p p^{h_p}\ \le Z_j=D_j R_j< D_j/(n_j-1)^2 .                       \tag{16}
$$
Use any finite set. The proof is divisibility and the defining strict ceiling inequality. Even one violation is impossible for this seed; for a terminal state $Z_j=0$ the argument is invalid. No assumption of square states or of coprime successive roots occurs.

[PROVED — PAPER] **Fixed-seed squarefree restriction.** Assume $A/B$ reduced. Write $B=c_0 b^2$ with $c_0$ squarefree and let $c$ be the squarefree part of $D_j$. Then $c\mid c_0$ and
$$
 D_j/B=(c_0/c)\,\ell_j^2,\qquad
 Z_j\equiv A(c_0/c)\,\ell_j^2\pmod p\quad\text{for every }p\mid c,
 \qquad p\nmid\ell_j .                                                   \tag{17}
$$
Indeed an odd valuation of the lcm must come from $B$, strictly exceeding every $2v_p(n_i)$ for $i<j$. The prime thus divides every $D_j/n_i^2$ and does not divide $D_j/B$. At the other primes the parity of the valuation increase is exactly that in $c_0/c$. This proves (17). The possible sets of odd-valuation primes only shrink as $j$ increases.

[PROVED — PAPER] If $n_j>1$ and $D_j\le2(n_j-1)^2$, (16) forces $Z_j=1$. If $c=1$, the very next subtraction terminates, since $R_j=1/D_j$ with $D_j$ a square. Otherwise $A(c_0/c)$ must be a nonzero square modulo **each** prime of $c$. Thus if no divisor $c>1$ of $c_0$ passes this finite test, an infinite orbit must have $D_j>2(n_j-1)^2$ at every such step. This includes square $B$ and, for example, $B=3$ with $A\equiv2\bmod3$. On any infinite orbit meeting the low-height inequality infinitely often, some fixed prime of $B$ must retain its odd valuation forever, with $2v_p(n_i)<v_p(B)$ for every $i$. This is an exclusion for a growth regime of individual seeds, not a theorem that orbits enter that regime.

[PROVED — PAPER] On an infinite trace $n_i\to\infty$ since bounded roots would consume a fixed positive amount infinitely often. Also $0<R_{i+1}<(n_i-1)^{-2}-n_i^{-2}=O(n_i^{-3})$, so $n_{i+1}/n_i\to\infty$. For each fixed $r$ every sufficiently late finite window of roots therefore has exactly diagonal energy (13) at every $M>r\max n_i$ in that window. For unit weights and $r=2$ on $L$ roots this diagonal is $2L^2-L$ by counting the two orders except on doubled entries. This gives a deterministic constraint on proposed residue windows, not a consequence of power decay.

[EXACT COMPUTATION] From $3/11$ the first four roots are $2,7,21,140$ and $D_4=1940400,\ Z_4=1$. Here $D_4=11\cdot420^2$ and $3\cdot420^2\equiv1\bmod11$. Thus even at finite positive steps one cannot require nontrivial simultaneous divisibility in (16). The last three roots have exactly the stated two-sum diagonal modulo 281. The contrasting $3/10=1/4+1/25+1/100$ reaches zero and is not used as a positive fourth step.

[OPEN] **Exact missing implication.** Neither the section criterion nor the cut law supplies a compulsory excess in (13) for a specified orbit, or a lower bound for the total congruence depth in (15) or (16) exceeding ordinary height. One would need an arithmetic theorem forcing such relations on every hypothetical infinite itinerary, with the nonzero and height conditions, or a different pointwise obstruction. An individual ordinary integer can belong to a Haar-null set of dimension zero (its singleton suffices). No almost-everywhere estimate, including the concentration theorem for maximizing matches, performs this step from individual infinite realizability (L4) to universal termination (L5).

## 7. Four gates and priority

| construction | 1 · definition | 2 · proved property | 3 · strict test relative to the specified benchmark | 4 · failure boundary |
|---|---|---|---|---|
| [PROVED — PAPER] Two-return endpoint test | (1)–(2), one weight on real word endings | (3) and discount on a common positive prefix measure | §3 flat five-shell witness rejects both low rates, while the endpoint test proves them and improves R8-A/R9-F | every strictly positive fixed-memory test fails at $\lambda=1$ |
| [PROVED — PAPER] Relative-slope tree test | (7), common shell and a tree of unit ratios | near-maximal entropy forces (8); exact counting gives (10) | simultaneous $k-1$ exponent and positive thinning even at eight, where the one-digit fourth moment loses it | no independence under the constrained law; flat target countertest in §4.2 |
| [PROVED — PAPER] Frobenius section array | formal columns and additive remainder, §5.2 | finite termination and both directions of §5.1 | power at (12) with identical tested derivatives at every prefix, and a moving packet when two sections coincide | vanishing bias floor; irrational biased coefficients not covered |
| [PROVED — PAPER] Arithmetic specialization of the signed sums | (13) with integer lists and time multiplicities | (14)–(17) | a cube and its next residue for second differences where R9-O's pair test gives a square for a first difference only; (17) tests a square class absent from the bare height bound | requires nonzero ordinary sum and sufficient depth; (16) can have numerator one |

[PROVED — PAPER] Formula (4) and the packed histogram are a finite implementation of the first test, not separate proposed invariants. The arithmetic specialization uses the exact Fourier identity only; the stronger time divisibility comes from the ordinary polynomial lap, not from transferring a probabilistic theorem.

[OPEN] **External priority has not been verified.** A limited literature check located [Cluckers, analytic van der Corput over local fields](https://www.sciencedirect.com/science/article/pii/S0723086911000429) on analytic oscillatory integrals, [Lê, Liu and Wooley, equidistribution of polynomial sequences in function fields](https://www.sciencedirect.com/science/article/abs/pii/S0001870825003226) on positive-characteristic equidistribution, and [Shmerkin, inverse theorems for discretized sums and convolution norms](https://arxiv.org/abs/2308.09846) in Euclidean spaces. These are comparisons of subject matter, not inputs to a proof or assertions that these works lack a related result. No priority is sought for orthogonality, terminal shells, digit sections, linear algebra, entropy blocking, interpolation or finite differences individually. “New” refers to the constructions and comparisons with the cited project arguments, not a literature-wide first.

## 8. Seven-point assessment

| result | 1 · logical strength | 2 · scope | 3 · infinite statement | 4 · proof status | 5 · open gap | 6 · transfer | 7 · novelty caveat |
|---|---|---|---|---|---|---|---|
| [PROVED — PAPER] Endpoint inequality | sufficient, not necessary | independent block trees with exact lifting | discounted control for all depths | §2, no numerical input | equality at one impossible for this finite test | weighted phase proof for A | compared with flat renewal only |
| [PROVED — PAPER] Base-nine rates | unconditional upper bounds | asymmetric branches, every admissible output | uniform exponential bases in §1 | §3 plus exact integer tests | no bounded tenth moment or zero nine-pressure | all recurrent and transient upper counts | not stronger than specialized R9-A rates |
| [PROVED — PAPER] Pressure inverse | necessary, not sufficient | update-closed classes, $k=8,9,10$ | near-maximizers, iterated limits, fixed pressure gap | §4 using §3 | concentration under constrained paths | specifies an arithmetic obstruction for A | no general inverse priority claim |
| [PROVED — PAPER] Polynomial inverse | exact dichotomy | §5 product digits and coefficient restrictions | power or nondecay along unbounded conductors | algebraic reduction and (11) | arbitrary dependent inputs and mixed characteristic | distinguishes inseparability from obstruction | relation to broader section methods unverified |
| [PROVED — PAPER] Odd word | necessary integer restriction | specified unit-fee word, any phase-zero cut | all orders, all later laps of a putative infinite trace | polynomial differences, §6.2 | no forced deep relation | L4 filter only | higher-order comparison with R9-O |
| [PROVED — PAPER] Square greedy | necessary cutoff, budget and square-class test | every positive rational seed | all positive steps and eventual diagonal at fixed arity | elementary height and orthogonality, §6.3 | no forced excess | deterministic check only | no claim of novelty for basic height bounds |

## 9. Round 11 decision

[CONDITIONAL] **Go on the constrained slope problem.** Use an actual near-maximal eight-, nine- or ten-lane match law. Condition on the last $D$ signs and residue classes and attempt to bound its joint relative-slope entropy deficit. At a proposed positive pressure $P$, an upper coefficient strictly below $(k-1)(P+\log(9/L_k^2))$ per $D$ contradicts (10) by choosing $\eta,\delta$ sufficiently small. The test may use only relative slopes: fixing one root discards the common dilation, and the counting proof already takes place on the $k-1$ ratios. For relative entropy on this finite reference, use log cardinality minus Shannon entropy. This is a falsifiable threshold, not a request for unconditioned mixing.

[OPEN] **Stop** if the proof removes the prefix match to estimate the slopes, replaces the shared residual by separately optimized digits, or requires a strictly positive finite weight to certify (2) at one. A controlled improvement of a base is different from an endpoint proof. The exact gap is dependence between the surviving additive constraint and earlier slope digits at growing precision.

[CONDITIONAL] **Go on the algebraic boundary** only with a specified law class: for instance test whether a zero retained row still forces a bounded-cost biased projection for a particular family of nonrational coefficients. Stop if a proof merely counts the number of output digits without bounding the support after pullback. **Go on O/X** only with a mechanism producing nonzero signed relations whose combined precision beats (15) or (16), or another pointwise height obstruction. Do not infer an individual exclusion from a random-window estimate.

## 10. Reproduction

[EXACT COMPUTATION] From the lab root, with assertions enabled:

~~~sh
python3 -B theory-exploration/round10/r10-F/verify_r10_f.py
~~~

[EXACT COMPUTATION] Exit status **0**. The program uses only the Python standard library with integer and `Fraction` arithmetic. It checks 120 direct jet reductions, an actual flat failure, an independent ordered histogram, a finite tree product, characteristic-two primitive tests, the two local 13-lists and integer controls, and 4320 discounted inequalities. The final line is “[EXACT COMPUTATION] PASS”. This verifies the finite inputs, not the infinite arguments.

## Audit Revision Log (Post R10-RT-F)

Equation (9) previously left the choice of $\delta$ implicit. The verifier now asserts the six previously printed values, including the final scaled remainder, rather than relying on inspection.
