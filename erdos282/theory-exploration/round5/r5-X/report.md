<!-- SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude -->
<!-- Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved. -->

# R5-X · A denominator constraint and a two-sided pole test for square greedy

**[OPEN]** I have neither a rational nonterminating seed nor a termination proof. The two results below have different scopes.

* **[PROVED — PAPER] A.** On *every* hypothetical infinite rational orbit, the quantities
  \(\log(n_i n_{i+2})/\log n_{i+1}\) must repeatedly miss the integers by a fixed margin. There is an explicit eleven-test version and a best limiting margin for the stated scalar inequalities. Here \(n_i\) are the actual roots.
* **[PROVED — PAPER] B.** To evade A, put several roots between successive states of a multiplicative exchange recurrence. Even allowing the exchange polynomials and root formulas to change independently at every index, a bounded-complexity version has a uniform obstruction to approximation by algebraic numbers of bounded degree. Its proof uses the *same* remainder at all cuts and a zero of a state variable viewed from both time directions. It applies to finite blocks with an arbitrary small tail, not only to infinite formulas.
* **[PROVED — PAPER] Construction.** A binary choice at each stage gives a continuum of strictly greedy series passing the elementary growth test. Every sum in this family is transcendental. The obstruction is to the rationality of these particular constructions, not to infinite greedy words.

Tags govern the ensuing argument until the next tag. No new Lean verification is claimed.

## 1. [PROVED — PAPER] Exact recursion and entry height

I checked the archive's `lean/LocalObstructions.lean` (`available`, `step`, `inWindow`), `lean/GreedyTransfer.lean` (`orbit_rem`, `disproof_of_orbit`), and `updates/2026-12-19/creative-D/proofs/Recycling.lean` (`reduction`) against the [pinned upstream definition and declaration](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/282.lean#L29-L102). The archive imports the question; the upstream `sorry` is not a solution.

For **every rational** \(x\) whose real image lies in
\[
 [0,\pi^2/6-1)\ \cup\ [1,\pi^2/6),
\]
`Erdos282.erdos_282.variants.sq` asks whether the remainder function for natural square denominators is eventually zero. There is no numerator, parity, or other denominator hypothesis. Zero stays zero. The upper window first subtracts 1. Each positive step takes the least **unused** square at least \(1/r\); zero cannot qualify. Upstream index 0 is *after* subtraction one. Here \(r_0=x\), \(n_i=x_{i+1}\) in the question's indexing, and
\[
 n_i=\max(n_{i-1}+1,\lceil r_i^{-1/2}\rceil),\qquad
 r_{i+1}=r_i-n_i^{-2}
\]
with \(n_{-1}=0\). Previously skipped roots remain unaffordable. For example \(1/2\) takes 2, then 3, not 2 again.

Below 1, an infinite orbit must skip a root among \(2,3,\ldots\), since their entire sum exceeds the input. At the first skip the selected root is at least 3 and satisfies the ordinary cell. For \(n\ge4\),
\[
 \Delta(n)=(n-1)^{-2}-n^{-2}<\min(n^{-2},4n^{-3}).
\]
For \(n=3\) the ordinary cell alone need not persist. More generally one needs a skip sufficiently late: if there are only finitely many skips and the last omitted root is \(m\ge3\), the remainder when it was skipped was \(<m^{-2}\), whereas \(\sum_{k>m} k^{-2}\ge1/(m+1)>m^{-2}\). The same contradiction works at \(m=2\). Thus there is a late skip and from then on the ordinary cells persist. In particular \(r_i\to0\) and \(n_{i+1}>n_i^{3/2}/2\) eventually.

For \(r_i=A_i/B_i\) reduced and positive, set \(L_i=\log n_i\), \(w_i=\log B_i/(2L_i)\), \(g_i=L_{i+1}/L_i\) on this late part. The global sum gives
\[
 B_i\mid B_0\,\mathrm{lcm}(n_0,\dots,n_{i-1})^2,\quad
 (n_i-1)^2<B_i,\quad B_{i+1}\mid B_i n_i^2.
\]
The middle inequality uses \(A_i\ge1\). Reverse iteration gives \(L_{i-j}\le(2/3)^j L_i+O(1)\) on the late part and \(i=o(L_i)\) by geometric growth. Hence
\[
 1-o(1)\le w_i\le2+o(1),\quad
 w_{i+1}\le(w_i+1)/g_i,\quad 3/2-o(1)\le g_i\le3+o(1).       \tag{1}
\]
The upper bound on \(g_i\) follows from the other inequalities. The fixed initial denominator matters.

## 2. [PROVED — PAPER] A sharp scalar obstruction to exchange carries

Write \(d_i=g_{i+1}+1/g_i=\log(n_i n_{i+2})/\log n_{i+1}\), and \(\|d\|\) for distance to an integer. Let \(b_*\) be the root in \((1.96,1.97)\) of
\[
 2b^3+3b^2-9b-9=0,\qquad \delta_*=2-b_* .
\]
The polynomial is strictly increasing there and changes sign. In fact \(0.037<\delta_*<0.039\).

**Theorem A.** For every \(0<\delta<\delta_*\), some length \(m(\delta)\) suffices: every sufficiently late run of that many tests on an infinite rational orbit has \(\|d_i\|>\delta\) somewhere. For \(\delta=1/200\) one may take 11. In particular a carry construction requiring
\[
 n_i n_{i+2}=n_{i+1}^{k_i}c_i,\quad k_i\in\mathbb Z,\qquad
 n_{i+1}^{-\delta}\le c_i\le n_{i+1}^{\delta}
\]
cannot persist, even with adaptive real \(c_i\). The margin is optimal for the limiting inequalities (1), **not** asserted optimal for rational orbits.

**Proof.** Otherwise arbitrarily long, arbitrarily late runs with all distances \(\le\delta\) have a two-sided limit by centering and taking a diagonal subsequence. Equivalently, if there were no uniform finite length for the limiting constraints, compactness gives the same two-sided array; a forbidden finite length for the closed constraints works eventually by another finite limit. Now (1) holds without errors. Put \(b=2-\delta\). Each nearest integer is 2 or 3 since \(11/6\le d_i\le 11/3\). Label the resulting ratio \(g_{i+1}\) low or high respectively. Two lows cannot be consecutive: a low output is at most \(2+\delta-1/3\), but a low needs input at least \(1/(1/2+\delta)\).

If \(m=\inf_i g_i\), high outputs are at least \(H=b+1-1/m\); every low follows a high and is at least \(b-1/H\). Thus \(m\ge b-1/H\), or
\[
 m^2-bm+b/(b+1)\ge0.
\]
Since \(m\ge3/2\), it is at least the larger root \(l=l(b)\). Set \(h=b+1-1/l\). All outputs are at least \(l\), all highs at least \(h\), and \(l=b-1/h\). Both \(l,h\) increase strictly with \(b\) on \([1.96,2]\), directly by the quadratic formula.

End at any high \(g_i\). Iterate (1) backwards in pairs: the newest ratio is at least \(h\), each consecutive pair has product at least \(hl\), and the initial contribution vanishes in the infinite limit. Hence
\[
 1\le w_{i+1}\le (1/h+1/(hl))\sum_{j\ge0}(hl)^{-j}
       = (l+1)/(hl-1).                                      \tag{2}
\]
At \(b=b_*\), \(l=3/b_*,\ h=1+2b_*/3\) solve both equations by the cubic, with \(l>3/2\). Then (2) is equality. For \(b>b_*\) the middle geometric expression strictly decreases, impossible. Conversely alternating these two ratios at equality and taking \(w=1\) after a high and \(w=2/l\) after a low realizes the limiting scalar constraints and distances exactly \(\delta_*\). No integer roots are inferred.

For the finite version use \(1.49\le g_i\le3.1,\ 0.99\le w_i\le2.1\) eventually. Again only 2 and 3 occur under the distance restriction and two lows cannot follow one another. A high gives \(g\ge2.995-1/1.49>2.32\), and a low following a high gives \(g\ge1.995-1/2.32>1.56\). Among the last two of eleven outputs choose a high. The eight ratios ending there all have the indicated bounds, since even the oldest has a predecessor in the run. Four pairs give
\[
 w_{\rm end}\le\frac{1+1.56}{2.32\cdot1.56-1}
               +\frac{2.1}{(2.32\cdot1.56)^4}<0.99 .
\]
This proves the explicit assertion.

## 3. [PROVED — PAPER] An attempt that avoids the scalar obstruction

Start \(a_0=2,a_1=3,\ a_{j+2}=(1+a_{j+1}^3)/a_j\). The next two states are 14 and 915. Integrality propagates: consecutive entries are coprime, \(a_{j+1}\equiv a_{j-1}^{-1}\pmod {a_j}\), and \(a_{j-1}^3\equiv-1\pmod{a_j}\). The initial division is exact, and each new coprimality follows from the exchange equation. In particular \(a_{j+1}^3\equiv -1\pmod{a_j}\), which pays for the next division. From 14 on, \(a_{j+1}>a_j^{5/2}\) by induction.

For **arbitrary** \(e_j\in\{1,2\}\), starting at \(j=2\), output in order
\[
                a_j^2,\qquad (a_j+e_j)^3 .                   \tag{3}
\]
For \(a=a_j\ge14\), \((a+2)^9<a^{10}<a_{j+1}^4\), since \((1+2/14)^9<14\). Thus successive roots satisfy \(y^2\ge x^3\). The tail after \(x\) is at most \(x^{-3}/(1-x^{-1})<\Delta(x)\) by geometric comparison. Every finite truncation stops exactly, and every infinite word is the literal greedy expansion of its real sum in the lower window. Different bit sequences have different sums by deterministic decoding.

The state log ratio tends to \(\lambda=(3+\sqrt5)/2\): its recurrence is \(v\mapsto3-1/v+o(1)\), a contraction on \([5/2,3.1]\) eventually. The root log ratios tend alternately to \(3/2,2\lambda/3\). Neither resulting \(d_i\) limit is near an integer at the margin in A. Even the scalar denominator model permits the two ratios: taking equality in the update gives \(w=(1+3/2)/(\lambda-1)\) before the \(3/2\) transition and \((w+1)/(3/2)\) after it, both in \([1,2]\).

The temptation is to choose the bits by backward shooting so that the limit is rational. The next theorem forbids **every** bit policy, including policies using the whole prefix, future information or congruence tests.

## 4. [PROVED — PAPER] B: moving exchanges with multiple outputs

Fix integers \(D\ge3,\ s\ge1\) and a real \(C>0\). The height of a rational is the maximum absolute part in lowest terms; for an algebraic number use maximum absolute coefficient of its primitive integral minimal polynomial. Polynomial coefficient bounds below are individual rational heights.

A block has integer states \(a_0,\dots,a_m>1\) with
\[
 4/3\le\log a_{j+1}/\log a_j\le D\ (0\le j<m),\qquad
 a_j a_{j+2}=P_j(a_{j+1})\quad(0\le j\le m-2).               \tag{4}
\]
Here \(P_j\in\mathbb Q[T]\), \(2\le\deg P_j\le D,\ P_j(0)\ne0\). Each row \(0\le j<m\) emits between 1 and \(D\) positive integer roots
\[
 n_{j,k}=Q_{j,k}(a_j,a_{j+1})\ge a_j^{1/D},
 \qquad Q_{j,k}\in\mathbb Q[X,Y],\quad 1\le\deg Q_{j,k}\le D .
\]
At least one output in each row is a polynomial of \(X\) alone having a rational zero (the **marker**). It need not be \(X\), and the zero need not be at 0. All coefficients at row \(j\) have height at most \(a_j^\epsilon\). No periodicity, sign condition on coefficients, or rule for selecting the polynomials is imposed.

**Theorem B.** There exist \(\epsilon>0,\ M,\ A\), depending only on \(D,s,C\), such that if \(m\ge M,\ a_0\ge A\), then with \(S=\sum_{j,k} n_{j,k}^{-2}\),
\[
 \boxed{\quad |\alpha-S|>a_m^{-1/D}
   \quad\text{for every real algebraic }\alpha
   \text{ of degree }\le s,\ H(\alpha)\le a_0^C .\quad}       \tag{5}
\]
This is an existential uniform separation theorem. There is no asserted numerical cutoff. It does not require greediness. In an actual greedy block with the same next-row lower bound, the incoming remainder differs from \(S\) by at most \(2a_m^{-2/D}\) once in ordinary cells, or by zero at a stop. Thus even an exact terminating shadow needs height \(>a_0^C\) under the stated hypotheses. In particular a single infinite rational orbit cannot have arbitrarily long late blocks of this kind with subpower coefficients: by (1) the entry denominator is eventually at most the fifth power of the first root, and that root is at most \(a_0^{D^2+2}\). Take \(C=5(D^2+2)\), and if the next digit outside the block is unknown, drop the last row and use its first root for the tail bound.

### 4.1. A two-sided array from failed separation

Assume (5) false and take blocks with \(m,a_0\to\infty,\ \epsilon\to0\) and witnesses \(\alpha\). Center at \(\lfloor m/2\rfloor\) and henceforth use signed offsets \(i\in\mathbb Z\); denote the state at the offset by \(X_i\) and the original first and last states by \(A_{\rm in},A_{\rm out}\). Every fixed finite neighborhood now exists eventually. Pass diagonally so row shapes, degrees and marker choices stabilize, and
\[
 \rho_i=\lim\frac{\log X_{i+1}}{\log X_i}\in[4/3,D],\qquad
 \rho_{i+1}=d_i-1/\rho_i,\qquad d_i=\deg P_i .               \tag{6}
\]
Indeed the nonzero leading coefficient dominates lower terms by the height hypothesis. Here and below the exchange degrees \(d_i\) are integers, not the tests of §2. Three successive degrees 2 are impossible: three iterations of \(u\mapsto2-1/u\) from finite \(u>1\) give less than \(4/3\).

Every \(\rho_i\) is irrational. If it were \(p/q\) reduced, then \(\rho_{i-1}=q/(d_{i-1}q-p)\) has strictly smaller positive numerator, indefinitely. Moreover the closure of the set of all \(\rho_i\) avoids every rational: re-center (6) at any sequence of indices and take another two-sided limit to apply the same descent. In particular any fixed finite collection of nonzero integer linear forms in \(1,\rho_i\) is uniformly separated from zero.

Take the countable list of moving rational coefficients and one rational zero of each marker. The zeros too have height \(X_i^{o(1)}\) for any **fixed** reference offset \(i\), by clearing denominators and the rational root test (remove powers of \(X\) first). By diagonal subselection every rational polynomial expression in finitely many listed sequences is eventually zero, eventually positive, or eventually negative. Quotient the polynomial ring by eventual vanishing and take fractions. This gives an ordered field \(K\): products of eventually nonzero expressions stay nonzero, and eventual signs define the order. Each fixed nonzero field element specializes with both rational parts \(X_i^{o(1)}\), so also has absolute value \(X_i^{o(1)}\) with a subpower **lower** bound. All identities used at a finite number of offsets specialize eventually. No tail or \(\alpha\) is adjoined to this field.

### 4.2. Two variables suffice at every cut

Work at offset \(i\) in independent variables \(x,y\). Form rational functions \(z_0=x,z_1=y,\ z_{h+2}=P_{i+h}(z_{h+1})/z_h\). Each adjacent pair generates \(K(x,y)\) since the exchange is invertible as a rational map. Put \(U=1/x,V=1/y\) and assign \(U^aV^b\) weight \(a+\rho_i b\), allowing negative exponents. Let
\[
 w_0=1,\quad w_1=\rho_i,\quad w_{h+2}=d_{i+h}w_{h+1}-w_h .
\]
These local weights are unrelated to the denominator ratios in §1. By (6), \(w_{h+1}/w_h=\rho_{i+h}\). The formal sum
\[
 f_i=\sum_{h\ge0}\sum_k Q_{i+h,k}(z_h,z_{h+1})^{-2}          \tag{7}
\]
exists as a series of Laurent monomials with finitely many terms below each weight bound. We need the following uniform detail: its exponents \(v\) satisfy
\[
                |v|_1\le K_0\,\mathrm{wt}(v)                 \tag{8}
\]
for one finite \(K_0\) independent of \(i\).

To see this, define \(e_0=(1,0), e_1=(0,1), e_{h+2}=d_{i+h}e_{h+1}-e_h\). Their weights are \(w_h\). For \(h\ge1\) the second coordinate is positive and the first nonpositive, and the magnitude of the first is at most the second: the second and the sum of coordinates start at indices 1,2 with values \(1,d_i\) and \(1,d_i-1\) and remain nondecreasing. The negated first coordinate starts \(0,1\) there. Thus \(|e_h|_1\le6w_h\). Expand \(z_h\) as a nonzero scalar times the monomial of exponent \(-e_h\) times a unit \(1+\) positive-weight terms. Inductively the unit corrections come from earlier units and positive powers of \(1/z_{h+1}\) after factoring the leading term of \(P_{i+h}\). Inverting a unit uses the geometric series. Products add exponents, so the cone bound persists.

For an output polynomial there is a unique largest \(a w_h+b w_{h+1}\) over its monomials \(X^aY^b\), at least \(w_h\). After factoring it out, the new correction vectors are differences of combinations of \(e_h,e_{h+1}\), with norm \(O_D(w_h)\) and weight at least \(c w_h\) for some \(c>0\) by the uniform separation after (6). This proves (8) after enlarging \(K_0\), also for the inverse square whose initial weight is at least \(2w_h\). A bounded weight interval now contains finitely many possible lattice points; nonconstant corrections have a positive minimum weight, and \(w_h\ge(4/3)^h\). These facts justify the operations and show that the number of possible exponents through weight \(T\ge1\) is \(O_{K_0}(T^2)\). Irrationality makes distinct exponents have distinct weights.

### 4.3. Why an actual low-height approximation forces bounded-degree equations

Write \(R_i=\alpha-\sum_{\text{rows before }i,k} n_{j,k}^{-2}\) in the moving finite block. Put \(B=D^2+2\). For large blocks \(n_{j,k}\le X_j^B\) throughout, by the degree and coefficient bounds and (4). A common integer clearing \(1/X_i,1/X_{i+1},R_i\) into algebraic integers has size at most
\[
 X_i^{\,1+D+6BD+o(1)} .                                    \tag{9}
\]
Use \(X_i X_{i+1}\), the product of all earlier squared roots and the absolute leading coefficient of the minimal polynomial of \(\alpha\). The earlier state logs sum to at most \(3\log X_i\) by (4); \(A_{\rm in}^C=X_i^{o(1)}\) because the center recedes. The leading coefficient times \(\alpha\) is integral by rescaling its equation. All conjugates of \(\alpha\) have modulus \(\le1+A_{\rm in}^C\) by the elementary polynomial root bound. The sum of all root reciprocals squared is bounded uniformly by (4) and the root lower bound, so the conjugates of \(R_i\) are at most \(X_i^{o(1)}\) in modulus.

Fix \(T>3s(1+D+6BD)+1\). For sufficiently large fixed \(E\) there is, at **every** \(i\), a nonzero polynomial \(H_i(U,V,Z)\) over \(K\) of individual degrees \(\le E\) killing all terms through weight \(TE\) in \(H_i(U,V,f_i)\). By (8) with the coordinate vectors included, this imposes \(O_{K_0}((TE)^2)\) linear conditions on \((E+1)^3\) unknowns. The same \(E\) works throughout the limiting array.

Suppose the result is not identically zero, with least weight \(b>TE\). Choose fixed \(J\) with \(2w_J/D>b\). Replace (7) by its first \(J\) rows. The least term is unchanged. This replacement is rational, so specialize it at \(U=1/X_i,V=1/X_{i+1}\) by evaluating its finite numerator and denominator. In each, the unique least-weight monomial dominates by (6) and the two-sided subpower coefficient bounds. The magnitude of the quotient is \(X_i^{-b+o(1)}\); no infinite formal series has been specialized.

The difference between \(R_i\) and those first \(J\) rows is bounded by
\[
 A_{\rm out}^{-1/D}+O_D(X_{i+J}^{-2/D})=o(X_i^{-b-\gamma})
\]
for some \(\gamma>0\), by the failed separation, geometric log growth and the receding right boundary. The derivative of \(H_i\) in its last argument on these bounded real inputs is at most \(X_i^{o(1)}\). Hence its value at \(1/X_i,1/X_{i+1},R_i\) is nonzero of magnitude \(X_i^{-b+o(1)}\). Yet (9) to power \(3E\), times a subpower coefficient denominator, makes this value integral over \(\mathbb Z\). Its nonzero norm has absolute value at least one, and all other unscaled conjugates are \(\le X_i^{o(1)}\) in modulus. Thus \(b\le 3Es(1+D+6BD)\), a contradiction. We have proved
\[
                         H_i(U,V,f_i)=0\quad\text{for all }i. \tag{10}
\]

### 4.4. From algebraic tails to a moving rational identity

Let \(G_i(x,y)=(y,P_i(y)/x)\) over \(K\), and \(S_i(x,y)=\sum_k Q_{i,k}(x,y)^{-2}\). The least-weight valuation on rational functions at offset \(i+1\) is multiplied by \(\rho_i\) on substitution by \(G_i\): the inverse coordinates have weights \(\rho_i,d_i\rho_i-1=\rho_i\rho_{i+1}\), and there are no monomial ties. Thus substitution extends to limits of Cauchy sequences for this valuation (the error weight tends to infinity). By the rational inverse it is an isomorphism on the rational function fields. Passing from finite partial sums to (7) gives \(f_i=S_i+f_{i+1}\circ G_i\).

The monic minimal polynomials over \(K(x,y)\) therefore transform into each other by substitution and the translation \(Z\mapsto Z-S_i\); irreducibility is preserved by the field isomorphism. Their coefficients have uniformly bounded rational-function degrees: take the primitive factor of (10) over \(K[U,V]\) by Gauss's lemma, then divide by its leading coefficient and invert the coordinates. Individual degrees of a factor cannot exceed those of the product. Taking minus the penultimate coefficient divided by the degree in \(Z\) (normalized trace) gives rational functions of uniformly bounded degree satisfying
\[
                     F_i=S_i+F_{i+1}\circ G_i.                \tag{11}
\]
This is a *consequence*, not a rational self-map hypothesis on the remainder. Nothing requires \(F_i\) to be periodic or equal to the formal tail.

### 4.5. The two-sided pole obstruction

Now use a different valuation. Set \(Z_0=t,\ Z_1=z\) with \(z\) independent over \(K\), and generate all \(Z_j\) in both directions by (4). Each adjacent pair is a transcendence basis. Take orders at \(t=0\) over \(K(z)\). The middle values satisfy
\[
 Z_{-1}=P_{-1}(t)/z,\qquad
 Z_{-2}=P_{-2}(Z_{-1})/t,\qquad Z_2=P_0(z)/t .
\]
Since \(P_{-1}(0)\ne0\), both outer entries have simple poles. In either outward direction pole orders start \(0,1\) at distances 1,2 and obey \(p_{\rm next}=d p_{\rm current}-p_{\rm previous}\). They increase strictly, and successive ratios after the start are bounded above by \(D\) and bounded away from one: a degree \(\ge3\) resets the ratio to at least 2 and at most two successive 2's intervene. Any subsequential limiting ratio far out is irrational, by taking a two-sided limit of the outward recurrence and repeating the numerator descent in §4.1.

Consequently, for any fixed degree bound, distinct monomials in the adjacent state pair have orders separated by a quantity tending to infinity at either end. Otherwise divide a bounded order difference by the smaller pole order, pass to fixed exponent differences and a limiting ratio, and obtain a rational relation. Thus for *any moving* nonzero rational functions of bounded degree in the pair, either their orders are zero with leading coefficient in \(K^\times\) (identical winning exponents), or the absolute orders escape every fixed bound on the indices where nonzero. In particular, every nonconstant output polynomial has a pole for all sufficiently distant indices, so its reciprocal square vanishes there.

Write \(T_j=F_j(Z_j,Z_{j+1})\). By (11), the orders of \(T_j\) are bounded **below** throughout: start from \(T_0\) and add or subtract finite sums of the row costs, all but finitely many of which have positive order. Zero has order \(+\infty\). Thus sufficiently distant \(T_j\) at both ends are regular and specialize to constants in \(K\). Telescope between two such ends, containing row 1:
\[
 T_{-N}-T_N=\sum_{j=-N}^{N-1}\sum_k Q_{j,k}(Z_j,Z_{j+1})^{-2}. \tag{12}
\]
A pole on the right cannot cancel: the lowest coefficient is a sum of nonzero squares in the formally real field \(K(z)\). Hence every summand is regular. At \(t=0\) the right side is a sum of rational squares in \(z\), and contains the reciprocal square of the row-1 marker evaluated at \(z\). At its chosen zero in \(K\) this has a pole, again impossible to cancel by the same argument over \(K\). The left side specializes to a constant. This contradiction proves B.

The two valuations do different jobs. The growth weights force an algebraic equation on the actual remainders, whereas the singular specialization prevents even their normalized traces from agreeing at all cuts. Omitting either step would only obstruct a formal recipe.

## 5. [PROVED — PAPER] Backward shooting fails uniformly

For an infinite sequence obeying (4) and the output hypotheses with coefficient heights \(a_j^{o(1)}\), let \(\xi\) be the sum of all output reciprocal squares. For every \(s\) there are \(c,\mu>0\) such that
\[
           |\xi-\beta|\ \ge\ c H(\beta)^{-\mu}
     \qquad(\beta\text{ real algebraic},\ \deg\beta\le s).     \tag{13}
\]
In particular \(\xi\) is transcendental. For (3) the constants can be taken **uniformly over all choices of the bits**.

Indeed the prefix through rows \(<j\) has bounded sum and denominator at most \(a_j^{6BD+o(1)}\) by the product estimate in (9), with a possible fixed initial factor. For \(H(\beta)\le a_j\), subtracting this rational prefix gives \(\alpha\) of degree at most \(s\) and height \(\le a_j^C\) for a fixed \(C\), for example \(C=3+s(6BD+2)\) eventually. To see this, translate the primitive equation by the prefix and multiply by its denominator to the degree of the equation. Taking primitive content out can only decrease the height. Choose B's constants for this \(C\) before picking \(j\).

Take the first \(j\) beyond a fixed large threshold with \(a_j\ge H(\beta)\). Apply (5) to the next \(M\) rows. The remaining infinite tail is \(O_D(a_{j+M}^{-2/D})\), less than half the right side of (5). Thus \(|\xi-\beta|>\tfrac12 a_{j+M}^{-1/D}\). For large height, \(a_{j+M}\le H(\beta)^{D^{M+1}}\); for smaller heights the chosen state is bounded. This proves (13). For (3), take \(D=3\) after discarding the first two states. The degree, growth, marker \(X^2\), and uniform coefficient bounds are immediate; the entrance threshold and every estimate above are independent of the bits.

In particular, matching an arbitrarily long fragment by letting its denominator grow is easy, but matching the infinite word with even one bounded-degree algebraic seed is impossible. Also, for every fixed \(C\), **finite exact stops** in B starting at sufficiently large \(a_0\) and of sufficiently many rows have reduced denominator \(>a_0^C\) when their sum is below one. This follows by setting \(\alpha=S,\ s=1\), not by taking a limit of different starting fractions.

## 6. Boundary checks and antecedents

**[PROVED — PAPER] What is being reused.** Archive paths are relative to `sync-erdos282-square-greedy-notes`. The entry-height estimate and eventual ordinary cells are elementary and also in `docs/THEORY_REPORT.md`. The moving-coefficient diagonal argument and auxiliary dimension principle have a close precedent in `docs/MOVING.md` for perturbed delayed products. `docs/MOVING.md` §§2–3 also use the normalized penultimate coefficient \(B_i=-p_i/h\) after stabilization; `docs/COUPLED.md` treats autonomous substitutions. The periodic one-output exchange theorem in `updates/2026-12-20/creative-B-r2/inverse/CLUSTER.md` already uses escape in both directions. That proof obtains a fixed telescope with seed-independent limits by iterating a period. Here there need not be a period, a common limiting slope, or even a common rational function. The replacement is the bounded-degree trace at *each* cut, followed by successive orders in \(t\) and \(z\) in (12). The argument gives a finite separation including nonperiodic output choices, rather than just nonexistence of an autonomous identity. No priority claim beyond comparison with these inputs is intended.

**[PROVED — PAPER] What would invalidate an extension.**

1. **Shadows and greedy cells.** At a fixed prefix of ordinary cells with partial sums \(s_j\) through digit \(j\), the total is bounded below by the last sum and strictly above it for a positive continuation; the upper cap is \(\min_j(s_j+\Delta(n_j))\), excluded. In the initial distinct phase an override by the least unused root does not impose that ordinary upper cut. The archive's `OMA.terminating_approximants` and the single-squareclass extension in `updates/2026-12-20/creative-B-r2/quadratic/FINDINGS.md` allow high-height changes of seed. Formula (3) itself has terminating shadows of every depth. In (9) an uncontrolled entry height destroys the norm comparison. Matching any fixed collection of local digits or invoking the decay test of lab note 01 cannot replace that bound.
2. **Projection.** Notes 03–05, tracks A and C, R2-A and R3-S distinguish a necessary congruence from a common occupied lift. Here A uses only (1) and explicitly exhibits what that projection admits. B instead compares a *single* \(\alpha\) with the whole sum. Independent approximants at successive cuts would not give the tail estimate in §4.3. No progression occupancy, centered energy, or summation over root lists is used. R4-S and redteam §3 also distinguish unit-square right sides from minus one. For instance \(T=2,\ X=1+8m\) for odd \(1024<m<2048\) gives a primitive occupied class \((X/T)^2\bmod m^2\), yet \(X^2+T^2\equiv5\bmod m\). Neither an occupied class nor a primitive short representative supplies (4).
3. **Polynomial probes.** The weighted-overlap obstruction is in the archive's `updates/2026-12-22/squareclass-gap-and-probe-obstructions/polynomial-probe-obstruction.md`; lab track X itself uses real poles of a fixed rational telescope. The field with two independent coordinates here comes from the extra equations (4), not from a weight profile. Equations (8)–(10) use coefficient cancellation in that two-variable expansion, not a universal inequality in overlap weights. The singular specialization of (12) would be unjustified on isolated numerical words without (10) and the birational passage to (11).
4. **Actual terminating families.** In the negative Pell words \((5,8,g,gb)\), \(b^2+1=Dg^2\) makes the pair sum \(D/b^2\). In note 02's twice-cubic family the four roots have orders \(t^2,t^3,t^9,t^{18}\) and the ordinary denominator is sublinear in the last root. Neither has a long run as in A or an unbounded number of rows satisfying B at controlled entry height. A fixed number of polynomial outputs, however large their values, cannot substitute for the array in §4.1. The growing cubic ladders of track C have successive initial log ratios approaching 3 at fixed depth as their parameter grows; then \(d_i\) approaches \(10/3\), not an integer. No lower bound linear in the terminal root is assumed.

## 7. [EXACT COMPUTATION] Reproduction

From the lab root, with assertions enabled, run `python3 -B theory-exploration/round5/r5-X/verify_r5_x.py`. Exit 0; standard library only. Observed stdout:

~~~text
distinct rule: endpoints, 88 square boundaries, 14-step shift, R4 survivor
resonance: 0.037 < delta* < 0.039; 233 admissible H/L strings; cap < 99/100
pole vectors: 11048 oriented degree lists; shifted double pole OK
exchange: 64 distinct 12-root stops and 64 strict 16-root extensions
adverse controls: 29 negative Pell, 29 double Chebyshev, 512 varying RHS
~~~

The 233 strings only enforce absence of adjacent lows; the cap check uses rational worst-case factors. The oriented lists count both directions with multiplicity and check the determinant and pole recurrences, not irrationality of a limiting slope. The shifted-pole identity tests two summands with a shared pole. The 64 extensions recompute the true remainders, including the change of seed. The double-Chebyshev control includes the smaller clearing multiplier at member 29. None of these replays proves a limiting assertion.

## 8. [OPEN] Decision

**No `xhigh` upgrade for resolving the square variant on this evidence.** A concrete missing step is a reason for a general rational infinite trace to admit any low-complexity two-state description on arbitrarily long late intervals. The scalar constraints do not give it: for example the constant limiting profile \(g=3/2,\ w=2\) passes (1) and lies outside the near-integer runs of A. B is an obstruction *if* a representation exists, not an extraction theorem. Even the first nontrivial uniform extraction claim lacks a mechanism here. Independent checking of the two-sided trace and pole argument is warranted as a separate paper result, not as a claimed route to a prescribed rational seed.
