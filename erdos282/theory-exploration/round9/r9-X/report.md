<!--
SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
-->
# R9-X · Two divisions past the triple, and a denominator obstruction at low growth

**[PROVED — PAPER]** On a fixed infinite positive rational orbit with eventual \(\mu_i\ge1\), only finitely many starts of **three** consecutive rational-square states are possible. This includes the larger constants left by the Round 8 congruences. The new integer in §B1 tends to \(-2032s^4\) but is \(2\bmod4\). It needs no fourth square.

**[PROVED — PAPER]** If pairs nevertheless recur, their starts must consume more than half the remaining log growth excess, with loss \(\lambda_i=\Omega(n_i^{-1/12})\) but excess \(\lambda_i-S_i/2=(8/3+o(1))\delta\), where \(\delta=n_i^{-4/9}\) (§B2). At unrestricted growth a different obstruction eventually forbids two successive square edges with square normalized primitive denominator bases, even allowing arbitrary cancellations (§C).

**[OPEN]** Four states in class 2 at critical height are not excluded. §A gives a sharp obstruction for a specified norm/trace strategy and actual greedy CRT examples with unrestricted entry height, **not** four global class-2 states. Infinitely many isolated square pairs (even \(H=1,Q=4\)), unrestricted all-square tails and the existence of any infinite rational orbit remain separate open questions.

Rigor key: [LEAN VERIFIED], [PROVED — PAPER], [PROOF CANDIDATE], [EXACT COMPUTATION], [CONDITIONAL], [CONJECTURE], [OPEN]. Section labels govern their derivations. No kernel or external priority verification is claimed. Local sources: [R8-X](../../round8/r8-X/report.md), [R8 adversarial audit, X](../../round8/r8-redteam/report_OX.md), [R7-X §5](../../round7/r7-X/report.md). The only inherited four-square result used for comparison is R8-X (1); none of the new proofs uses its numerical cutoff.

**Scope of the square conclusions.**

* **[PROVED — PAPER] Four consecutive squares.** R8-X (1) excludes infinitely many such starts under its log-liminf hypothesis. The new triple exclusion uses eventual \(\mu_i\ge1\), not just that liminf. Neither is a ban on every finite four-state window.
* **[PROVED — PAPER] Infinite all-square tails.** Excluded in the preceding growth regimes; §C also excludes tails repeatedly meeting the two-base obstruction without those growth assumptions. **[OPEN]** Unrestricted slower tails.
* **[OPEN] Infinitely many isolated pairs.** Under eventual \(\mu_i\ge1\), §B1 forces any recurring pairs eventually to be isolated, and §B2 restricts their common history and loss. Neither implies their finiteness.
* **[OPEN] All infinite rational orbits.** Neither square states nor a fixed square class are known here to recur on a general rational orbit.

## Setup · [PROVED — PAPER] inherited facts and conventions

Use ordinary positive late steps, with \(r=A/B\) reduced, \(n=\lceil r^{-1/2}\rceil\), \(r'=r-n^{-2}>0\), \(GA'=An^2-B,\ GB'=Bn^2\). A prime on a state advances one step. Write \(n,m,z,w\) for successive roots,
\[
 e=n-r^{-1/2},\qquad Q_i=\sqrt{B_i}/n_i^{3/2},\qquad
 \mu_i=n_{i+1}/n_i^{5/3}.
\]
Here \(0<e<1\) and \(r'=e(2n-e)/(n^2(n-e)^2)\). In particular \(e\sim n^3/(2m^2)\). With bounded critical ratios tending to 1 we use the more precise
\[
 e=\frac{n^3}{2m^2}\left(1+O(n^{-4/3})\right).
 \tag{1}
\]
Indeed \(e=n[1-(1+n^2/(m-e')^2)^{-1/2}]\); the relative errors are \(O(n^2/m^2+1/m)\). Roots go to infinity on a positive infinite trace since bounded subtractions would exhaust the seed.

## A1 · [PROVED — PAPER] Exact conjugate size and a five-variable obstruction

Take a four-state window of one fixed squarefree class \(C>1\), initially \(C=2\), with \(G_0=G_1=G_2=1\). Write \(A_i=S_i a_i^2,\ B_i=T_i b_i^2\) with coprime squarefree parts and \(S_iT_i=C\). Transport fixes \(T_i\), hence \(S_i\); a prime of \(S_i\) would divide \(A_i,A_{i+1}\) but not \(B_i\), impossible. Thus \(S_i=1,\ T_i=C\). In particular the square-root denominator, not the numerator, carries the irrationality. This reduction is for the uncancelled window.

Set \(\beta_i=\sqrt C\,b_i,\ \beta=\beta_0,\ d_i=a_i n_i-\beta_i,\ E_i=a_i n_i+\beta_i\). For an edge set \(v=a'=\sqrt{dE},\ f=4am\). The five observables will be
\[
 Z=(j_0,j_1,j_2,\Delta,P),\qquad
 \begin{aligned}
 j&=8ad m^2-4v E m+a^2 n^3+3\beta_i^2 n,\\
 h&=f d^2-v^3,\quad p=f^3d^2-3f^2 v^3+3f d E^3-E^4v,\\
 P&=p_1,\quad T=64j_2 h_0,\quad\Delta=P-T.
 \end{aligned}
\]
Thus \(h=d^{3/2}t,\ p=\sqrt d\,t^3\) for R8-X (6). All are in \(\mathbb Z[\sqrt C]\). The star operation sends every \(\beta_i\) to \(-\beta_i\), interchanges \(d_i,E_i\), and **fixes** \(v\); no independent choice of signs across time is allowed.

Suppose \(n\to\infty,\ \beta/n^{3/2}\to Q\in(0,\infty)\) and the four growth ratios tend to 1. In particular the fourth controls \(e_3\), not another class assumption. The following are signed leading equivalents, with each row evaluated in the indicated embedding:
\[
\begin{array}{c|cc}
 & + & *\\ \hline
 j_i &\beta_i^2 n_i^7/(16 n_{i+1}^6)&16\beta_i^2 n_{i+1}^2/n_i\\
 h_0 &\beta^3 n^3/(2m z^2)&16\beta^3 m/n\\
 P &2\beta^5 n^5 m z^5/w^6 &256\beta^5 n^5 z^3/m^3\\
 \Delta &\beta^5 n^9 z^7/(4m^5 w^6)&-16384\beta^5 n m^3 w^2/z
\end{array}                                                    \tag{2}
\]
In particular **on the putative windows themselves**
\[
 \Delta\sim Q^5 n^{-1/6}/4,\quad
 \Delta^*\sim-16384 Q^5 n^{1079/54},\qquad
 N\Delta\sim-4096 Q^{10}n^{535/27}.
 \tag{3}
\]
Any unit rescaling preserves the absolute norm, so the larger of the two scaled absolute values is at least \(\sqrt{|N\Delta|}\). For \(C=2\) a power of \(1+\sqrt2\) balances them to within a constant factor of this bound (round the logarithm of the desired scale). It cannot bring both below one.

**Derivation.** We have \(a\sim\beta_i/n,\ d\sim\beta_i n^2/(2m^2),\ E\sim2\beta_i\). Use \(2j=a^2e[e^2+(4e'-e\sqrt{d/E})^2]\) and \(t=(4ad'-d^2)/\sqrt E\). For the difference one must not subtract equivalents: in R8-X (7) put
\[
 V_i=d_i^2/(4a_i d_{i+1}),\quad U_i=(4e_{i+1}/e_i-\sqrt{d_i/E_i})^2,
 \quad R_0-1=(d_0/E_0)^2(1/(2V_0)-1).
\]
Then \(V_0\sim n^4z^2/(8m^6)\sim n^{-4/9}/8\), \(V_1,U_2,|R_0-1|=o(V_0)\) by (1). Both relevant \(t\)'s are eventually positive and
\(P/T=(1-V_1)^3/[(1+U_2)R_0(1-V_0)]\), so \(\Delta\sim P V_0\). In the other embedding the dominant terms of \(j^*,h^*,p^*\) are \(8aE m^2,f E^2,f^3 E^2\), respectively: the ratio \(v/(f E)\to0\), \(d/E\to0\), and \(v^3/(f E^2)\to0\). In particular \(P^*=o(T^*)\), with exponents \(855/54<1079/54\). This proves (2)–(3).

### What a joint norm or trace can and cannot do

Here is a precise obstruction **in the real transport model**, not an assertion that integer windows exist. Retain the exact successive real equations, the common star operation, critical limits and the requirement that the roots be integers. Drop the requirement that \(a_i,b_i\) all be integers. For any fixed \(Q>0\) there are such profiles on which, simultaneously for every fixed nonconstant polynomial \(F\in\mathbb Q(\sqrt C)[Z]\) of degree \(k\),
\[
 |F(Z)F^*(Z^*)|\ \ge\ n^{16k/3-o(1)},\qquad
 |F(Z)+F^*(Z^*)|\ \longrightarrow\infty.                         \tag{4}
\]
Here the coefficients too are conjugated. In this model these are formal products and sums, not field norms of real variables. This rules out a uniform small-norm or small-trace estimate from the critical real estimates alone, even for fixed polynomial determinants in all three \(j\)'s and both sides of the gap. We extend the product bound to mixed-embedding polynomials of total degree at most four below. The argument does **not** rule out higher mixed degrees, growing coefficients, integer divisibilities, auxiliary variables outside this list, or a rate of convergence forced by a common seed.

To prove it, the leading exponent rows in \((\beta,n,m,z,w)\), in the order of \(Z\), are
\[
 M_+=\begin{pmatrix}2&7&-6&0&0\\2&2&7&-6&0\\2&2&2&7&-6\\
 5&9&-5&7&-6\\5&5&1&5&-6\end{pmatrix},\quad
 M_*=\begin{pmatrix}2&-1&2&0&0\\2&2&-1&2&0\\2&2&2&-1&2\\
 5&1&3&-1&2\\5&5&-3&3&0\end{pmatrix}.
\]
Their determinants are \(-84,34\); their weights at the critical powers, multiplied by 54, are \((0,0,0,-9,15)\) and \((288,480,800,1079,855)\). Distinct monomials therefore have distinct leading Laurent monomials in either table. Within a tied weight they remain distinct after dropping the \(n\)-coordinate, since that coordinate is recovered from the weight.

For clarity, let \((\beta/n^{3/2},m/n^{5/3},z/n^{25/9},w/n^{125/27})\) follow a line from \((Q,1,1,1)\) at parameter \(1/\log n\); round the three roots up. Choose slopes in an open cone making the first three \(\mu\)'s greater than 1 for large \(n\). Set \(e_3=w^{-1/3}/2\), take \(r_3=(w-e_3)^{-2}\), and add the three subtractions backwards, with \(a_i=\beta_i\sqrt{r_i}\). These are actual real ceiling cells by (1) or direct expansion, and \(\mu_3\to1\). All equivalents in (2), expressed with the **varying** scale factors, have relative errors \(O(n^{-\eta})\) for some \(\eta>0\): the discarded ratios above are negative powers with bounded scale factors, including \(V_1/V_0,U_2/V_0,|R_0-1|/V_0\). Rounding costs only a power error too.

The top-weight coefficient of each polynomial after substitution is a nonzero Laurent polynomial in the four scale factors. Choose slopes so none vanishes identically on the line: the first nonzero Taylor homogeneous part for each excludes a proper polynomial zero set, and there are only countably many such sets, each of measure zero. Each leading coefficient then loses at most a fixed power of \(\log n\) for that polynomial. The plus weight is at most \(5k/18\), the star weight at least \(16k/3\), so the trace diverges in absolute value. For the product, take the **same** degree-\(k\) monomial in both tables: the sum of the two maxima is at least the sum of its weights, at least \(288k/54\) by adding the rows of the two weight lists coordinatewise. This proves (4). In particular (3) is not just a pessimistic bound on one unknown conjugate.

### Mixing the two embeddings: the first cancellation and its residual

On the same generic profiles, allowing a further countable slope exclusion, let \(F\) use all ten formal variables \(Z,Z^*\), of total degree \(1\le k\le4\). Let \(\sigma\) interchange the two blocks and conjugate coefficients. Then
\[
 |F\,\sigma F|\ge n^{16k/3-o(1)} .
\]
If the formal trace \(F+\sigma F\) is nonconstant, its absolute value diverges. The qualification matters: antisymmetric expressions can have trace zero identically.

The first collision is real. Put
\[
 A=j_0 j_2\Delta^*,\qquad B=\Delta j_0^* j_2^*,\qquad L=A+B.
\]
The shared Laurent row is \(c=(9,10,-1,6,-4)\) with coefficients \(-64,+64\). For \(L\) the correct leading row and coefficient are instead
\[
 c+(0,-4,10,-8,2)=(9,6,9,-2,-2),\qquad -192.                \tag{4a}
\]
Indeed write \(V_1/V_0\sim n^{-4}m^{10}z^{-8}w^2\), of weight \(-8/27\). In (2) all entries used by \(A,B\) other than \(\Delta\) have relative errors \(O(n^{-4/9})\) **with the varying monomials as main terms**. For \(j_i\) this uses \(U_i=O(n_i^{-4/9})\); for the starred terms the discarded terms cost at most \(O(n_i^{-4/3})\) locally, and \(P^*/T^*=O(n^{-224/54})\). For \(P\) directly use \(\sqrt{d_1}(4a_1 d_2/\sqrt{E_1})^3(1-V_1)^3\), with relative error \(O(n^{-20/27})\). Now
\[
 \frac{\Delta}{P}=1-\frac{(1+U_2)R_0(1-V_0)}{(1-V_1)^3}
 =V_0-3V_1+o(V_1).
\]
Here \(V_1\asymp n^{-20/27}\), \(U_2=O(n^{-100/81})\), \(R_0-1=O(n^{-20/9})\), and \(V_0\) itself has relative error \(O(n^{-4/3})\) against its monomial. Hence after cancellation the first surviving term is \(-3\) times the main term of \(B\) times \(V_1/V_0\), proving (4a). Its weight is \(1063/54\), still large and positive.

**[EXACT COMPUTATION]** Index the ten rows from zero, plus block first. For all nondecreasing tuples of lengths 0 through 4 over these indices, add their rows. Among the 1001 tuples there are 990 distinct sums. For each tuple containing \(0,2,8\), add the correction row \((0,-4,10,-8,2)\) to its sum. The resulting 1001 rows are distinct. The verifier tests the entire finite list, not just the indicated cubic.

**[PROVED — PAPER]** This is the basis change \(A M\mapsto L M\), retaining \(B M\), where \(M\) is 1 or one variable. It is invertible degree by degree. Apply the tied-weight argument above to the changed basis. If a degree-\(k\) monomial outside these pairs occurs, its swapped monomial is also outside them; matching these two terms gives the same \(288k/54\) lower bound on the sum of maximal weights. Otherwise both top homogeneous parts are in the span of the pairs, a space preserved by \(\sigma\). Each has a nonzero term of weight at least \((1063-9)/54\), and twice this exceeds \(4\cdot288/54\). This proves the product assertion. Apply it to the invariant polynomial \(F+\sigma F\) itself for the trace assertion. In particular, mere cancellation of the top conjugate terms in a small determinant is not yet a gap.

**Spacing check for class 2.** Even a prescribed residue in \(\mathbb Z[\sqrt2]/M\mathbb Z[\sqrt2]\) cannot discretize an individual coordinate at those two scales. For any real target pair and any \(\epsilon>0\), an element of that residue approximates the targets with errors \(O(\epsilon),O(M^2/\epsilon)\). Subtract a representative, use the lattice basis \(M u^j,M\sqrt2 u^j\), \(u=1+\sqrt2,\ u^j\asymp\epsilon/M\), and round the two real coordinates in that basis. The product scale is sharp up to constants: differences have absolute norm at least \(M^2\) when nonzero. For example \(M\le n^{1/10},\epsilon=n^{-1}\) suffices even for relative \(o(1)\) in both entries of the \(\Delta\) row. This last rounding is coordinatewise, **not** a way to realize the nonlinear equations integrally.

## A2 · [PROVED — PAPER] Actual CRT shadows with an exact first pair

Fix squarefree \(C>1\), a finite prime test set and any fixed length of at least five roots. There are rational positive ordinary windows with the following simultaneous properties:

* all subtractions uncancelled, all roots pairwise coprime, all successive ratios **within the word** \(\mu\ge1\) tending to 1 as the entry root grows;
* the **first two** states globally of class \(C\); at every displayed state \(B_i=C b_i^2\), and \(A_i\) a unit square to **every** precision at the test primes and at **every** prime of \(B_i\).

The entry height can be taken arbitrarily large. This is a barrier to tests at preassigned places plus the whole historical denominator, not a fixed-height construction.

Enlarge the test set to contain \(2\) and all primes of \(C\), and let \(M\) be its radical product. Use disjoint odd primes outside \(M\) where \(-C\) is a square. Infinitely many exist: for any finite list take a large multiple \(t\) of its product and \(2C\); \(t^2/C+1>1\) avoids the list and \(2C\), and its prime factors work. Give each root two private such primes \(p,q\), and take it of the form \(p^a q^b\). This achieves a root just above each prescribed growing target with relative error tending to zero: the nonnegative multiples of \(\log q/\log p\) are dense modulo one by irrationality (pigeonhole gives a step of arbitrarily small nonzero distance to an integer; successive multiples give a finite mesh). For each fixed mesh and sufficiently large target fill the integer part with a nonnegative power of \(p\), approximating from above. Start arbitrarily large and use the previous root to the \(5/3\) as next target. The first root \(n\) admits \(t_0^2\equiv-C\bmod n\) by simple-root lifting and CRT.

For roots \(n_0,\ldots,n_f\), take the target remainder \(r_1^*=\sum_{j=1}^f n_j^{-2}+n_f^{-4}\). The target \(n^{-2}+r_1^*\) is strictly inside all these ordinary cells for large \(n\): each future tail is \(o(n_j^{-3})\) and positive. Set \(v=M2^k\) and choose
\[
 u\equiv t_0 v\bmod n,\qquad u\equiv1\bmod M\prod_{j=1}^f n_j,
 \qquad
 u/v\ \longrightarrow\ \sqrt{C(1+n^2r_1^*)}+\sqrt{C n^2 r_1^*}
\]
as \(k\to\infty\) for the fixed word. CRT rounding works since the modulus is fixed at this stage. With \(a=(u^2+C v^2)/n,\ b=2uv\), take \(r_0=a^2/(C b^2)\). Then
\[
 (an)^2-C b^2=(u^2-C v^2)^2.
\]
The ratio limit gives precisely the target \(r_0\) in the limit, so eventually the full word is realized. Coprimality of \(u,v\), and \(u\) being a unit at \(2C\), give \((a,Cb)=1\). All roots avoid \(Cb\); by disjointness \(G_i=1\) throughout. Thus the first pair is exact.

At old primes of \(Cb\), \(A_i\) is the initial square times a unit square modulo the prime, and modulo 8 at 2 since \(4\mid b\). At a prime of a used root \(n_j\), \(A_i\) for \(i>j\) is \(-C\) times a unit square modulo that prime, by denominator transport. These unit tests lift to arbitrary precision: adjust the root by a multiple of \(p^a\) for odd \(p\), or by \(2^{a-1}\) at precision \(2^a,\ a\ge3\). This proves the assertion. The seed varies, and the test omits numerator primes outside the specified places; this is exactly where a global nonsquare can remain.

## B · [PROVED — PAPER] The common suffix for recurrent pairs

Now take a **single fixed seed** with eventual \(\mu_i\ge1\) and suppose square pairs recur. We recall why the common suffix is legitimate. On a square edge write \(r=(a/b)^2,\ r'=(a'/b')^2\), \(d=an-b,\ E=an+b,\ c=\sqrt G\). Then \(ca'=\sqrt{dE},\ cb'=bn\). R8-X (6),(8) give an integer \(j\ge1\) with
\[
 2j=a^2 e\,[e^2+(4e'-e\sqrt{d/E})^2].
 \tag{5}
\]
In fact \(j=8ad m^2-4c a' E m+a^2 n^3+3b^2 n\). Since \(e\le(1/2+o(1))n^{-1/3},\ e'=o(n^{-1/3})\) and \(d/E=o(1)\), \(Q_i\ge4-o(1)\) on the pairs. The exact product
\[
 Q_t/Q_i=\prod_{j=i}^{t-1}G_j^{-1/2}\mu_j^{-3/2}
\]
is nonincreasing in \(t\). Hence \(Q_i\to Q\ge4,\ G_i=1\) eventually, and \(\sum\log\mu_i<\infty\) there. All late \(B_i\) are squares by transport back from later squares, so \(b_{i+1}=b_i n_i\) even through nonsquare states. Late roots are pairwise coprime. At every used \(n_i\), the numerator at a later square is minus a unit square modulo \(n_i^2\). Thus all late roots are odd and all their prime factors are \(1\bmod4\).

On every late pair let \(H=1\) for even \(b\) and \(2\) for odd \(b\). This is constant. By the coprime factorization of \(dE\), write
\[
 d=Hx^2,\quad E=Hy^2,\quad a'=Hxy,\qquad
 k=4axm/H-y^3=\frac{4ax}{H}e'-\frac{x^4}{y}.
\]
Indeed \(an\) must be odd by reduction modulo 4, and the gcd of the two factors is \(H\). The last equality follows from \(4abn=H^2(y^4-x^4)\). Thus
\[
 s_i=\frac{j_i}{H^2}=\frac{H(k^2+x^6)}{2a}\in\mathbb Z_{>0},
 \qquad s_i\longrightarrow s=\frac{Q^2}{16H^2}.
 \tag{6}
\]
For integrality, \(a\) is odd and \(j_i\) integral, so when \(H=2\), \(a\mid k^2+x^6\); the limit follows from (1),(5). Hence \(s_i=s\) eventually **on pairs only**. In particular
\[
 x^2\sim\frac{Q}{2H}n^{1/6},\quad
 k\sim \frac{2Q}{H}x n^{-1/18},\quad
 k^3/x\longrightarrow D_*=\frac{4Q^4}{H^4}=1024s^2.
 \tag{7}
\]
For \(H=1\), \(a\equiv1\bmod4\) because every prime of \(a\) sees a unit square root of \(-1\) from \(x^2+y^2=2an\). Odd \(x,k\) give \(s\equiv1\bmod4\). Also \(s\equiv n-4\bmod8\): use the polynomial for \(j\), noting \(4\mid b,\ m\) odd. For \(H=2\) the late relation \(A_{j+1}\equiv A_j-1\bmod8\) forces pair starts to have the same index modulo 8, since \(a\) is odd at starts.

## B1 · [PROVED — PAPER] No recurrent triples at critical growth

**Local statement.** Even for varying seeds, there is no sequence of uncancelled \(H=1\) triples with \(n\to\infty,\ b/n^{3/2}\to Q\in(0,\infty)\) and \(\mu_0,\mu_1,\mu_2\to1\). These are three growth ratios, for errors at states 0, 1, 2. State 3 need not be square. With the common-suffix argument and the odd-denominator spacing, this proves finiteness of triples for every fixed infinite rational orbit with eventual \(\mu_i\ge1\).

For the local statement (5)–(7) hold on both edges with the **same** eventual integer \(s\), by \(b'=bn\) and \(\mu_0\to1\); no infinite recurrence is needed here. Denote the first \(k\) by \(K\), the next \(x,k\) by \(X,L\), and put \(W=X^2\). Then
\[
 K y=4a W-x^4,\qquad 2sa=K^2+x^6,\qquad 2sxy=W^3+L^2.
\]
The first identity is the formula for \(k\) with \(a'e'=W\). Use three signed integers
\[
 D=4x(K^2+x^6)-K W^2,\qquad
 E_*=2x^2D-sK W,\qquad F=E_*D-sK^2L^2 .
\]
They satisfy
\[
\begin{aligned}
 DW &= 2s x^5+K L^2,\\
 E_*W &= 2x^2 K L^2+sD-4s xK^2,\\
 2x^2 F &= E_*^2+s^2 K D-4s^2 xK^3 .
\end{aligned}                                                     \tag{8}
\]
The first is R8-X (5) divided by \(s\). For the second substitute \(DW\) into \(2x^2DW-sKW^2\), and for the third expand \((E_*+sKW)E_*\) with the second. The last two divisions are the new step; no division modulo a nonunit occurs.

In powers of \(x\), (7) yields \(W\sim(2/Q)^{2/3}x^{10/3},\ K\asymp x^{1/3},\ L\asymp x^{5/9}\). Therefore
\[
 D\sim 2s x^5/W,\qquad E_*=O(x^{1/9}),\qquad
 KD/x^2\to 2s(4Q^4)^{1/3}(Q/2)^{2/3}=32s^2 .
\]
In particular the \(E_*^2\) term after division tends to zero, not merely to a bounded error. The last line of (8) gives
\[
 F\ \longrightarrow\ \tfrac{s^2}{2}(32s^2-4\cdot1024s^2)=-2032s^4.
\]
But all \(x,K,X,L\) are odd and \(s\equiv1\bmod4\). Thus \(D\equiv-K,\ E_*\equiv-(2+s)K\), and \(F\equiv2\bmod4\). The limit is \(0\bmod4\), a contradiction. This disposes in particular of the \(5\bmod12\) survivors of the Round 8 triple test. It is not a claim about every small triple or about triples under a log-liminf alone.

## B2 · [PROVED — PAPER] Quantized loss and a historical character for separated pairs

Let \(\lambda_j=\log\mu_j\ge0,\ S_i=\sum_{j\ge i}\lambda_j\) on the common suffix. Then \(\log(Q_i/Q)=3S_i/2\). The following conclusions hold at all late pair starts under recurrence:
\[
 \boxed{\quad
 \lambda_i-S_{i+1}=(16/3+o(1))n_i^{-4/9},\qquad
 \liminf_{\text{pair starts }i}x_i\lambda_i\ \ge\ \frac{1}{9D_*}.\quad} \tag{9}
\]
Consequently the pair consumes strictly more than half of \(S_i\), but the residual \(S_{i+1}\sim\lambda_i\) cannot be arbitrarily small relative to \(n_i^{-1/12}\). For any later pair start \(t\), \(S_t\le S_{i+1}<S_i/2\), regardless of the intervening states. For \(H=1,Q=4\), the lower bound in (9) is \(1/9216\); in particular \(\mu_i-1=o(n_i^{-1/12})\) on recurrent starts is impossible. This is stronger than convergence and summability without a rate.

**Proof of (9).** Put \(\delta=n^{-4/9}\). In (5),
\[
 U=(4e'/e-x/y)^2=(16+o(1))\delta,\qquad
 V=\frac{e x}{4e'y}=(1/8+o(1))\delta
\]
by (1), \(x/y\sim n^{-2/3}/2,\ e'/e\sim n^{-2/9}\). Since \(a=Q_i\sqrt n(1+O(n^{-4/3}))\), the exact equality \(j=Q^2/16\) yields \(0=3S_i-6\lambda_i+16\delta+o(\delta)\) on taking logs. This is the first assertion. Next use \(k=(4ax/H)e'(1-V)\), \(x^2=ae/H\), **without** replacing the varying \(\mu\)'s by 1 in the leading product. This gives
\[
\begin{aligned}
 \log\frac{k^3}{D_*x}
 &=6S_i-3\lambda_i-6\lambda_{i+1}-\tfrac38\delta+o(\delta)\\
 &=3\lambda_i+6S_{i+2}-\tfrac38\delta+o(\delta).
\end{aligned}                                                       \tag{10}
\]
Indeed \(k^3/x=64a^4 e(e')^3(1-V)^3/H^4\), and \(n^2 n^{-1/3} m^{-1}=\mu_i^{-1}\). The first part of (9) gives \(\lambda_i\ge(16/3+o(1))\delta\), more than enough for strict positivity in (10). Now \(k^3-D_*x\) is a **positive integer**, so \(k^3-D_*x\ge1\). Thus the log is at least \(\log(1+1/(D_*x))\), and at most \((9+o(1))\lambda_i\) by \(S_{i+2}\le S_{i+1}<\lambda_i\). This proves (9) and makes \(\delta=o(\lambda_i)\). The argument uses the next **loss**, not a second square edge.

**Full skipped interval.** For late pair starts \(i<t\), put
\[
 R=\prod_{i<j<t}n_j,\quad U=n_iR,\quad V=Rn_t,\quad b_t=b_i U.
\]
Use Jacobi symbols, with denominator 1 allowed. Then
\[
 \boxed{\displaystyle
 \left(\frac{b_i}{V}\right)=
 \left(\frac{2}{U}\right)\left(\frac{H}{V}\right),\qquad
 \left(\frac{V}{p}\right)=\left(\frac{\epsilon_p}{p}\right)
 \quad(p\text{ odd},\ p\mid b_i),}
 \tag{11}
\]
where \(a_t\equiv\epsilon_p a_i U\bmod p^{2v_p(b_i)}\), \(\epsilon_p\in\{1,-1\}\).
Indeed the square recurrence modulo \(b_i^2\) gives these two possible local signs by coprimality, not one common sign. At \(p\mid b_i\), \(a_i n_i\) and \(a_t n_t\) both have character \((H/p)\) by their respective signed factors. Division gives the second formula. Thus \(V\) must be a square modulo **every odd split prime power** of \(b_i\), including the entire earlier root history.

For \(i\le j<t,\ p\mid n_j\), transport modulo \(p\) instead gives \(a_t^2\equiv-(b_i U/n_j)^2\). Either square root of \(-1\) has sign \((2/p)\) since \(p\equiv1\bmod4\). Using \(a_t n_t\equiv Hx_t^2\) gives
\[
 (n_t/p)=(2H/p)(b_i/p)((U/n_j)/p),
\]
where the last symbol has numerator \(U/n_j\). Multiply with multiplicities over \(U\). The cross terms cancel by reciprocity between the disjoint split roots; hence \((n_t/U)=(2H/U)(b_i/U)\). At the two starts \((b_j/n_j)=(H/n_j)\) for \(j=i,t\) since \(b_j\equiv-Hx_j^2\bmod n_j\). Substituting \(b_t=b_i U\) and using reciprocity once more proves (11).

For example with \(H=1,Q=4\), both endpoint roots are \(5\bmod8\). If \(v_2(b_i)\) is even and every odd prime \(3\bmod4\) in \(b_i\) has even order, then \((b_i/V)=1\) by the second formula and reciprocity. Hence \((2/U)=1\): an **odd** number of intermediate roots must be \(5\bmod8\). The extra hypothesis on old factors cannot simply be erased. Neither (9) nor (11) implies a divergent total loss for arbitrarily sparse starts.

## C · [PROVED — PAPER] Two consecutive square denominator bases are impossible late

Here there is **no** lower growth hypothesis beyond ordinary greedy subtraction, no stabilization of cancellations and no assumption on the parity of the root. On a square edge define
\[
 g=(b,n),\quad q=n/g,\quad \ell=b/g,\quad H=(aq-\ell,aq+\ell),
 \qquad J_{\rm den}=H\ell/2 .
\]
This base is an integer. It is \(\ell/2\) for even \(\ell\) and \(\ell\) for odd \(\ell\); it is not the division label of R7-X.

For one fixed infinite rational seed:

1. On all sufficiently late square edges \(J_{\rm den}\) cannot be a perfect power of exponent \(\ge3\).
2. A square \(J_{\rm den}\) requires \(b=n^{2+o(1)},\ g=n^{o(1)}\). Even in this maximal-height regime it is impossible to have **two adjacent square edges both with square \(J_{\rm den}\)** sufficiently late. Thus in a hypothetical all-square tail at least one of every two neighboring bases must have a prime of odd order, and neither can be a higher power.

This targets the slow end: if the log growth has liminf \(>3/2\), even single square bases are eventually absent by the geometric height bound below. At liminf \(3/2\) that height argument alone does not dispose of two consecutive ones.

### Height and the primitive factors

The fixed-seed bound \(B_i\le B_0\prod_{j<i}n_j^2\) and \(n_{j+1}\gg n_j^{3/2}\) give \(b_i\le n_i^{2+o(1)}\) at square states. Indeed one may sum backwards at any exponent \(1<\theta<3/2\) to obtain \(\log b_i/\log n_i\le1/(\theta-1)+o(1)\), then let \(\theta\) increase to \(3/2\); a strictly higher eventual exponent gives a strict saving. Also \(m\le n^{3+o(1)}\) at a square edge since \(m-1<b'\le bn\). Thus subpower bounds at the next state remain subpower in \(n\).

By \((aq,\ell)=1\) and the square identity, \(aq\) is odd (otherwise the square difference is \(3\bmod4\)); \(H=1\) or 2 and
\[
 aq-\ell=Hx^2,\quad aq+\ell=Hy^2,\quad
 u=(g,Hxy),\quad a'=Hxy/u,\quad b'=bq/u .
\]
Indeed \(Hxy\) is coprime to \(q\ell\), so \(c=gu\). The factors
\[
 U=H(y+x)/2,\quad V=H(y-x)/2
\]
are coprime integers: for \(H=1\) use coprime odd \(x,y\), and for \(H=2\) use opposite parity. They obey
\[
 UV=J_{\rm den},\qquad (U-V)^2=H^2 x^2=\frac{2UV e}{n-e}<\frac{2UV}{n-1}. \tag{12}
\]
In particular \(V\sim U\) and \(U\le n^{1+o(1)}\). If the product is a \(k\)-th power with \(k\ge3\), both are \(k\)-th powers. Then \(U-V\ge U^{1-1/k}\ge U^{2/3}\) since \(R^k-(R-1)^k\ge R^{k-1}\) for \(R=U^{1/k}\). Equation (12) forces \(U>((n-1)/2)^{3/2}\), impossible.

### Eliminating a common large divisor

For a square base write \(U=R^2,V=S^2\), and set \(L=R-S>0,\ Y=R^2+S^2,\ Z=RS\). Then
\[
 Hx=R^2-S^2,\quad Hy=Y,\quad b=2g Z^2/H,\quad
 Haq=R^4+S^4=(Y^2+2L^2Y-L^4)/2.                    \tag{13}
\]
By (12), \(L^2Y\le(U-V)^2<Y^2/[2(n-1)]\). Thus \(Y>2(n-1)L^2\), while \(b\asymp gY^2\). The height bound implies \(Y=n^{1+o(1)}\), \(g,L,u=n^{o(1)}\) and \(b=n^{2+o(1)}\).

Suppose the next edge also has square base. Mark its data with primes. By the same estimates \(g',L'=n^{o(1)}\). Denominator transport in (13) gives
\[
 d=H u g',\qquad k=d Z'/Z,\qquad k^2=d H'n .
\]
In particular \(k\) is an integer, since a rational with integral square is integral, and \(k=n^{1/2+o(1)}\). The first numerator \(a'=Hxy/u\) implies \(Y\mid Hu a'\), hence \(Y\mid Hu(R'^4+S'^4)\). Now
\[
 R'^4+S'^4=L'^4+4L'^2 Z'+2Z'^2,\qquad 2Z=Y-L^2 .
\]
Multiply by \(2d^2\), put \(Z'=kZ/d\), and reduce modulo \(Y\) **before** taking the quotient. This gives the signed integer
\[
 D=\frac{Hu(2d^2 L'^4-4d L'^2 L^2 k+L^4 k^2)}{Y},
 \qquad T=2Hu d^2 L'^4>0.
\]
All factors except \(k,Y\) have subpower size, so \(|D|,T\le n^{o(1)}\) and \(DY\equiv T\bmod k\). On the other hand (13) gives \(k^2\mid d H'g(Y^2+2L^2Y-L^4)\). Multiply by \(D^2\) and reduce modulo \(k\):
\[
      k\ \mid\ d H'g\,\big[T^2+2L^2TD-L^4D^2\big].                \tag{14}
\]
The bracket cannot vanish. For \(D=0\) it is \(T^2\); otherwise \(T/(L^2D)\) would solve \(z^2+2z-1=0\) over the rationals. The right side is a nonzero integer of absolute value at most \(n^{o(1)}\), smaller than \(k\), a contradiction. No assumption that \(u=1\), \(H=H'\), or that \(n\) itself is a square entered (14).

**[OPEN]** A nonsquare base may still split into two very close coprime factors. The step \(2Z=Y-L^2\) with a small **integer** \(L\) is not justified for such factors. Thus (14) is not a proof against all slow all-square tails.

## Seven-point assessments

Each row assesses the indicated result, including its stated consequences. “New” means relative to R8-X and its audit only.

| Result | 1. New vs R8 | 2. Status | 3. Infinite-family scope | 4. Explicit question answered? | 5. New capability | 6. Transfer | 7. External priority |
|---|---|---|---|---|---|---|---|
| A1 (2)–(3) | Exact conjugate and optimal unit balancing scale | [PROVED — PAPER] unconditional | All stated uncancelled fixed-class windows; balancing in class 2 | No rescue by unit scaling of this gap | Computes the true opposite size and residue lattice tradeoff | Locates the need for additional integer structure | Unverified |
| A1 (4)–(4a) | Full-rank leading tables and the residual after a cubic trace cancellation | [PROVED — PAPER] unconditional; (4) expressly a real-model obstruction | Every fixed nonsquare class on the stated uncancelled profiles; all fixed polynomials in five observables in (4), mixed through degree four | Norm/trace strategy limited; four-state existence not decided | Separates genuine conjugate growth from a loose norm bound | Tests proposed algebraic gaps before attempting a termination argument | Unverified |
| A2 | Same rational seed through a whole finite word, first pair exact, all historical places | [PROVED — PAPER] unconditional | Every fixed length and finite test set, unbounded entry heights | Gives CRT shadows, not four global classes | Passes arbitrary local precision and the real ceilings simultaneously | Shows why a common height or extra places must enter such a test | Unverified |
| B1 | Two further exact eliminations from R8-X (5) | [PROVED — PAPER] unconditional | All critical primitive even-denominator triples, then both parities on fixed recurrent traces | Yes: the surviving critical triples of R8-X §2.1 | Removes one square state and does not need a fourth error | Strengthens the rational-square subcase; no global termination implication | Unverified |
| B2 (9)–(10) | Signed next-order loss and integer overshoot | [PROVED — PAPER] unconditional | Every spacing of recurrent starts under eventual \(\mu\ge1\), both parities | Excludes fast convergence on starts, not all isolated pairs | Quantifies the budget shared by distant windows | Necessary tests on the same rational orbit, including the minimum constant | Unverified |
| B2 (11) | Character identity across the skipped interval | [PROVED — PAPER] unconditional | All sufficiently late pairs of starts on the common suffix | Gives a parity test, not a general exclusion | Correlates the intervening product with every old split prime power | Uses the same transported denominator through nonsquare cuts | Unverified |
| C (12) | Power spacing in the primitive denominator | [PROVED — PAPER] unconditional | Every sufficiently late square edge | Excludes all exponents at least three and restricts square bases | Requires near-maximal height even for an isolated square base | Applies without a lower growth band | Unverified |
| C (13)–(14) | Two-modulus elimination of a shared factor | [PROVED — PAPER] unconditional | All fixed infinite rational seeds, arbitrary cancellations and ordinary growth | Yes for consecutive square bases, no for unrestricted slow tails | Works at the minimal log growth without a signed four-state estimate | Restricts primitive denominator exponents in potential square-tail constructions | Unverified |

## [EXACT COMPUTATION] Reproduction and boundaries

From the lab root run:

~~~sh
python3 -B theory-exploration/round9/r9-X/verify_r9_x.py
~~~

The verifier uses only the standard library and integer or rational arithmetic. It constructs the leading matrices from the factors, checks determinants, mixed rows and weights, and uses polynomial coefficients in \(\mathbb Z[x,K,s,W]\) for all three residuals in (8), eliminating \(K L^2\) rather than sampling triples.

* A2 uses \(C=2,\ M=2310,\ v=M2^{400}\) and roots \(83,2027,328331,1563648851,2106519463017227\). It checks exact ceilings and reduction, tenth powers of the five test primes and the squared earlier roots. The global class-2 flags are **yes, yes, no, no, no**.
* B1 gives residuals \(0,0,0\) and residue set \(\{2\}\bmod4\). In B2 the formal columns \((a,b,n)=(1,12,13),\ (a',b',m)=(5,156,1217)\) have signed squares \(1,25\) and \(77^2,79^2\); at 3 the sign is minus. These are not ordinary ceilings. The 98 R7-X local controls check both normalizations; they are not assumed to obey a future monotone loss budget.
* C checks (14) on two exact subtraction chains with different parities and nontrivial cancellation, deliberately **not** greedy. On the ordinary triple starting at \((881/7200)^2\), roots 9 and 20, the first base is \(400\), the next is \(20\). Thus the second square-base hypothesis is substantive.

Observed exit 0, final line: **[EXACT COMPUTATION] R9-X PASS**. None of these finite controls certifies an infinite-orbit conclusion.

## Audit Revision Log (Post R9-RT-X)

R9-RT-X found a \(+2\lambda_i/3\) correction in (10): \(n^{5/3}/m=\mu_i^{-1}\). The original coefficients \(-11/3,7/3,25/3\) become \(-3,3,9\). The bound \(3/(25 D_*)\) in (9) becomes \(1/(9 D_*)\), and \(3/25600\) becomes \(1/9216\). The loss and its excess over half the budget have distinct scales. The verifier derives the log vector and checks the raw cubic coefficient in a formal specialization, separately from local controls and the finite global trace.
