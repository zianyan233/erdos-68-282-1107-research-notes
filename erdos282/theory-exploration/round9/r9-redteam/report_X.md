<!--
SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
-->
# R9-RT-X · Independent audit of Square Greedy

## Executive verdict table

References are to lines of `r9-X/report.md` unless prefixed **py** (the submitted verifier) or **R8** (`round8/r8-X/report.md`). The substantive defect is in **(10)**. It invalidates the proof of one numerical constant, not strict positivity, the rate obstruction, or the triple theorem.

| Claim | Verdict | Finding |
|---|---|---|
| Setup, (1), 22–34; inherited four-square comparison, 13–18 | PASS | Correct late-step and fixed-seed scopes. |
| Common suffix, parity, (5)–(7), 154–185 | PASS | Stabilization is along pair starts only. |
| Local triple exclusion, (8), 189–219; global consequence, 7, 17–19, 344 | PASS | Exact integer contradiction for each fixed positive finite limiting height. |
| First assertion of (9), half-budget and geometric decay, 223–236 | PASS | The difference has coefficient \(16/3\). |
| Expansion (10), 239–244 | FAIL | Algebraic error of \(2\lambda_i/3\), not an admissible remainder. |
| Positive integer gap, rate exclusion, comparable residual, 229, 244, 345 | PASS WITH MINOR REVISION | Correct the slope in the proof; these conclusions survive. |
| Second assertion of (9), 227–229, 244 | PARTIAL / NEEDS FIX | Proof gives \(1/(9D_*)\), not \(3/(25D_*)\). No counterexample orbit is asserted. |
| Opening “overshoot”, 9 | PASS WITH MINOR REVISION | Distinguish the size of the loss from its excess over half the budget. |
| Both characters in (11), historical prime powers and parity example, 246–268, 346 | PASS | No square hypothesis in the gap. |
| Primitive normalization, height, (12), 270–303, 347 | PASS | Both parities, variable exponents and cancellations covered. |
| Square-base size, (13)–(14), adjacent obstruction and tail consequences, 279–284, 305–333, 348 | PASS | The required upper bound on the next root follows on an edge. |
| Class reduction, conjugates, (2)–(3), unit and lattice bounds, 38–76, 127, 341 | PASS | Common star and signed constants correct. |
| Real profiles and (4), 80–98, 342 | PASS | Fixed polynomials over the stated countable field, not all integer trajectories. |
| Cubic residual (4a), mixed product and trace, 100–125 | PASS | All 11 collisions resolved, including every quartic multiple. |
| CRT shadows, 129–152, 343 | PASS | Exact first pair and all specified local places, no fixed-height conclusion. |
| Reproduction and finite controls, 350–364 | PASS WITH MINOR REVISION | Output reproduced. The B2 arithmetic check assumes the erroneous coefficient. |
| Open boundaries, 11, 15–20, 85, 136, 219, 268, 333 | PASS | None of the arguments establishes general termination or external priority. |

## Detailed findings by probe

### §B1 · Setup, suffix and triple exclusion

**Lines 24–34, 156–165.** A bounded root subsequence would subtract a fixed positive amount infinitely often. For large \(n\), the cell gives
\(0<r'<(n-1)^{-2}-n^{-2}=O(n^{-3})\), so \(m\gg n^{3/2}\).
With \(h=n^2/(m-e')^2\), \(e=n(1-(1+h)^{-1/2})\); the relative error in \(n^3/(2m^2)\) is \(O(n^2/m^2+1/m)\), giving (1). On a square edge the integer \(dE\) is a rational square, hence an integer square. Its root and \(bn\) reduce by \(c=\sqrt G\). Put
\[
 t=4am\sqrt d-E^{3/2}=(4ac d'-d^2)/\sqrt E.
\]
The equality uses \(E^2-d^2=4abn\). Expanding \((t^2+d^3)/(2a)\) gives the polynomial on line 161, since \(E^3+d^3=2an(a^2n^2+3b^2)\). Also \(t/(a\sqrt d)=4e'-e\sqrt{d/E}\). This verifies (5), including integrality and strict positivity, with precisely R8 lines 118–129, 176–180.

Under eventual \(\mu\ge1\), \(e\le(1/2+o(1))n^{-1/3}\), \(e'=O(n^{-5/9})\), and \(a=Q_i\sqrt n/(1-e/n)\). Thus \(1\le j\le(1+o(1))Q_i^2/16\) at pairs. Denominator transport gives the exact quotient on lines 163–165. Recurrence and monotonicity force a positive limit at least 4; the nonnegative log decrements are summable, so only finitely many integer \(G>1\) occur. Later square denominators pull back through \(B'=Bn^2\). Now \((B,n)=1\) at every cut (a common prime would cancel), so all later roots are mutually coprime. Modulo a used root squared the later square numerator is minus a unit square. This rules out even roots modulo 4 and nonsplit odd primes. No assumption that the intervening numerators are squares was used.

**Lines 167–191.** On an uncancelled pair, \((an,b)=1\). Even \(an\) would give \(3\bmod4\) in the square difference. Hence \((d,E)=(d,2b)=H\); dividing each by \(H\) gives coprime factors of a square, so both are squares. From \(4abn=H^2(y^4-x^4)\) and \(a'=Hxy\) one gets line 170 and \(t=H^{3/2}k\). Therefore \(j/H^2=H(k^2+x^6)/(2a)\); for \(H=2\), \(a\) odd and \(a\mid4(k^2+x^6)\) suffice. Equations (1),(5) now give (6). Moreover
\[
 x^2=ae/H\sim Q n^{1/6}/(2H),\qquad
 k\sim (2Q/H)x n^{-1/18},\qquad k^3/x\to4Q^4/H^4.
\]
Here the subtracted term in \(k\) has relative size \(e x/(4e'y)\sim n^{-4/9}/8\). Thus \(D_*=1024s^2\).

For \(H=1\), \(x,y\) are odd, \(4\mid b\), \(k\) odd. Every prime of odd \(a\) sees a square root of \(-1\) by \(x^2+y^2=2an\) and coprimality. Thus \(a\equiv1\pmod4\), and \(2as\equiv2\pmod8\). The polynomial for \(j\) reduces to \(n-4\pmod8\) when \(m\) is odd. For odd \(b\) the late recursion subtracts one modulo 8, so starts with \(A_i\equiv1\) lie in one residue class modulo 8. In fact a primitive odd-denominator first edge has even \(a'\), precluding the next primitive edge. Oddness of \(x,K,X,L\) is guaranteed in the **two uncancelled even-denominator edges**, not arbitrary greedy triples with cancellation.

**Lines 191–208, (8).** Let
\(u=Ky-4aW+x^4, v=2sa-K^2-x^6, w=2sxy-W^3-L^2\).
These vanish by the overlap \(a'e'=W\) and the common value in (6). With the definitions of line 197, subtract right from left in the three rows of (8). The exact residuals in the full seven-variable integer polynomial ring are
\[
 C_0=Kw-2sxu-4xWv,\qquad 2x^2 C_0,\qquad 2sx^2 K C_0.
\]
This also checks the specialization of R8 lines 71–76. There is no inversion of \(K\) or a residue class; \(s>0,W>0,x>0\).

**Lines 210–219.** Write \(c_W=(2/Q)^{2/3}\), \(c_K=(4Q^4)^{1/3}\). As \(x\asymp n^{1/12}\), \(X\asymp x^{5/3}\), one has \(W\sim c_W x^{10/3}, K\sim c_Kx^{1/3}, L\asymp x^{5/9}\). In \(D\), the main and secondary exponents after division by \(W\) are \(5/3,-17/9\); the relative secondary order is \(x^{-32/9}\). In \(E_*\) the three exponents **after division** are \(1/9,-5/3,-5/3\). Hence
\[
 \frac{E_*^2}{2x^2}=O(x^{-16/9}),\qquad
 \frac{KD}{x^2}=2s\frac{c_K}{c_W}(1+o(1))+O(x^{-32/9})=32s^2+o(1).
\]
Also \(K^3/x=1024s^2+o(1)\). Thus
\(F=(16-2048)s^4+o(1)=-2032s^4+o(1)\).
The unknown convergence errors need only be little-oh for **fixed** \(s\); no power rate is implied for them. Modulo 4, \(W=L^2=K^2=1\), \(D=-K\), \(E_*=-(2+s)K\), so \(F=2\), even independently of the residue of \(s\). The limit is a multiple of 4.

The local hypotheses ensure \(b'/m^{3/2}\to Q\) and the third ratio controls \(e_2\); both integral labels converge to the same fixed number and thus coincide eventually. This is not uniform over unbounded \(Q\) or drifting heights. On one recurrent orbit the suffix argument supplies exactly these limits. No fourth square, or mere log-liminf in place of monotonicity, is hidden here.

**R8 survivors.** R8 lines 106–114, 165 give necessary labels, not realized unbounded triples: modulo 3 the second edge forces \(3\nmid xy\), \(X^2=Y^2=1\), hence \(Ky=a-1\) and \(2sa=a\) in that field. Together with the mod-4 test this gives \(5\bmod12\). I checked all odd input classes modulo 12 for \(s=5,17,29,41,53,65,89\), including composite split support. R8's exact diagonal \(s=5,x=X=1,K=L=3\) gives \((D,E_*,F)=(37,59,1778)\), satisfying (8) but with \(b=0\), not a greedy triple. The symbolic contradiction covers every fixed surviving label.

### §B2 · Loss and skipped characters

**Lines 223–236.** With \(\delta=n^{-4/9}\), \(e'/e\sim n^{-2/9}\), \(x/y\sim n^{-2/3}/2\). Thus \(U=(16+o(1))\delta\) (cross and square errors of orders \(n^{-8/9},n^{-4/3}\)) and \(V=(1/8+o(1))\delta\). From \(2j=a^2e^3(1+U)\), \(j=Q^2/16\), \(Q_i/Q=\exp(3S_i/2)\),
\[
 0=3S_i-6\lambda_i+16\delta+o(\delta).
\]
Consequently \(\lambda_i-S_{i+1}=(16/3+o(1))\delta>0\); every subsequent start has \(S_t<S_i/2\).

**Lines 237–244, fatal to the printed constant.** Keep both varying ratios. Since \(k^3/x=64a^4e(e')^3(1-V)^3/H^4\),
\[
 a^4=Q_i^4n^2(1+O(n^{-4/3})),\quad
 e=\tfrac12 n^{-1/3}\mu_i^{-2}(1+O(n^{-4/3})),\quad
 (e')^3=\tfrac18 m^{-1}\mu_{i+1}^{-6}(1+O(m^{-4/3})).
\]
The product \(n^{2-1/3}/m=\mu_i^{-1}\) contributes **one** more inverse power, not \(5/3\). The corrected (10) is
\[
 \log\frac{k^3}{D_*x}
 =6S_i-3\lambda_i-6\lambda_{i+1}-\tfrac38\delta+o(\delta)
 =3\lambda_i+6S_{i+2}-\tfrac38\delta+o(\delta).
\]
The discrepancy \(+2\lambda_i/3\) cannot be absorbed because \(\lambda_i\ge(16/3+o(1))\delta\). In particular the corrected lower coefficient in units of \(\delta\) is at least \(16-3/8+o(1)>0\). This proves \(k^3-D_*x\ge1\) eventually without assuming that integer is nonzero. But the upper slope from \(S_{i+2}\le S_{i+1}<\lambda_i\) is **9**, not \(25/3\). Hence
\[
 \log(1+1/(D_*x))\le (9+o(1))\lambda_i,\qquad
 \liminf x_i\lambda_i\ge 1/(9D_*).
\]
For \(H=1,Q=4\) this is \(1/9216\). The loss is still \(\Omega(n^{-1/12})\), as is \(\mu_i-1\sim\lambda_i\); now \(\delta=o(\lambda_i)\) and \(S_{i+1}\sim\lambda_i\). The excess **above half** is only \((8/3+o(1))\delta\). Recovering the printed bound needs more information, e.g. an upper ratio \(S_{i+2}/\lambda_i\le8/9+o(1)\) on unit-gap starts. The budget inequality alone permits a ratio tending to 1. This is a proof gap, not disproof of the stronger conditional inequality by an infinite example.

**Lines 246–268, (11).** Write \(B_j=b_j^2\). Unrolling the actual numerator recursion gives
\[
 a_t^2=a_i^2 U^2-\sum_{i\le j<t}(b_i U/n_j)^2.
\]
Modulo each old odd \(p^{2v_p(b_i)}\), the square roots differ by a local sign since their sum and difference cannot both vanish modulo \(p\). Dividing the two unit characters of \(a_j n_j\equiv Hx_j^2\) gives \((V/p)=(\epsilon_p/p)\). For split \(p\) this lifts to every power. At \(p\mid n_j\) only the negative summand indexed by \(j\) survives. Either root of \(-1\) has character \((-1)^{(p-1)/4}=(2/p)\); hence
\((n_t/p)=(2H/p)(b_i/p)((U/n_j)/p)\).
Multiplying with multiplicities cancels each pair of distinct root factors by reciprocity. Therefore
\[
 (b_i/V)=(b_i/R)(H/n_t)(n_t/U)
 =(b_i/R)(H/n_t)(2H/U)(b_i/U)
 =(2/U)(H/V),
\]
using \((b_i/n_i)=(H/n_i)\), since \(-1\) is a square there. This includes \(R=1\). For \(s=H=1\), both endpoints are \(5\bmod8\); the specified even old valuations and split-prime test give \((b_i/V)=1\), forcing an odd number of intermediate \(5\bmod8\) roots. No universal parity rule follows without the old factors.

**Concrete gap tests.** The following are actual uncancelled greedy traces starting at \((a/b)^2\). The first edge is globally square, \(A_2\) nonsquare. The later edge is tested **locally**, not asserted globally: \(A_3,A_4\) are nonsquares over the integers. Each listed extra prime sees a nonsquare at 2 and unit squares at 3 and 4.

| \(a,b\) | Roots | Extra prime |
|---|---|---|
| 428569, 2047364 | 5, 17, 53, 773 | 7 |
| 1826569, 8734684 | 5, 17, 61, 1069 | 11 |
| 5461213, 27055064 | 5, 37, 257, 5317 | 67 |

The checks impose the signed-factor tests at all historical places and the end root before comparing characters. For the first trace the signs at \(11,19,31,79\) are respectively \(-,+,-,+\). A separate \(H=2\) greedy construction uses root 17 and even powers of eight disjoint split primes, with seven intervening cuts and square \(V\); it tests the old positive sign and fresh factors. These are controls of the modular proof, not examples of two global recurrent starts. The proof above covers actual global endpoints without an existence assumption.

### §C · Primitive denominator bases

**Lines 270–301.** With \(g=(b,n)\), \(q=n/g,\ell=b/g\), one has \((aq,\ell)=1\), and \((aq)^2-\ell^2\) is a positive integer square. Even \(aq\) would force odd \(\ell\) and residue 3 modulo 4. Thus \(H=(aq-\ell,2\ell)\) is 1 for even \(\ell\), 2 otherwise. This proves integrality of \(J_{\rm den}\), even if \(n\) is even. The divided factors are coprime squares \(x^2,y^2\); \(y>x>0\). For \(H=1\) both roots are odd; for \(H=2\) their squares sum to odd \(aq\). Thus \(U,V\) are coprime integers (a common odd prime divides \(x,y\), and they cannot both be even). Also \((Hxy,q\ell)=1\) by reducing the square difference at each such prime. Reducing \(gHxy/(bn)\) therefore removes exactly \(gu\), \(u=(g,Hxy)\).

Now \(UV=H\ell/2\), \(e/(n-e)=(aq-\ell)/\ell\), giving (12) with strict inequality since \(0<e<1<n\) late. In particular \(U>V\ge1\), excluding \(UV=1\); \(V/U\to1\) by dividing (12) by \(UV\).

**Lines 279–288, 303–314.** The height estimate uses a fixed initial denominator. Eventually \(n_{j+1}\ge n_j^\theta\) for each \(1<\theta<3/2\), so the earlier log sum is at most \(\log n_i/(\theta-1)+O_\theta(1)\). Thus \(b\le n^{2+o(1)}\) and \(U\le n^{1+o(1)}\); a higher log-liminf gives a strict power saving. If \(UV\) is a \(k\)-th power, coprimality gives \(U=R^k,V=S^k\) with \(R>S\ge1\). Even for varying \(k\ge3\),
\[
 U-V\ge R^{k-1}\ge U^{2/3},\qquad U^{4/3}<2U^2/(n-1).
\]
This forces \(U>((n-1)/2)^{3/2}\), impossible. No assumption on the sign of a chosen power representation is needed.

For squares choose positive roots; \(L=R-S\ge1\), \(2Z=Y-L^2\). Then \(Haq=U^2+V^2=Y^2-2Z^2\), giving (13). Since \(L^2Y\le (U-V)^2<Y^2/(2(n-1))\) and \(b=2gZ^2/H\asymp gY^2\), the height bound forces \(Y=n^{1+o(1)}, b=n^{2+o(1)}, g,L,u=n^{o(1)}\). A single square base is therefore excluded under the strict log saving.

**Lines 314–331.** An upper bound to transfer primed estimates really is needed, but is automatic: \(m-1<b'/a'\le b'\le bn\le n^{3+o(1)}\) on this edge. Thus \(g',L'=n^{o(1)}\), \(H'\le2\), \(d=Hug'=n^{o(1)}\). Equating \(2g'Z'^2/H'=b'=2Z^2n/(Hu)\) gives \((dZ'/Z)^2=dH'n\); the denominator in lowest terms must be 1. Hence \(k=n^{1/2+o(1)}\).

Since \(Hu a'=(Hx)Y\), \(Y\mid Hu H'a'q'=Hu(R'^4+S'^4)\). Put \(r=k(Y-L^2)=2dZ'\). Multiplication by \(2d^2\) yields
\[
 2d^2L'^4+4dL'^2r+r^2
 \equiv 2d^2L'^4-4dL'^2kL^2+k^2L^4\pmod Y.
\]
After multiplication by \(Hu\), division by \(Y\) is exact, defining signed \(D\). The constant term \(T=2Hud^2L'^4\) is a strictly positive integer; \(DY\equiv T\pmod k\). The numerator of \(D\) is \(O(n^{1+o(1)})\), hence \(|D|,T\le n^{o(1)}\). By (13),
\(dH'g(Y^2+2L^2Y-L^4)=2Ha k^2\).
Multiplication by \(D^2\) and reduction modulo \(k\) prove (14) without cancelling any common factor. The bracket is \((T+L^2D)^2-2(L^2D)^2\), nonzero by irrationality of \(\sqrt2\) if \(D\ne0\), otherwise \(T^2>0\). The entire nonzero multiple has size \(n^{o(1)}<k\), a contradiction. No comparable small integral \(L\) follows merely from close nonsquare factors.

### §A1–A2 · Conjugate sizes, exhaustion and CRT

**Lines 38–76.** Uncancelled transport preserves the squarefree denominator part. A prime of the fixed numerator part would divide two consecutive numerators but not the old denominator, contradicting subtraction. Thus \(S=1,T=C\). In the real identities replace \(b\) by \(\beta\), \(c=1\). Expanding \(d^{3/2}t,\sqrt d\,t^3\) using \(v^2=dE\) gives exactly \(h,p\) on lines 44–46. The common conjugation swaps \(d,E\) but fixes \(v\); independently changing signs would not preserve integer transport.

Locally write \(N,M,J\) for three roots and \(B=\beta_i\). The leading factors are \(a\sim B/N,\ d\sim BN^2/(2M^2),\ E\sim2B,\ d'\sim BNM^2/(2J^2)\). Thus \(j\sim d^3/(2a)\), \(t\sim4ad'/\sqrt E\), giving \(h\sim B^3N^3/(2MJ^2)\) and \(p\sim2B^5NM^5/J^6\) by direct substitution. In the star block \(8aEM^2,fE^2,f^3E^2\) dominate; for instance \(v^3/(fE^2)=O((N/M)^4)\), and in \(p^*\) the other ratios are \(O((N/M)^4)\) or smaller. Thus \(P^*/T^*=O(n^{-224/54})\).

For the small difference, \(E_1=E_0^2 R_0/(2a_0)\) follows by adding \(2\beta_1\) to \(d_1\). Substitute \(t_i=4a_i d_{i+1}(1-V_i)/\sqrt{E_i}\) and \(2a_2j_2=d_2^3(1+U_2)\); cancelling \(a_{i+1}^2=d_i E_i\) gives line 76, matching R8 lines 137–153. Both \(V_0,V_1=o(1)\), so this quotient is defined eventually. The first correction is \(V_0\sim n^4z^2/(8m^6)\). The resulting rows in order \(j_0,j_1,j_2,\Delta,P\) are
\[
 M_+=\begin{pmatrix}2&7&-6&0&0\\2&2&7&-6&0\\2&2&2&7&-6\\5&9&-5&7&-6\\5&5&1&5&-6\end{pmatrix},
\quad M_*=\begin{pmatrix}2&-1&2&0&0\\2&2&-1&2&0\\2&2&2&-1&2\\5&1&3&-1&2\\5&5&-3&3&0\end{pmatrix}.
\]
The coefficients are \((1/16,1/16,1/16,1/4,2)\), \((16,16,16,-16384,256)\). Exact elimination gives determinants \(-84,34\). Dotting with \((81,54,90,150,250)\) gives \((0,0,0,-9,15)\), \((288,480,800,1079,855)\). Hence the norm coefficient is \(-4096Q^{10}\), exponent \(1070/54=535/27\). A unit preserves absolute norm; rounding the balancing exponent of \(1+\sqrt2\) costs a bounded factor.

**Lines 80–98.** Each full-rank block separates exponent vectors; at tied weight the omitted \(n\)-coordinate is recoverable. The cone of slopes includes successive root slopes each larger than \(5/3\) times the previous one, starting positive. Rounding is a power error, backward tails of size \(O(N^{-10/3})\) lie strictly in the cells, and \(e_3=w^{-1/3}/2\) gives \(\mu_3\to1\). Distinct top Laurent monomials give a nonzero analytic coefficient near the positive base point. Each first nonzero Taylor form excludes a null set of slopes; countability gives a single admissible line. A fixed logarithmic loss cannot reverse a strict weight gap. The star maximum is at least \(288k/54\), the plus maximum at most \(15k/54\). For the product, adding weights of the same degree-\(k\) term gives at least \(288k/54\). This proves the real-model assertion, not a uniform assertion for every profile.

**Lines 102–125.** The shared row is \((9,10,-1,6,-4)\) with coefficients \(-64,+64\). In \(\Delta/P\) the terms through order \(n^{-20/27}\) are \(V_0-3V_1\): \(U_2=O(n^{-100/81})\), \(R_0-1=O(n^{-20/9})\), and \(V_0V_1,V_1^2=o(V_1)\). The relative error of the \(V_0\) monomial is \(O(n^{-4/3})\), of \(P\) it is \(O(n^{-20/27})\), and all other factors of the two cubic terms cost at most \(O(n^{-4/9})\). Thus only the ratio \(V_1/V_0\sim n^{-4}m^{10}z^{-8}w^2\), of weight \(-8/27\), survives first. Its coefficient is \(-3\cdot64=-192\), row \((9,6,9,-2,-2)\), weight \(1063/54\). No term of equal order remains to cancel it.

Independently the verifier expands the **raw** \(j,h,p\) by exact Laurent series, using \(n_i\sqrt{r_i}=\sqrt{1+(n_i/n_{i+1})^2(n_{i+1}\sqrt{r_{i+1}})^2}\) and final variable \(\rho=e_3/w\) of weight \(-500/81\). It propagates discarded weight bounds and requires every reported leading weight to exceed them. It does not insert the proposed correction into the cubic.

Weak compositions give \(1,10,55,220,715\) tuples by degree. Grouping all 1,001 gives 990 rows; the complete list of nonsingletons is exactly \(\{AM,BM\}\) for \(M=1\) or one of ten variables. Replacing only \(AM\) by \(LM\) preserves a basis and gives 1,001 distinct rows. Outside these pairs swapping preserves the matched-term bound; inside them both degree parts survive and \(2(1063-9)>4\cdot288\). The same slope argument works, and applying the product estimate to the invariant trace proves divergence only for a nonconstant formal trace.

**Line 127.** The scaled unit basis has embedding sizes \(O(\epsilon)\) and \(O(M^2/\epsilon)\); rounding its coefficients after translating the residue gives both errors. Nonzero differences have absolute norm at least \(M^2\). For the stated example \(n^{-1}=o(n^{-1/6})\), \(n^{6/5}=o(n^{1079/54})\). This is coordinatewise spacing, not simultaneous integral transport.

**Lines 131–152.** Taking \(t\) divisible by \(2C\) and the excluded primes makes \(t^2/C+1\) coprime to them, yielding fresh odd primes admitting \(\sqrt{-C}\). Private pairs give disjoint support. Irrational log ratio gives a finite one-sided mesh of any prescribed accuracy; sufficiently large targets allow nonnegative remaining exponents. A diagonal choice through finitely many targets gives the claimed limits from above. Simple roots lift over all factors of \(n\). All prescribed future tails are positive \(o(n_j^{-3})\), including the final \(n_f^{-4}\).

For fixed word the two CRT moduli are coprime. Rounding in the resulting progression costs \(O(M\prod n_j/v)\) in \(u/v\). With \(D=n^2r_1^*,\ t=u/v\), the limit obeys \(t/\sqrt C=\sqrt{1+D}+\sqrt D\), so \((t+C/t)^2/(4C)=1+D\) in the limit. The congruence at \(n\) makes \(a\) integral; the others give \((u,Cv)=1\). Any prime of \(Cb\) is excluded from \(a\) by \(an=u^2+Cv^2\); all roots avoid \(Cb\) and one another. Hence no cancellation, and the second numerator is exactly \((u^2-Cv^2)^2\). At entry places the numerator stays the transported initial square modulo \(Cb^2\); at each used root \(h\) it is \(-C\) times a unit square modulo \(h^2\). Odd units lift by invertibility of twice the root; at 2 an odd square modulo 8 suffices by toggling the \(2^{j-1}\) bit to lift modulo \(2^{j+1}\). Height is not controlled. Independent examples for \(C=2,3\) both give global flags yes, yes, no, no, no.

### Submitted verifier audit · lines 350–364

The submitted command ran with exit 0 and the stated final line. That is a reproduction result, not a validation of (10).

| Python lines | Coverage and gaps |
|---|---|
| 1–14, 301–309 | Standard library, assertions required, all five groups actually called. |
| 16–72 | Determinants, weights and full tuple enumeration are real tests. The code supplies the coefficients and correction row, uses the leading \(T\) row for \(P\), and never computes the residual coefficient \(-192\) from the raw observables. Lines 40–41 compare literals. |
| 75–139 | Correct integer ceiling, specific word and flags, tenth powers and squared historical roots. The roots use offsets squared plus 2, not a numerical test of the private-prime density argument. No all-precision test at unknown factors of \(u\). The independent check also lifts over the full odd initial denominator and sixth powers of used roots. |
| 142–198 | Legitimate polynomial elimination of \(KL^2\) and all odd classes mod 4. Lines 196–197 check supplied exponents and constants, not their derivation. |
| 201–225 | Jacobi routine and negative sign at 3 check out: \(5\equiv-13\bmod9\), \(5\cdot1217\pm156=79^2,77^2\) respectively. The columns are adjacent, not greedy. Lines 217–219 assume \(11/3\) and test arithmetic consequences only. |
| 226–252 | The 98 controls test local normalizations and mere nonzero gaps. Reconstructing via \(y\equiv-t\bmod Hx,\ ky\equiv-x^4\bmod(4a/H^2)\) gives 49 positive gaps per parity. This does not test future summability, (10), or the liminf. |
| 255–298 | Two valid non-greedy eliminations with opposite parity changes: \((k,D,T)=(180,442800,6912000),(480,-6451200,82944000)\). The ordinary example has bases \(400,20\); the script tests nonsquareness of the latter, not equality to 20 by assertion. It does not test the height argument. The independent sweep checks 5,142 greedy edges across six cancellation/parity types and two polynomial reductions. |

## Honest progress assessment

The new triple exclusion removes the fourth square under stronger growth control. The inherited comparison (R8 lines 13–18, 167–205) instead needs only log-liminf at least \(208/125\) for **four** states. Checking its exponent chain with \(h=42/83,u=277/166\) gives the three error exponents strictly below the lower \(V_0\) exponent and final gap exponent \(-8472676/162109375\). That comparison is not a premise for (8).

The loss and character constraints restrict separated pairs but do not exclude arbitrarily sparse starts. At ordinary growth alone, the denominator results obstruct higher powers and consecutive square bases, not general close coprime factors. The class-2 calculations limit a particular norm/trace method; CRT shadows do not realize four global class-2 states at critical height. No result forces recurrent squares or fixed class on every infinite orbit. General termination and unrestricted slow all-square tails remain unresolved.

## Exact required revisions

1. Lines 239–244: change \(-11/3\) to \(-3\), \(7/3\) to \(3\), and \(25/3\) to \(9\) in the loss calculation. Retain the strict positivity argument with the corrected coefficients.
2. Lines 227–229: substitute \(1/(9D_*)\) and \(1/9216\), or supply an independent strengthening. Clarify line 9: the loss itself has the stated lower order, not its excess over half.
3. Python lines 217–219: derive the exponent vector from \(m,e,e',a,x,k\) before testing positivity and the upper slope. Keep formal, local and global controls explicitly separate. Add a direct cubic residual check and nonempty skipped intervals to strengthen coverage.

## Reproduction

From the lab root:

~~~sh
python3 -B theory-exploration/round9/r9-redteam/verify_r9_rt_x.py
~~~

Observed exit status: **0**. The verifier requires detection of the discrepancy in (10) and verifies the corrected algebra. Success does not certify the printed coefficient.
