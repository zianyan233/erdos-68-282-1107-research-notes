<!--
SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
-->
# Task 048 · R8-RT-OX · Independent adversarial audit

## Executive summary

**[PROVED — PAPER] R8-X (1) survives intact.** For a fixed infinite ordinary rational orbit the stated liminf, including equality at \(208/125\), excludes infinitely many four-square starts. I get the same negative exponent \(-8472676/162109375\). No parity restriction, no cap on cancellations, no lower bound on the density of windows and no fifth square are needed. The strict cutoff of **this estimate** is the unique root above 1 of \(6L^4-13L^3+12L^2-14L+4=0\), strictly between 1.662781059771628 and 1.662781059771629. This does not establish exclusion at that root or its optimality for the problem.

**[PROVED — PAPER] R8-O Theorems 1–4 survive in their stated mathematical settings.** T1 uses polynomials in the accumulators over the rational-function coefficient field; clarify that convention. The value extension works separately from the formal classification. T2 needs the **common** cap for its deduction of strict descent. T3 is a local derivative loss, not an impossibility theorem. T4 is an open-family exclusion, except for its explicit finite head-2 argument. No repairable gap or failure in these main conclusions was found.

**[EXACT COMPUTATION] The cap distinction has a real witness.** From \(19521/16813829\) an actual payment of 863 is followed by a four-row interval with \(c=38,\ c'=44,\ g_i=9\). Increments \(31,49,85,193\) are all \(4\bmod9\), all individually smaller than their own heads. This breaks only the weakened statement, not O:95–106. Likewise a real square triple has \(V_0=625/404>1\); positivity of the signed factors is an eventual estimate, not a ceiling axiom.

## Verdict ledger

O, X denote the respective `report.md` files; o, x denote `verify_r8_o.py` and `verify_r8_x.py`. Numbers are 1-based physical lines of the supplied versions. An equation number belongs to its own track. “FAIL” on a deliberately weakened or strengthened claim is **not** a failure of the source theorem.

Rigor key: **[LEAN VERIFIED]** kernel checked; **[PROVED — PAPER]** argument supplied; **[PROOF CANDIDATE]** pending proof review; **[EXACT COMPUTATION]** finite exact check; **[CONDITIONAL]** requires an extra hypothesis not established; **[CONJECTURE]** proposed but unproved; **[OPEN]** undecided. No kernel check is claimed. Verdict scale: PASS, PASS-WITH-MINOR-FIX, REPAIRABLE-GAP, FAIL. Section labels govern the ensuing derivations.

| Source | Verdict | Rigor | Finding |
|---|---|---|---|
| O:12–31 (1) | PASS | [PROVED — PAPER] | Correct signed boundary; stop before any zero gap. |
| O:35–52,73–79 (2)–(3) | PASS-WITH-MINOR-FIX | [PROVED — PAPER] | State the polynomial coefficient field explicitly; literal polynomials in all variables have a smaller ring. |
| O:54–71 (4)–(6) | PASS | [PROVED — PAPER] | Multiplicity, pole signs, order two and direction of shear checked. |
| O:73–79 | PASS | [PROVED — PAPER] | Coprime pair, products, fixed parameters, real embedding and rational nullspace survive. |
| O:83–91; R7-O:84–128 | PASS | [PROVED — PAPER] | One everywhere-active finite-alphabet stream per higher order. Jump specialization only for masks. |
| O:95–99 (7) | PASS | [PROVED — PAPER] | Single cap \(K<c\); \(p^2\mid g\) alone does not imply erasure. |
| O:101–124 T2 (8) | PASS | [PROVED — PAPER] | Length bound independent of cap, descent with cap, fixed-increment unpaid tail impossible. |
| O:95,106,124,151 **without common cap** | FAIL | [EXACT COMPUTATION] | Paid-to-paid \(38\to44\); weakening even to every \(k_j<a_j\) fails. |
| O:115–122,126–143; o:20–113 | PASS | [EXACT COMPUTATION] | Transfer sets, perturbation and actual terminating replays reproduced. |
| O:147–153 T3 | PASS | [PROVED — PAPER] | Exact loss \(p-1+E\); local inverse branches exist. |
| O:157–170 T4 | PASS | [PROVED — PAPER] | Full disk, adaptive exit, fixed other inputs and finite CRT. |
| O:174–197 (9); o:116–136 | PASS | [EXACT COMPUTATION] | Exact 13-edge necessary graph; no default rank needed for live edges. |
| O:197–205 (10); o:137–162 | PASS | [PROVED — PAPER] | Head 2 dies also at L4; two dyadic classes coalesce at depth 3. |
| O:207; R7-G:209–222 | PASS-WITH-MINOR-FIX | [PROVED — PAPER] | “Only in a fee” means among head/fee factors: raw gap also equals 37. Clarify which variable is a unit. |
| X:7–11,26–62 (2)–(4) | PASS | [PROVED — PAPER] | Exact shared columns, final gap need not be a square. |
| X:64–93 (5) | PASS | [PROVED — PAPER] | Divisions, supports, prime powers and both Jacobi signs check. |
| X:95–114 | PASS | [PROVED — PAPER] | Mod 16 and mod 3 agree. \(J=2\) impossible for the stated triples; \(s=5\) diagonal only modular. |
| X:118–153 (6)–(7) | PASS | [PROVED — PAPER] | Integral signed products, both \(H\), uncapped \(c_i\). |
| X:147–163,188–194 **as universal edge positivity** | FAIL | [EXACT COMPUTATION] | Negative \(t\) occurs outside the asymptotic argument. Source only needs eventual positivity. |
| X:155–165 §2.1 | PASS | [PROVED — PAPER] | Four ratios, three square edges; gap order \(n^{-1/6}\). |
| X:169–186 (8)–(9) | PASS | [PROVED — PAPER] | Fixed-seed height, positive error, large-\(e'\) branch excluded. |
| X:188–205,13–18 (1) | PASS | [PROVED — PAPER] | All strict margins hold, including cancellation cost and sign of the \(z\)-exponent. |
| X:211–224 (10) | PASS | [PROVED — PAPER] | All three radical coefficients negative; norm bound is weaker. |
| X:228–248 | PASS | [PROVED — PAPER] | Support restriction needs uncancelled suffix; algebraic integers are not a real unit lattice. |
| X:250–261 | PASS | [PROVED — PAPER] | Stabilization and spacing use eventual \(\mu\ge1\) and recurrence, not (1) alone. |
| X:263–293; x:15–209; O:211–217; o:60–174 | PASS | [EXACT COMPUTATION] | Source replays agree; assertion coverage limitations below. |
| O:8,91,153,209; X:20,165,248,261 | PASS | [OPEN] | No universal termination, unrestricted four-square exclusion, or exclusion of all isolated pairs follows. |

## O · Formal and value assertions

### O:12–31,54–71 — [PROVED — PAPER]

On a fresh nonterminal row \(n=x+s\), \(0<s<2\), \(x'=x(x+s)/s\). Since \(an=b+d\) and \((a,d)=1\), \((d,bn)=(d,b^2)\). Odd \(n,b,g\) give the parity change and the unique gap representative modulo \(2a\). For the indeterminate \(X\),
\[
 z-q=s/[X(X+s)]=Z,\quad zq=Z/s,\quad q^2=Z^2-z^2+2Z/s.
\]
Thus \(Z/s=a/(bn)\) on the path. With \(F_i(z)=-z^2+w_i z\), \(F_i(z)-F_{i+1}(Z)=q^2+w_i q\) for \(w_{i+1}=w_i-2/s_i\). The sum before cut \(N\) is \(-x_0^{-2}+x_N^{-2}-w_N/x_N\). The unweighted corrected version omits the last term. Since \(1/s_i\le a_i\le2^ia_0\) and \(x_{i+1}>x_i^2/2\), both endpoints vanish in the infinite case. Each weight decreases by more than 1. A terminal \(s=0\) is not another transport row.

In (4) a negative or nonreal pole pulled back through \(r\) preceding maps costs at least \(2^r\) total pole order. No earlier forcing point maps there: zero and \(-s\) go to zero and \(h-s>0\) stays positive. For a positive pole take the negative preimage strictly below \(-s\) first. Count multiplicities even at ramification. Infinity doubles with no forcing. Thus past a fixed left margin the only possible pole is zero, and the value at infinity is constant. At \(h-s_i\), \(f_i(h-s_i)>0\), so descending pole orders kill all shifted coefficients, using distinct shifts and orders.

The involution fixes \(f_i\) and sends \((z,q)\) to \((-q,-z)\). In the difference of (4) with its transform only \(P_i(z)\) and \(-\sum u_{\ell,i}(-z)^\ell\) contribute principal parts at zero. This gives precisely (5) after removing the common constant. The roots \(-z,q\) have sum \(-Z\), product \(-Z/s\); their power sums obey the stated recursion. \(H_2=Z^2+2Z/s\) (the factor 2 matters); thereafter the second coefficient in sign-normalized form increases by \(1/s\) per order. Comparing the two top coefficients gives (6), with a **minus** in the second equation. For fixed multipliers a nonzero top coefficient is constant and the next coefficient strictly monotone. The number of permitted values is bounded independently of the multipliers even on finite strings. Descend finitely many orders; the surviving first coefficient is constant. Conversely \(z=q+Z\) gives exactly the surviving invariants.

### O:35–52,73–79 — [PROVED — PAPER]

Take a nonzero reduced pair in \(\mathbb Q(X)[V,W]\) (zero is trivial). Substitution first identifies the old coefficient field with \(\mathbb Q(f_i(X))\). Extension to \(\mathbb Q(X)\) cannot create a common irreducible factor: in a finite normal closure multiply the distinct monic conjugates of such a factor, normalizing by a fixed monomial order. Their product descends and divides both. Scaling by nonzero rational functions and translating are automorphisms in \(V,W\). Equality of fractions now leaves one scalar for both polynomials. For each product exponent the top sum monomial survives translation. Any two different exponents give the displayed ratio in O:73–77. The local degree at zero is 1, and only the \(U\) scale contributes there, by \(-2\delta_U\) per step. Bounded order forces \(\delta_U=0\). The negative-preimage test now works on zeros as well as poles, since no nonreal forcing divisors remain. At each \(h-s_i\) the other scales are units and both ratio terms regular nonzero; hence \(\delta_h=0\). A common product monomial cancels.

The admissible \(c\)'s form a rational subspace, with \(\eta\) unique for each \(c\); take a finite basis on a common tail. Use its translated forms as algebraically independent coordinates \(Y\) and complete using a rational linear complement. Over \(K=\mathbb Q(Y)\), renormalize the pair by a leading complementary coefficient. The top homogeneous parts separately satisfy pure composition; degree doubles backwards so they are constant in \(X\) and stage on a tail. If some top degree is positive, a nonzero coefficient vector of its gradient in characteristic zero gives (4) one degree down, in the complementary span. A transcendence tuple in \(\mathbb R\) gives an injective embedding of \(K\), not a numerical approximation. The pole proof works over \(\mathbb C\), the order argument over \(\mathbb R\). A nonzero complementary solution (with a common first coefficient \(\eta\)) would solve a finite rational linear system for all recurring letters. Row reduction gives a nonzero rational one; \(\eta\) alone cannot be nonzero. Contradiction. Pure composition then leaves just \(K\).

**Wording fix, O:52,79.** Polynomial means in \(V,W\) over \(\mathbb Q(X)\); the affine change and intersection with \(K\) give \(\mathbb Q[Y]\). If it means polynomial also in \(X\), take only the kernel of \(\eta\): one can choose at most one basis direction with nonzero \(\eta\), and any positive degree in that direction produces a pole at zero. For instance the unmasked first-power accumulator plus \(1/X\) is not in \(\mathbb Q[X,V,W]\). This does not affect the field claim.

### O:83–91 — [PROVED — PAPER] Value extension, not inferred from the field alone

I checked the interval argument against R7-O:16–47,51–80,84–128. Here is the dependency check. Write \(L_i=\log x_i=\lambda_0 2^i+O(i+1)\), \(\lambda_0>0\), by summing the \(O(i+1)\) error in log doubling and using \(x_{i+1}>x_i^2/2\). The old product factors are nonzero after the stipulated initial shift. A new summand has denominator dividing a fixed alphabet denominator times \(n_i^\ell\); a product common denominator and bounded sum give total prefix log height \(O(L_i)\). Per-row cost is \(\ell\log n_i+O_{\rm alphabet}(1)\), not uniform over unbounded alphabets. Up to reciprocal order \(D-1\) only \(O(\log D+1)\) rows enter, since \(z'=sz^2/(1+sz)\). Their \(s\)'s have log height \(O(i+\log D+1)\). The expansion \(\rho z^\ell(1+sz)^{-\ell}\) has uniform remainder at the required truncation by bounded \(s,\rho\) and \(z'\le2z^2\). The same holds for shifted sums and inverse future products near zero. Coefficient log heights are \(O_D(i+1)\) for fixed data.

On intervals \([a,b)\) with bounded-window span of active jumps, a bounded-degree nonzero integral relation \(P\) of log height \(o(L_a)\) and value \(\le e^{-L_b/2}\) in absolute value is impossible as follows. For prefix dimension \(m\) and height sum \(\le C L_i\), take separate degrees \(N,N\) in \(z\) and all prefixes, \(D=\lceil(C+4)N\rceil+2\). Vanishing through order \(D-1\) modulo a nonconstant \(P\) costs at most
\[
 D\left[\binom{N+m}{m}-\binom{N-\deg P+m}{m}\right] < (N+1)\binom{N+m}{m}
\]
for large fixed \(N\). A constant cannot be that small. Fixed-size division and minors give a nonzero integral auxiliary polynomial of log height \(o(L_i)\). After trimming the right end the evaluation is \(\le\exp(-DL_i+o(L_i))\), whereas a nonzero rational value is \(\ge\exp(-(C+1)NL_i-o(L_i))\), including the cost of \(b_i^N\). Thus there are actual zeros. Bounded-degree coefficient polynomials of log height \(o(L_i)\) cannot vanish at \(x_i\) by leading-term dominance. This persists under fixed-length pullbacks.

Normalize by the leading accumulator monomial. A lone product monomial cannot vanish. Long agreeing strings are impossible by the product test or (4)–(6): each higher order has just one multiplier and its weight is never zero, so that multiplier vanishes. Constant first weight on the interior annihilates every interior jump, and bounded-window span finishes. In a sufficiently long fixed window either pull a smaller leading monomial to the start or subtract two disagreeing adjacent normalized forms and pull back the difference. Pullback is injective. This lowers the leading monomial at every retained start. The list is finite and each degree increase and end loss is fixed before the interval limit. The final pure coefficient zero is impossible.

For sparse jumps, actual first-weight prefix = jump prefix minus \(w_{i-1}/x_i\); **only** use the jump coordinates for transverse specialization. A least-dimensional span \(E\) of letters supporting arbitrarily long late intervals has bounded-window span there by finiteness of possible smaller spans. Extend to the first exit \(b\), which exists if the recurring jumps span the full space and \(E\) is proper. Transverse rational prefixes \(r_a\) stay fixed until then; limit minus prefix is \(v_b^\perp/x_b+O(1/x_{b+1})\). Specializing a minimum-degree relation costs \(O_P(L_a)\) in log height and gives value \(\le\exp(-L_b+O_P(L_a))\) after clearing. Restart halfway to get the preceding contradiction unless the specialized polynomial is identically zero eventually. All higher powers **stay active**. For nonzero \(E\), differentiate in active first-weight directions and pass to the limit; minimal degree forces the derivatives to vanish identically. For \(E=0\), pass to a fixed nonzero exit letter, use first-order Taylor expansion multiplied by \(x_b\), and remove that direction by the same argument. Recurring span projects onto the quotient; repeat until there are no mask directions. Conversely an eventually constant combination has rational value by telescoping. This proves the claimed equivalence, not independence of duplicate higher orders or a uniform measure for sparse masks.

## O · Fees, switches and openness

### O:95–143 — [PROVED — PAPER] T2

The unpaid updates add \(k_j\); the last gives \(g_ic'=c+\sum k_j\). Write \(E=v_p(b)>0,\ N=v_p(n)\). If \(p\mid g\), the relation \(d=an-b\) and reducedness force \(p\mid b,n\). If \(N\ne E\), \(v_p(d)=\min(N,E)\), leaving denominator order \(\max(N,E)\). If equal, erasure is exactly \(v_p(g)=2E\), equivalently \(v_p(d)\ge2E\); strict excess can put \(p\) into the next head. Checks: \((a,b,n,d,g)=(11,81,9,18,9)\) leaves denominator 81, whereas \((14,183,15,27,9)\) gives \(3/305\).

At length at least \(2p-1\), counting inclusively, \(L=i-(p-1)\) and its \(p-1\) predecessors are available. Walk back from \(d_i\equiv0\bmod p^2\) through exactly \(p\) increments to get \(a_L\equiv-pk\), order one. The preceding \(p-1\) normalized heads are \(1,\ldots,p-1\); label integrality at \(L\) forces \(b_L/k=-1\bmod p\). The transfer is \(t\mapsto t(t+A+1)/A\); the singleton inverse set forces the whole preceding block onto the fixed residue \(-1\).

Multiplying (8) by \(a_j\) gives \(b_j(b_j+a_j+k_j)+a_jk\) on both sides. At normalized head 1 both \(b_j+k\) and \(b_j+a_j\) vanish mod \(p\); the perturbation term is already zero mod \(p^2\). The lock thus gains a digit, preserved on all remaining unit heads. At \(L\), \(b_L+k_L\equiv0\bmod p^2\); dividing by \(a_L\) loses at most one digit. The unpaid output is \(-k\bmod p\), preserved through the input at \(i\). This contradicts \(p\mid b_i\) **without** assuming erasure. Thus \(l\le2p-2\) and, since \(K<c\),
\[
  g_i c'\le c+lK < (2p-1)c < p^2c\le g_i c.
\]
Indeed \(p^2-1-(2p-2)=(p-1)^2>0\). The same cap gives \(l>p^2-1\) if a payment at least \(p^2\) does not decrease the head.

For a common residue only mod \(p\), the preceding block remains locked mod \(p\) but \(a_L\) may have higher order. Substitution of \(t=-1+py,\ k_j/k=1+p\epsilon_j\) gives \(y'=((A-1)y-\epsilon_j)/A\) mod \(p\). The first multiplier is zero; the coefficient from position \(A\) through the block is \(-A^{-1}\prod_{r=A+1}^{p-1}(r-1)/r=-1/(p-1)=1\bmod p\). Thus \(\Delta=y_L+\epsilon_L\) sums all \(p\) offsets. For order one, \(\Delta=0\) preserves the lock and is impossible; for higher order integrality requires zero. At 3 the coefficient \(1=-2\bmod3\) gives exactly O:131. This is necessary, not sufficient.

With fixed increment, \(p\mid g_i\) excludes \(p\mid k\) by coprimality. Infinitely many consecutive qualifying payment intervals imply infinite strict descent even if primes switch. On an unpaid fixed-increment tail a label prime persists forever in the denominator. If it does not divide \(k\) a future head is divisible by it, impossible. Yet repeating a label prime would force a payment, so a finite prime set cannot supply the infinitely many labels \(>1\). This last argument is not for variable increments or arbitrary mixed fees.

### O:95,106,115–143 — [EXACT COMPUTATION] Cap attack and replays

The rowwise inequality \(k_j<a_j\) is automatic from \(d_j<2a_j\). It cannot be violated by a genuine fresh positive-increment row. What can be removed is the **simultaneous** \(k_j\le K<a_j\) for all rows, equivalent here to \(\max k_j<c\). I generated candidate heads by requiring odd increments in one unit class mod 9, \(9\mid d_i\), \(d_i>9c\), and solvability of the adjacent label congruences. Lifting the denominators and checking a paying predecessor yields this fully ordinary witness, independently replayable by integer division:

| row | \(a\) | \(n\) | \(d\) | \(g\) | \(k_j\) |
|---|---:|---:|---:|---:|---:|
| preceding |19521|863|32794|863|13273|
| 1 |38|442471|69|1|31|
| 2 |69|107820749733|118|1|49|
| 3 |118|6797853144265477135175|203|1|85|
| 4 |203|26861454530926128075197907997026599430397407|396|9|193|

Start with \(b=16813829\); the predecessor leaves the same denominator. Each listed odd label satisfies \((n-2)a<b<na\), recomputing \(b'=bn/g\). The four increments are \(4\bmod9\); \(38+358=396=9\cdot44\). Last \((b,n)=(6,3)\bmod9\), so even erasure holds. Here \(l=4=2p-2\) and no \(K<38\) works. This is not a fixed-increment counterexample.

| \(p\) | \(B_p\) | \(D_p\) |
|---:|---|---|
|3|2|0,1|
|5|1,2,4|0,3|
|7|1,2,3,4,6|0,5|
|19|18|0 through 17|

The seed \(14/5851\) starts at 419; heads 14–17 take \(+1\) and fees \(1,1,1,9\), last residues \(3,6\bmod9\). This is sharp for a fresh prefix, not a certified preceding payment. At \(97/581\), \(n=7,d=98,g=49\), giving \(2/83\). Both runs then have heads \(2,3,4,5,2,1\) with raw gaps \(3,4,5,6,1,0\), fees \(1,1,1,3,1\) before equality. No loop.

### O:147–153 — [PROVED — PAPER] T3 and the constructive adversary

Walk back \(p^2-1\) increments from \(d_i\equiv0\bmod p^2\). The initial normalized head is 1 mod \(p\); there are \(p-1\) complete blocks and one final unit block. Each multiple-of-\(p\) head is \(-jpk\bmod p^2,\ 1\le j<p\), hence order one. Each complete block starts in \(B_p\) by integrality at its zero head, but \(-1\) would gain a digit, lose at most one, and repeat up to the contradiction at payment. On the other branches there are no critical unit rows, including the last unit row (its input has nonzero square). At the zero head \(2t+A+1=-1\bmod p\), so the derivative \((2b+d)/(ag)\) loses one digit per complete block. The last unit block feeds \(t_i=0\); using the **formal** last map \(-t^2\) gives exactly \(D_p\). Both branches have no critical hits before that last row. There \(v_p(2b_i+d_i)=E\) since \(p\) is odd and \(v_p(d_i)\ge2E>E\); \(v_p(a_i g_i)=2E\). Total loss \(p-1+E\). Disjoint losses add at this place, not across primes.

For existence locally choose \(a_i=p^{2E}c'-k\) with \(c'\) a large unit. At the start of the last unit block take \(b=p^E\). Before the last row \(a+k\) is a unit there, so \(b\) retains exact order \(E\); the last label has order \(E\), the fee order \(2E\), and output is a unit. Work backwards. At \(a=pA\) use \(b=-k+py\); the output is \((-k+py)(A+y)/A\), affine mod \(p\) of unit slope. On each preceding unit disk from the branch starting at \(t=1\), the next free digit also has unit slope. Successive unique lifting proves surjectivity onto the required disks. This is local only. The verifier lifts and replays all 24 or 48 rows for \(k=1,3,\ E=1,2,3\), observing losses \(5,6,7\) and \(7,8,9\).

### O:157–170 — [PROVED — PAPER] T4, quantifiers and odd disks

Fix a prime coordinate in an open progression and the other input coordinates. The finite decision for \(d\) uses \(b\bmod 2a\); the fee needs only valuations truncated by \(d\). A finite bad branch therefore holds on an open cylinder: shrink backwards by continuity after fixing rows, and use CRT for arbitrarily large ordinary reduced starts. No infinite integer lift is assumed. To enter the correct parity one may shrink about a positive ordinary center; the nonconstant first quadratic has nonzero derivative there and maps a small enough disk onto a disk. At each step other **inputs** remain fixed, not outputs across distinct branches. If one allows the common prime or parity to depend on the start, fix the first two heads on a subprogression; only finitely many prime/parity candidates remain. Successively shrink to defeat each candidate by a finite violation.

For \(F(b)=b(b+d)/(ag)\), the difference on a depth \(h\) disk is
\[
 F(b+p^h u)-F(b)=p^h u(2b+d+p^h u)/(ag).
\]
Whenever the scaled difference is affine of unit slope mod \(p\), digit lifting gives the **whole** output disk. At a \(p\)-head set \(q=v_p(a)>0,\ h'=\max(h,q)\); fixing the gap gives \(d\equiv-b\bmod p\), \(g\) a unit, \(2b+d\equiv b\ne0\). Output depth \(h'-q\). At the intervening unit head the gap does not read \(p\). If \(p\nmid d\) the demanded return fails. If the disk contains zero, choose sufficiently high finite order to absorb all of \(v_p(d)\) in the fee; again no return. Otherwise \(H>E=v_p(b)\) and a return needs \(v_p(d)>2E\). Then \(v_p(g)=2E,\ v_p(2b+d)=E\) and the quadratic part after scaling vanishes mod \(p\) since \(H>E\). Output depth \(H-E\). For \(E=0\) there was no denominator prime to erase; for \(E>0\) both input and label have order \(E\) and it is erased. Non-erasure cannot produce the required \(p\)-head. When \(h\le q\) the first image already contains zero; otherwise a surviving pair decreases depth by \(q+E\).

### O:174–207 — [PROVED — PAPER] Dyadic adversary

For \(M=3,5,7\) a fee other than 1 leaves head one. Otherwise \(y=(An-M)n\), and \(M\mid y+vC\) gives \(An^2+vC=0\bmod M\). The next denominator is \(y(y+vC)/(Mv)\); \(y^2=1\bmod8\) and \(vC(y-1)=0\bmod 2C\). This is (9), including the weaker precision when \(C=2\). For completeness enumerate **every** even \(0<r<2M\) prime to \(M\), split uniquely \(r=vC\) by its two-part, and test every \(n\bmod M\). The triples below show destination ranks after a colon, with 0 reserved for gap 1.

| \((A,M)\) | rank | \((C,v,d_*):\)rank |
|---|---:|---|
|2,3|4|(4,1,5):2|
|4,3|1|(2,1,1):0|
|4,5|2|(2,3,1):0; (4,1,3):1|
|4,7|5|(2,3,3):4; (2,5,1):0; (4,3,3):1|
|8,3|3|(4,1,5):2|
|8,5|5|(2,1,3):4; (8,1,3):3|
|8,7|5|(2,3,3):4; (2,5,1):0; (4,3,3):1|

**[EXACT COMPUTATION]** All 13 match; none missing or nondecreasing. These are necessary edges, not a realizability claim. For \(C=2,4\) the residue is exact. From 2 only gap 3 can continue and all accessible heads stay in \(\{2,4\}\) until death. This part needs no free digits (fresh L4).

**[PROVED — PAPER]** Now \(A=2^r,\ r\ge2\). Refine to \(h'=\max(h,r+1)\); odd \(2b+d\) gives full depth \(j=h'-r\). The following odd head reads only parity at two. For \(4\mid C\), \(v_2(2y+vC)=1\). If \(j\ge2\), scale by \(2^{j+1}\): the linear coefficient is odd and the quadratic one contains \(2^{j-1}\). For \(j=1\) that argument would fail; split the odd disk into the two depth-2 disks, each covering a depth-3 disk, identical by (9)'s odd-square calculation (valid also for arbitrary odd intermediate head). Thus depth is exactly \(\max(3,j+1)=\max(3,h-r+1)\). Above 3 this decreases; a shallower start may be refined to 3. At 3 the least odd residue \(d\equiv A-b\bmod8\) in \(1,3,5,7\) is legal since \(2A\ge8\), and can be forced modulo \(2A\). If alive, \(C<2M\le14\), hence at most 8. The pair restores full depth 3, allowing the least representative again, even at \(C=8\) where it is **not** fixed for a single input. After this first small gap the finite graph applies. This proves open failure, not failure for every thin orbit. In the comparison O:207 the R7-G:217 tuple is \((7,37,37)\); 37 occurs in the raw gap and fee but not as a head factor, and the 3-heads on rows 1 and 5 are not alternating throughout. If “37-unit head” means a head coprime to 37, every listed head is such a unit; the intended statement is that no head requires the **denominator** to be a 37-unit.

## X · Uncancelled columns and congruences

### X:26–93 — [PROVED — PAPER] Equations (2)–(5)

At ordinary late steps write \(r=A/B\) reduced. Subtraction has raw numerator \(An^2-B\) and denominator \(Bn^2\); cancellation by \(G\) gives (2). For the primitive square columns in §1, \((an,b)=1\), and \(an\) must be odd: otherwise \(b\) odd gives \(3\bmod4\) for the square \((an)^2-b^2\). With \(H=1\), \(b\) is even. The two coprime positive factors must separately be odd squares. Conversely the integral data in (4) with the inequalities, common columns and ordinary initial choice give the actual ceilings since \(0<an-b<a\) and \(0<a'm-b'<a'\); no independent choice of the next cut is allowed. A prime dividing \(xy\) and either \(an\) or \(b\) would divide both \(x,y\), impossible. This proves reduction.

Set \(D'=xy m-bn\). Then \(4abn=y^4-x^4\), so
\[
 4aD'=4axy m-y^4+x^4=Ky+x^4,\qquad K=4axm-y^3.
\]
The shifts give \(LY\) and \(MW\) with final \(d_3\), not a fifth square. Substituting \(y^2=2an-x^2\) into \(K^2y^2=(4aD'-x^4)^2\) gives the first (5) on using \(K^2+x^6=2as\). For the second use \(x^6+y^6=2a^3 n^3+6an b^2\). For the last,
\[
 4s_1x(K^2+x^6)X^2=2s_0s_1x(Ky+x^4)
 =s_0K(X^6+L^2)+2s_0s_1x^5.
\]
These are polynomial identities after monomial denominators are cleared. The verifier expands (3)–(5) by coefficient arithmetic in each shifted set, using independent successor-division square in the last elimination; it never samples real roots as a substitute for that identity.

**Divisibility audit.** \(K=-y^3\bmod 4ax\) makes \((K,ax)=1\), and \(2as=K^2+x^6\) gives \((s,Kx)=1\). Integrality also follows from the polynomial expression for \(s\). All odd prime factors of \(an\) and of \(s\) split by the primitive sums of squares; \(s\) is odd. Only at the next edge must \(xy\) have split support. Iterating \(a_{j+1}^2=a_j^2n_j^2-b_j^2\) gives X:83–85 exactly: modulo \(b_h^2\) all negative terms vanish; modulo \(n_h^2\) only the negative term at \(h\) survives since \(n_h\mid b_k\) for \(k>h\). Coprimality of used roots follows from \((n_j,b_j)=1\) on their own edges. It need not hold for the last unused root of a finite window.

Modulo \(x,y\), respectively, \(4aX^2=-y^4,x^4\); \(X^2,Y^2=\mp bn\bmod xy\). Modulo \(x\), \(sy=2KX^2\), so cubing, using \(X^6=-L^2,\ y^3=-K\) and cancelling a unit gives \(s^3=8K^2L^2\). In particular \((x,L)=1\). Modulo \(a\), \(b=-x^2,\ y^2=-x^2,\ Ky=-x^4\); modulo \(n\) both next signed gaps equal \(xy m\), with \(m\) a unit on the next uncancelled edge. Modulo \(|K|\), \(4aX^2=x^4,\ 2as=x^6,\ y^3=4axm\) give the stated units and signs; the gcds with \(y,m\) follow from the same formula for \(K\). At primes of \(s\), \(K/x^3\) squares to \(-1\). No division by a common factor of \(a,n\) is justified or needed. For quotient tests use \(N-Dt=0\bmod p^{k+v_p(D)}\), not just mod \(p^k\) if \(D\) is a nonunit. For a nonzero residue square remove its even valuation and test the unit at residual precision; at 2 the required unit is 1 mod \(2^{\min(3,k-v)}\) (odd squares lift one further digit by changing the root at the preceding bit). Zero mod \(p^k\) is itself a square residue. Undivided congruences alone do not promise lifts.

### X:93–114 — [PROVED — PAPER] Reciprocity, mod 16 and mod 3

For every \(p\mid xy\) on a triple, \(p=1\bmod4\), \(X\) is a unit, and the two formulas for \(4aX^2\) give \((a/p)=1\). Also \((2n/p)=1\) by \(2an=x^2+y^2\). For each \(p\mid an\), \(y/x\) is a square root of \(-1\); Euler's criterion gives its sign \((-1)^{(p-1)/4}=(2/p)\). Multiplying with multiplicity and using reciprocity of the odd coprime arguments (all \(1\bmod4\)),
\[
 (2/a)=(xy/a)=(a/xy)=1,\qquad (2/n)=(xy/n)=(n/xy)=(2/xy).
\]
Thus \(a=1\bmod8,\ n=xy\bmod8\). No squarefree assumption or mutual coprimality of \(a,n\) enters.

Already on a pair \(4\mid b\) by odd squares and its 2-order is preserved by odd \(n\). Mod 16, \(K=4xm-y^3,\ K^2=y^6+8m\); use precision 32 to halve in \(b\). Substitute \(b^2=a^2n^2-(xy)^2\) in the polynomial for \(s\) to get X:103. Mod 8 the result is \(s=n-4m\), so \(s=1\bmod4\); on a triple \(m=1\bmod4\). On four states shifted reciprocity forces \(xy=1\bmod8\), hence \(n=1\bmod8\) and \(8\mid b=an-x^2\). Mod 16 the first two terms give \(8-4\), the remaining \(a^2n^3+3b^2 n=n\); hence \(s=n+4\bmod16\).

On a triple \(3\nmid xy\), so \(x^2=y^2=1,\ b=0\bmod3\). The next two signed squares are equal mod 3 and not both zero by primitivity; both are 1. Consequently \(Ky=a-1\) and \(2as=(a-1)^2+1=a\bmod3\) for either unit \(a\). Therefore \(s=2\bmod3\); combine with \(s=1\bmod4\) or \(s=5\bmod8\) to get **5 mod 12** or **5 mod 24**. This rules out \(J=2\) outright under §1, independently of \(J_1\). The critical \(Q=4\) limit would force the integer \(s\to1\), not merely a congruence for a real ratio. No isolated pair is thereby excluded. The diagonal \(a=n=x=y=m=1,\ b=0,\ K=3,\ s=5\) repeats exactly over the integers, hence mod every \(p^k\), with unit tests; \(x^2=a,\ m=n\) fail strict inequalities.

## X · Signed gap and exact exponents

### X:118–153 — [PROVED — PAPER] Integrality and identity

On a square edge, \(dE/(bn)^2\) is a rational square, hence \(v=\sqrt{dE}\) is integral. Reduction gives \(c=(v,bn),\ G=c^2,\ ca'=v,\ cb'=bn\). With \(g=(n,b),\ q=n/g,\ \ell=b/g\), the pair \(aq,\ell\) is coprime, \(aq\) odd by the mod-4 argument. Hence \(H=(aq-\ell,aq+\ell)\) is 1 or 2. Dividing by \(H\) gives coprime squares, \(d=fx^2,\ E=fy^2,\ f=gH\). Since \(v/g\) is coprime to \(q\ell\), \(g\mid c\mid g^2\); equality with \(g\) need not hold.

From \(4abn=E^2-d^2\) and \(cd'=vm-bn\) get \(t=4am\sqrt d-E^{3/2}=\sqrt f\,k\), \(k=4amx-fy^3\) integral. Expanding \(t^2+d^3\) yields (6): the cross term after division is \(-4mE v\), and \(E^3+d^3=2a^3n^3+6anb^2\). Thus \(j\) is a positive integer. The R7-X:277–290 convention is \(K=Hk,\ J=H^2(k^2+f^2x^6)/a\), so \(j=gJ/(2H)\). Both \(d^{3/2}t=f^2x^3k\) and \(\sqrt d\,t^3=f^2xk^3\) are signed integers, including \(H=2\) and \(c>g\). No assertion that \(t\) is rational is required.

For (7), \(E'=d'+2bn/c\), whence \(2acE'=E^2+2acd'-d^2=E^2R\). Keep the signs and substitute \(t_1=4a_1c_1d_2(1-V_1)/\sqrt{E_1}\) and \(2a_2j_2=d_2^3(1+U_2)\). After removing \((1-V_1)^3/(1+U_2)\), the factor left in \(P/T\) is
\[
 \frac{2(c_0a_1)^3(c_1a_2)\sqrt{d_1}}
      {E_1^{3/2}d_0^{3/2}t_0}
 =\frac{2 E_0^{3/2}d_1}{E_1 t_0}
 =\frac{1}{R_0(1-V_0)} .
\]
The last equality uses the unsquared \(t_0\). Independently the verifier expands \(P(1+U_2)R_0(1-V_0)-T(1-V_1)^3\) with free symbols \(\sqrt{d_0},\sqrt{E_0},\sqrt{d_1},\sqrt{E_1},a_0,c_0,c_1,d_2,t_2\) and the checked transports. An empty coefficient map proves the identity after clearing monomial denominators.

**Sign attack.** Zero \(t\) is impossible even on one such ordinary edge: \(4acd'=d^2\) implies \(a\mid d^2\) despite \((a,d)=1,\ 0<d<a\). But the sign is exactly that of \(1-V\), not automatic. **[EXACT COMPUTATION]** The square-root states \(101/3864,\ 85/16744,\ 183/3298568\) have roots \(39,197,18025\) and \(k_0=-13,\ V_0=625/404\). Even \(H=2\) admits a negative edge: \(85/539\) has \(V=112/85\). These are not four-state sign counterexamples. **[PROVED — PAPER]** In both asymptotic regimes below, \(V_0,V_1=o(1)\) separately; neither \(t_0\le0\) nor \(t_1\le0\) can recur there. No claim about the sign on every small four-state window is used.

### X:155–165 — [PROVED — PAPER] Critical window

Use the four ratios \(\mu_i=n_{i+1}/n_i^{5/3}\to1\), not merely log ratios. With \(c_i=1\) on the three edges, \(a_i\sim Q\sqrt{n_i}\) propagates by \(b_{i+1}=b_i n_i\) and the ceilings. The last ratio controls \(e_3\), not squarehood of state 4. From the subtraction estimate below, \(e_i\sim n_i^{-1/3}/2\). Thus \(d_i\sim(Q/2)n_i^{1/6}\), \(E_i\sim2Q n_i^{3/2}\). On the three edges
\[
 V_i\sim n_i^{-4/9}/8,\quad U_i=O(n_i^{-4/9}),\quad
 R_i-1=(d_i/E_i)^2(1/(2V_i)-1)=o(V_i).
\]
Here \(e'/e\asymp n_i^{-2/9}\) and \(\sqrt{d/E}\asymp n_i^{-2/3}\). Hence \(V_1,U_2,|R_0-1|=o(V_0)\). Also \(j_2\to Q^2/16\), \(t_0\asymp n^{1/2+5/18-3/4}=n^{1/36}\), \(T\asymp n^{1/4+1/36}=n^{5/18}\). The signed gap is positive of order \(n^{5/18-4/9}=n^{-1/6}\), impossible. In §1 notation the comparison is \(L^3X\) versus \(64s_2x^3K\), odd versus even. For critical triples \(Q=4\sqrt r\) requires integral \(r=5\bmod12\) with split support; in four states the congruence would be 5 mod 24 even before the gap argument.

### X:169–186 — [PROVED — PAPER] Height, (8) and the direction of (9)

An infinite positive ordinary orbit has \(n_i\to\infty\) (infinitely many bounded subtractions exhaust a fixed total). For fixed small \(\epsilon>0\) let \(L=\lambda-\epsilon>1\); beyond a fixed cutoff \(\log n_{j+1}\ge L\log n_j\). The earlier contribution to \(\log B_i\) is constant and
\[
 \log B_i\le O_\epsilon(1)+2\log n_i\sum_{k\ge1}L^{-k}.
\]
First take the upper limit, then send \(\epsilon\downarrow0\). Thus the exponent is \(2/(\lambda-1)+o(1)\), and \(a_i=b_i/(n_i-e_i)\le n_i^{h+o(1)}\) on squares, \(h=1/(\lambda-1)-1\). This uses one fixed seed, not arbitrary fresh heights.

Exactly \(0<e=n-r_i^{-1/2}<1\) on a positive ordinary nonterminal step. Rationalizing,
\[
 r_{i+1}=\frac{e(2n-e)}{n^2(n-e)^2}\sim\frac{2e}{n^3}\sim m^{-2}.
\]
This relative estimate holds even for exceptionally small \(e\). Since \(e'=O(m^{3-2\lambda+o(1)})\) with negative exponent, the **lower** growth bound gives \(e'\le n^{-\lambda(2\lambda-3)+o(1)}\). On square edges \(e=d/a,\ e'=d'/a'\); dividing \(t\) by \(a\sqrt d\) gives \(4e'-e\sqrt{d/E}\), proving (8) exactly.

Set \(\beta=2h/3,\ \gamma=\lambda(2\lambda-3)>\beta\). Since \(0<d/E<1\), (8) gives \(2\le 26 n^{2h+o(1)}\max(e,e')^3\). If \(e'\ge e\) on a subsequence, the right side tends to zero by \(2h-3\gamma<0\). Otherwise \(e\ge n^{-\beta-o(1)}\), hence in fact \(e'/e\to0\). This disposes of the apparently dangerous \(e'\gg e\) case **before** dividing by the dominant scale. Subtraction now gives \(n^{\lambda-o(1)}\le m\le n^{u+o(1)}\), \(u=3/2+h/3\). Apply this at starts 0,1,2 only; after state 3 only the ordinary lower growth bound is used.

### X:188–205 — [PROVED — PAPER] Signed errors and absolute gap

From \(ca'=bn/(m-e')\sim an^2/m\) one gets \(cd'\sim an^2m^2/(2z^2)\), \(d\sim an^3/(2m^2)\). Thus \(V_0\sim n^4z^2/(8m^6)\). For the lower bound use \(z\ge m^{\lambda-o(1)}\) then the **upper** bound on \(m\) because \(2\lambda-6<0\); for the upper use \(z\le m^{u+o(1)}\) then the **lower** bound because \(2u-6<0\). Shifting gives \(V_1\le n^{\lambda q+o(1)}\), since \(q<0\). Also \(U=(4e'/e-\sqrt{d/E})^2,\ \sqrt{d/E}\asymp n/m\). Put \(\tau=\beta-\gamma\); \(1-\lambda<\tau<0\), so \(U_2\ll z^{2\tau+o(1)}\le n^{2\lambda^2\tau+o(1)}\). Finally \(|R_0-1|\le(d/E)^2(1+1/(2V_0))\). The three errors are compared to the **lower**, not upper, bound for \(V_0\).

**[EXACT COMPUTATION]** Exact values at \(\lambda=208/125\):

| quantity | value |
|---|---:|
| \(h,\ u\) | \(42/83,\ 277/166\) |
| \(\tau=2h/3-\lambda(2\lambda-3)\) | \(-270324/1296875\) |
| \(l=4+u(2\lambda-6)\) | \(-4759/10375\) |
| \(q=4+\lambda(2u-6)\) | \(-4468/10375\) |
| \(\lambda q\) | \(-929344/1296875<l\) |
| \(2\lambda^2\tau\) | \(-23390595072/20263671875<l\) |
| \(4(1-\lambda)-l\) | \(-22797/10375<l\) |
| \(5h+14-5\lambda+\lambda^2(7-6\lambda)\) | \(-8472676/162109375<0\) |

**[PROVED — PAPER]** Both signed factors are eventually positive since \(q<0\) and \(\lambda q<0\). \(R_0>0,\ 1+U_2>0,\ j_2>0\). The numerator of (7) is \(1+o(V_0)\), the denominator \(1-V_0+o(V_0)\). Hence \(P/T=1+V_0+o(V_0)\), so \(P-T\sim PV_0>0\). No sign was deduced from absolute values.

Now \(c_1d_2\asymp a_1m^2 z^2/w^2\), \(E_1\asymp a_1m\). Dropping \(1-V_1\in(0,1)\) gives \(t_1\ll(a_1m)^{3/2}z^2/w^2\); \(\sqrt{d_1}\asymp a_1^{1/2}m^{3/2}/z\). Thus
\[
 P\ll c_0^3 a_1^5 m^6 z^5 w^{-6}
 \ll c_0^{-2}a_0^5 n^{10} m z^5 w^{-6},\qquad
 PV_0\ll c_0^{-2}a_0^5 n^{14}m^{-5}z^7w^{-6}.
\]
Here \(c_0^{3-5}\le1\). Use the **upper** bound for \(a_0\), the **lower** for \(w\) first, turning \(+7\) on \(z\) into \(7-6\lambda<0\); only then use the lower bounds for \(z\) and \(m\). All changes of base of little-oh errors are legitimate by (9) on the three edges. This gives the last negative exponent in the table, impossible for the positive integer gap. The strict margins absorb liminf losses. In particular eventual \(\mu_i\ge1\) or log growth tending to \(5/3\) from below suffices, with no stabilization needed.

**Threshold.** For variable \(L>1\) the exponent
\[
 F(L)=5/(L-1)+9-5L+7L^2-6L^3
\]
is strictly decreasing: \(F'=-5/(L-1)^2-5+14L-18L^2<0\). Clearing the positive denominator gives the negative of the quartic in the summary. **[EXACT COMPUTATION]** Its sign changes across the two stated rational decimal endpoints (positive to negative for \(F\)). The verifier also bounds the auxiliary inequalities throughout the interval from the lower endpoint to \(208/125\): \(u,\tau\) decrease, so one can use \(u_{\max},\tau_{\max}\) at the left and the most negative possible lower exponent there. **[PROVED — PAPER]** Therefore this method works for liminf strictly greater than \(\lambda_*\) by choosing a slightly smaller admissible exponent if needed. At equality \(n^{o(1)}\) need not tend to zero. **[OPEN]** The exact endpoint is not settled by this estimate; a formula threshold is not an orbit-existence threshold.

## X · Beyond squares, recurrence and source checks

### X:211–248 — [PROVED — PAPER]

Put \(\alpha=\sqrt A,\beta=\sqrt B,c=\sqrt G\). The transports still hold by (2), and expanding (6) gives the integer part \(8Anm^2+An^3+3Bn\) plus
\[
 -8m^2\sqrt{AB}-4mn\sqrt{GAA'}-4m\sqrt{GBA'} .
\]
The signs are all negative for positive roots. Since \([G]=[BB']\) modulo rational squares, the classes are respectively \([r],[rr'],[r']\). Projecting onto sign characters for the independent prime radicals separates distinct squarefree parts. Equal classes add with the same sign, so rationality forces both states to be squares; the converse follows immediately. The positive algebraic integer is in a field of degree \(D\le4\). Each conjugate is \(O(Bm^2/n)\) by \(A\asymp B/n^2,\ \sqrt{GA'}\le n\sqrt A,\ m>n\). Taking the nonzero integral norm gives exactly X:224, not \(j\ge1\) in the chosen embedding.

With \(A_i=S_i a_i^2,B_i=T_i b_i^2\), the classes satisfy \([G_i]=[T_iT_{i+1}]\). The index \(T_i\) here is a squarefree denominator part, not the signed comparison integer. On a \(G=1\) suffix, a common prime of \(B_i,n_i\) would divide \(G_i\); hence roots are pairwise coprime, \(T\) fixed, and \(b_{i+1}=b_i n_i\). Modulo \(p^{2e}\) for \(p^e\parallel n_i\), the first new numerator is \(-B_i\); thereafter each subtracted \(B_j\) vanishes at this precision. This gives X:235 including all unit assertions. Multiplying by \(S_t\) and dividing by unit squares shows \(-C_t\) must be a unit square. Each recurring class appears later, so the tests are simultaneous, not an arbitrary class choice for each prime. With square input and \(G=1\), removing \(H\) from the two signed factors leaves coprime integers of product \(C\) times a square; unique factorization partitions \(C\). This does not give the old parity rule for nonsquare output.

For \(F=4\alpha m,\ v=c\alpha'\), expand \(t=F\sqrt d-E\sqrt E\):
\[
 d^{3/2}t=Fd^2-dEv,\qquad
 \sqrt d\,t^3=F^3d^2-3F^2dEv+3FdE^3-E^4v.
\]
All ingredients on the right are algebraic integers. For fixed support of four classes the same field contains the needed \(\sqrt{G_i}\) by the denominator identity, and \(j_2\) needs only the last square-class transition and ordinary root \(w\). Thus \(P,T\) belong to that field even if intermediate square roots do not. The norm of a nonzero difference gives \(|P-T|\ge M^{1-D_*}\) for the stated bound on other conjugates. A bounded field degree alone does not bound \(M\).

### X:250–261 — [PROVED — PAPER]

Direct substitution gives \(Q_{i+1}/Q_i=G_i^{-1/2}\mu_i^{-3/2}\). Under eventual \(\mu_i\ge1\), \(Q_i\) is bounded and nonincreasing. Independently of R7-X's sharper parity constants, (8) and \(j\ge1\) at late pairs suffice: \(e\le(1+o(1))n^{-1/3}/2,\ e'=o(n^{-1/3}),\ \sqrt{d/E}=o(1)\). Thus \(2\le a^2(1+o(1))/(8n)\), or \(Q_i\ge4-o(1)\) at pair starts. Infinitely many starts force a positive limit \(\ge4\); logs of the nonnegative loss factors sum finitely. Hence \(G_i=1\) eventually, \(\sum\log\mu_i<\infty,\ \mu_i\to1\), and no fixed multiplicative gain can recur. The same stabilization with an independent positive lower bound still requires eventual monotonicity here.

A later square propagates square denominators backwards through \(B_{j+1}=B_j n_j^2\). The simultaneous test with \(C=1\) forces all late roots odd (already \(-1\bmod4\) fails) and split at odd primes, so no root is divisible by 3. For odd \(b_i\) the pair has \(H=2\), \(A_i=1\bmod8\) because \(a_i\) is odd; \(B_j,n_j^2=1\bmod8\) throughout the suffix. Hence \(A_{j+1}=A_j-1\bmod8\) and starts are spaced by multiples of 8, excluding late triples.

For even \(b_i\), \(H=1\); \(\mu_i\to1\) gives \(s_i=j_i\to Q^2/16\) **on pairs** by (8), so the integers stabilize there. Infinitely many triples require the split-supported \(5\bmod12\) value. If \(3\mid b_i\), both \(x,y\) are units by primitivity and equality of their squares mod 3. Then \(D'=xy m-bn\ne0\bmod3\) because \(m\) is a late root. If \(D'=1\bmod3\), the \(Ky\) calculation forces \(s=2\bmod3\), contradicting \(s=1\); hence \(D'=2\bmod3\). If \(3\nmid b_i\), \(B_j=n_j^2=1\bmod3\) and \(A_{j+1}=A_j-1\bmod3\); at starts \(3\nmid a_i\) by split support, so all lie in one index class mod 3. The four-square exclusion uses §2, not an extrapolation from pair spacing.

### [EXACT COMPUTATION] Independent controls and limits of the supplied scripts

* X:224; x:183–192. \(81/6272=2(9/112)^2\) subtracts \(1/81\) to \(289/508032=2(17/1008)^2\). Using integer square-root ceilings gives 9 and 42. \(G=1\); the middle radical is rational, the other two give \(-8\cdot9\cdot56\cdot42^2-4\cdot17\cdot56\cdot42=-7272384\) times \(\sqrt2\).
* X:273–278; x:59–76. Direct rational subtraction from \((421/22680)^2\) recovers the three successor square roots \(29/22680,\ 41/657720,\ 811/5275572120\), labels \(54,783,16042,6505022\), \(c=(54,27,2)\), \(V_0=1/842,\ V_1=27/232\). \(P=14348907000,\ T=110787336990720,\ P-T=-110772988083720\). Both \(t\)'s here are positive; that alone does not give the eventual gap sign.
* X:271; x:15–56,79–132. Re-enumerating by \(b\) instead of \(d\) gives 1,974 pairs, 33 third squares and **zero** triples with two primitive \(H=1\) edges. Thus x:102–105's positive assertions never fire. Counts by \((H,g>1,c>g)\) for flags \(00,10,11\) are \(188,831,140\) at \(H=1\) and \(179,221,415\) at \(H=2\). For the 49 sharp controls the single congruence \(4aD'\equiv x^4-tk\bmod kx\) with the same lower bound reproduces all \(s=1\) pairs and no third square.
* X:280–293; x:135–165,195–209. Rebuilt allowed vertices first, then traced constant-label paths. All eight rows and three depths match: at 2,4 only 1; at 8 both 1,5; at 16 all 1 mod 4 initially then 5,13; at 3 only 2; at 9 only 2,5,8; at 5 all then 0,2,3; at 7 all nonzero. These are projected factor columns with root-unit assumptions, **not** a proof for changing labels. The source asserts only selected entries; the audit asserts the whole table and all exact exponents, not just x:168–180's interval comparisons.
* O:211–217; o:20–76,79–174. Original outputs agree. o:34–36 stops before weighting a zero-gap row, correctly. o:93–99 does not assert \(D_3,D_{19}\); o:135 uses a default rank 0, which could hide an unlisted target. The audit asserts both full sets, all destination triples, and requires a listed rank unless the gap is 1. It checks two free image digits on representative disks and actually lifts the long suffixes; the general disk and derivative conclusions rely on the proofs above.

## Reproduction and provenance

**[EXACT COMPUTATION]** Both supplied programs were run separately with assertions enabled and exited 0. The new verifier uses only Python standard-library integer and rational operations, imports neither original program, and does not need the prior auditor transcript. Symbolic zero checks use sparse Laurent polynomial coefficients; general statements about infinite paths, limiting signs and full disks are paper arguments, not finite-search claims.

```sh
python3 -B $HOME/.gemini/antigravity/scratch/erdos282-breakthrough-lab/theory-exploration/round8/r8-redteam/verify_r8_rt_ox.py
```

Observed exit **0**; final line: `[EXACT COMPUTATION] R8-RT-OX PASS`.

Input SHA-256, in ledger order O, o, X, x:

```text
63f6beb5a3533879c50abdef620ec5ff5d65fe3493d10fb98b85b70785555e59  r8-O/report.md
a2a46e576a9f39f7bbc1dc1423bc677117127798263587bfe19e7b173834e31f  r8-O/verify_r8_o.py
69802b48b70f69b931486585d5467c0a4faa3580d415234a125575da924338df  r8-X/report.md
68f8f55059e8f42de5ca62281243e3f9d182089bdfedd981234496e1deb444a4  r8-X/verify_r8_x.py
```
