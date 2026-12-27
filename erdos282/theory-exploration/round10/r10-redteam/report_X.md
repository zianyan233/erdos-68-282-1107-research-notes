SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R10-RT-X · Independent audit of Square Greedy

## Executive verdict

R denotes lines of R10-X/report.md, P lines of R10-X/verify_r10_x.py. The only unsupported mathematical specialization I found is the general B1 coefficient in B5. Replacing it by the parameter already proved in B1 preserves the conclusions. No fatal gap found in the projection or the counting bound.

|Claim and location|Verdict|Reason|
|---|---|---|
|Setup, ordinary suffix, (1)–(2), R18–35|PASS|Unused roots and the restart are accounted for.|
|A1 exposed layers and transport, (3), R41–54|PASS|Full precision, including the dyadic case.|
|A1 (4), pair, mean, exhaustion and class split, R56–70|PASS|Uniform late errors; exceptions strictly below the threshold.|
|A2 (5), zero and divergence cases, R74–94|PASS|The multiplier in the rationality equivalence is existential.|
|A2 (6), boundary and counterexample criterion, R96–108|PASS|Every real cell, including the first, is valid.|
|B1 pair identity and common suffix, (7)–(8), R114–138|PASS|Recurrence is essential; integrality survives both parities.|
|B1 log laws, unit lower gap and rate, (9)–(10), R140–160|PASS|Corrected slope 9.|
|B1 skipped laws, (11)–(13), R162–181|PASS|Includes intervening nonsquare states.|
|B2 actual pairs and local saturation, (14)–(15), R185–221|PASS|Varying entries only.|
|B3 selection, budgets, preparation, (16)–(17), R225–259|PASS|The prospective scale gives the claimed radical saving.|
|B3 fitting, one fixed entry, infinite greedy projection, R261–269|PASS|The slack estimates are uniform in the gap.|
|B4 formal rational, local factors, all skipped tests, R273–277|PASS|No global identification of marker labels.|
|B5 coefficient 16 for general B1, R281–289|PARTIAL / NEEDS FIX|B1 gives $Q^2$, not necessarily 16. This is a normalization error, not a counterexample orbit.|
|B5 next integer, two-root test, separation and irrational choice, R289–295|PASS|Only the order is needed; B3 really has $Q=4$.|
|C1 shifted sum and floor identity, (18)–(19), R301–323|PASS|Uniform for fixed $K$, also for zero total.|
|C2 weighted and ordinary counts, density and cutoff, (20), R327–342|PASS|All lengths, not all final heights.|
|C3 repair alternative and infinite repairs, R346–350|PASS|Use the indicated integer representation for the example.|
|Summary, ledger, stop decisions and missing criterion, R8–14, 354–376|PASS|As mathematical scope statements only; no priority or external-source certification.|
|Reproduction and finite counts, R380–386|PASS|Original exit 0 and printed counts reproduced.|
|Original verifier as a check of the exact construction, P51–363|PASS WITH MINOR REVISION|Non-nearest CRT sample, different first target, proxy tolerances and separate controls. Not a proof of the induction.|

## Detailed findings

### Setup and A1

**R18–35.** After the optional 1, using every root from 2 overspends. At a last skipped $m$ the available amount would be below $m^{-2}$ yet at least $1/(m+1)>m^{-2}$. Thus skips continue and the next chosen root after a skip is ordinary. For $n\ge4$, $\Delta=(2n-1)/(n^2(n-1)^2)<\min(n^{-2},4n^{-3})$, so the unused constraint stays inactive. The positive tail tends to zero by the ordinary upper bound. Iterating the inequality on $L-\log4$ backwards gives (1); reduction gives (2), and $1/B_i\le r_i<(n_i-1)^{-2}$.

**R41–54, (3).** Let a root lead with order $e>f$ and put $q=p^{2(e-f)}$. In $p^{2e}r_i$ the seed term has order at least $2e-f$, the other root terms at least $2e-2f$. The remaining term is $-(n_j/p^e)^{-2}$ modulo $q$, a unit. Hence $v_p(B_i)=2e$, not merely $2(e-f)$. Writing $B_i=T b^2$, $A_i=S^{\rm sf}a^2$, one has
$$
p^{2e}r_i=C_i\left(\frac{a}{T(b/p^e)}\right)^2.
$$
The factor squared is a unit, giving an actual root of $-C_i$ modulo $q$. CRT gives the full assertion. At 2 this forces 1 modulo 4 for gap one, not necessarily 1 modulo 8: $1/83-1/100=17/8300$ gives $-C=-1411\equiv5\pmod8$. For gap at least two it forces 1 modulo 8 and the witness works to the full precision. For $1/53-1/64$, gap three, $-583\equiv11^2\pmod{64}$.

Write $m=v_p(M_i)$ and $k=v_p(B_i)\le2m$ by clearing the history. The order of $B_iT_i$ is $k$ for even $k$ and $k+1$ for odd $k\le2m-1$. On the other side $P_i$ already includes $B_0$. A leading seed contributes $2m$ in $B_0P_i$; tied leaders suffice without the extra copy. A unique leading root supplies $m+f$ with the runner-up, plus $m-f$ in $E_i$. Each positive lcm increment is exactly the new root's excess there.

**R56–68, (4).** Multiply (3) by $r_i$ and use $\log(B_0P_i)\le2L_i+O(i+1)$ for a fixed seed. Also $(n_{i+1}-1)^2<B_{i+1}\le B_0P_iE_iE_{i+1}^2$. Taking logs gives both bounds. With $g=L_{i+1}/L_i\ge3/2-o(1)$ the increasing ratio $2(g-1)/(1+2g)$ gives $1/4-o(1)$. For $w_i=\log M_i/L_i$, the denominator lower bound and product upper bound give $1-o(1)\le w_i\le2+o(1)$. Summing $u_{i+1}\ge w_{i+1}-(2/3+o(1))w_i$ over $H$ late steps gives mean at least $1/3-o(1)-O(1/H)$.

For fixed $0<\alpha<1/4$, eventual $u_i\ge\alpha$ and infinitely often $u_i<\alpha$ are exact complements. In the latter case both neighbors are large eventually, and (4) gives $u_{i+1}\ge1-(2+\alpha)/(2g)-o(1)\ge(1-\alpha)/3-o(1)$ and $A_iT_i\le n_i^{\alpha+o(1)}$. Since bounded integer sets are finite, $C_i\to\infty$ exactly when no class occurs infinitely often. Subpower growth alone does not decide this split.

### A2 and the boundary

**R74–94.** The tail exponent is $2+4-2(3/2)^3=-3/4$. Thus $n_i^2W_ir_{i+3}=o(1)$. With R90's $v_i$, $n_i^2(Z_i-U_i)=h_i+v_{i+1}-n_i^2W_ir_{i+3}$. Under bounded $\Phi$, $v_i=O(n_i^{-2})$, proving $\Phi_i=|h_i|+o(1)$ and the integer limsup. Below one, eventual zero defects force $v_i=0$ by forward multiplication and boundedness. Even without bounded $\Phi$, rounding gives $|v_i|\le1/2+o(1)$, enough for this last implication. The prefix clears in $W_i$. A cleared rational stays cleared and has limit zero; a never-cleared denominator $q$ gives $\Phi_i\ge n_i^2/q-o(1)$. Thus (5) requires **some** fixed $D$, not every $D$.

**R96–108.** The forward rule gives $U'\ge1$ and $W>U(n-1)^2\ge(n-1)^2$. The next ratio is below $\Delta(n)+1/(n^2(n-1)^2)=2/[n(n-1)^2]<5n^{-3}<n^{-2}$ for $n\ge11$. Induction from $n_0=11$ gives increasing roots and vanishing end term in the telescoping sum. In $W_i$ units the real correction is in $(0,1/(n_i^2-1)]$, strictly below the available $1/(n_i-1)^2$ by integrality. The lower cell edge remains affordable. At zero specifically,
$$
1/121<1/101<r_0\le(1+1/120)/101<1/100.
$$
So there is no first-digit exception. A fixed rational denominator cannot admit these nonzero corrections tending to zero. Rounding eventually recovers $U_i$; the defect is one, or the fixed scaling integer after scaling. The suffix criterion at R108 follows from $r_0<1/49$ and rationality being unchanged by a finite rational prefix.

### B1 and B2

**R114–138.** The hypotheses match revised R9-X R156–182 (fixed seed, eventual $\mu\ge1$, recurring pairs), not a collection of isolated windows. In (7) expand in $n^2/(m-e')^2$; $1/m$ and $n^2/m^2$ are both $O(n^{-4/3})$. In (8), expanding $2aj$ gives the stated square plus $d^3$, since $E^3+d^3=2a^3n^3+6ab^2n$. Substituting $e'=m-bn/v$ and $E^2-d^2=4abn$ gives the error formula, even before cancellation. Hence $1\le j\le(1+o(1))Q_i^2/16$ on pairs. The monotone ratio in R130 then has a positive limiting height $Q\ge4$; summing its negative log forces eventual $G=1$ and summable losses. Pulling squares backwards through $B'=Bn^2$ makes every late denominator square. A shared prime would cancel. A later numerator square modulo a used $n^2$ is minus a unit square, excluding 2 by reduction modulo 4 and excluding nonsplit odd primes.

Now $(an,b)=1$; even $an$ would give $v^2\equiv3\pmod4$. Thus $(d,E)=H$ as stated, and dividing by $H$ gives coprime squares. Substitution gives $2aj=H^3(k^2+x^6)$; for $H=2$ odd $a$ divides $k^2+x^6$. The integral $s_i$ stabilizes at $Q^2/(16H^2)$ on pairs only. Using $e\sim n^{-1/3}/2$ yields the stated $x^2,x/y$, and $k\sim(2Q/H)x n^{-1/18}$, so $D_*=1024s^2$.

**R140–160.** Relative to $\delta=n^{-4/9}$, the squared correction in $j$ has coefficient 16, while $ex/(4e'y)\sim\delta/8$. The leading log terms in $a,e,e'$ are respectively $L/2+3S_i/2$, $-L/3-2\lambda_i$, $-(5L/3+\lambda_i)/3-2\lambda_{i+1}$ up to constants and $o(\delta)$. Hence the vectors in $(L,S_i,\lambda_i,\lambda_{i+1})$ are $(0,3,-6,0)$ and $(0,6,-3,-6)$. In particular the cubic log is
$$
3\lambda_i+6S_{i+2}-3\delta/8+o(\delta).
$$
It is positive since $3\lambda_i\ge(16+o(1))\delta$, and at most $(9+o(1))\lambda_i$. Integrality gives gap at least one, so $\liminf x\lambda\ge1/(9D_*)=1/9216$ for $H=1,Q=4$. The excess over half is only $(8/3+o(1))\delta$. This agrees with revised R9-X lines 227–244, 368 and R9-RT-X lines 91–100. Neither retracted coefficient $-11/3$ nor bound $3/(25D_*)$ remains in either R10-X file.

**R162–181.** At odd $p\mid b_i$, (12) gives $a_t\equiv\epsilon_pa_iU$ modulo the full $p^{2v_p(b_i)}$ since the two factors cannot both vanish modulo $p$. Taking the ratio of the $H$ characters gives (11), with independent signs. At each intervening root prime a square root of $-1$ has character $(2/p)$, giving (13). Multiplication with multiplicity cancels each pair of cross symbols by split reciprocity. Thus $(n_t/U)=(2H/U)(b_i/U)$; using $(b_j/n_j)=(H/n_j)$ at both ends cancels the $R$ factors squared and yields $(b_i/V)=(2/U)(H/V)$. No assumption on the intervening numerator classes is needed.

**R185–221.** Since $c^9\equiv1025\pmod{2048}$, $x$ is odd; $k^2+x^6\equiv2\pmod8$. Also $(k,x)=(a,kx)=1$, so $x,8,a$ are pairwise coprime. The three residues give $y^2\equiv-x^2$, $y^3\equiv-k$ modulo $a$, and $y^3+k\equiv0\pmod x$, $4\pmod8$. Thus $m$ is integral odd and $n$ odd. Since $(x,y)=1$, $b=an-x^2$ is prime to $a$, and no odd prime divides both $b,n$ or both $xy,bn$; 2 is excluded by parity. The successor square is exactly reduced. The errors $x^2/a$ and $(ky+x^4)/(4axy)$ are positive and tend to zero. The scales $y\sim x^9/8$, $n\sim x^{12}/64$, $m\sim x^{20}/1024$ give $e'\sim m^{-1/3}/2$, hence $z\sim m^{5/3}$. Also $4\mid b$ and $j\equiv n-4\equiv1\pmod8$.

The CRT cost $O(x^7)$ gives $T=\sigma+O(x^{-2})$. Using $j=1$ in the local log identities gives $\lambda=T/2+O(\delta)$ and $\nu=3T/4-g/6+O(\delta)$. Both $x^{-2}$ and $\delta\asymp x^{-16/3}$ are $o(g/c^3)$. Thus $\nu\sim3g/(4c^3)>0$, $T-\lambda-\nu\sim g/9$, and $x\lambda\to1/9216$. This does not assert recurrence.

### B3–B5

**R225–246, selection and preparation.** For $\omega$ old odd primes, both the inverse density and the inclusion-exclusion error are at most $3^\omega=X^{o(1)}$ by factorial growth. The fixed progression is invertible there. An interval of $X^{o(1)}$ parameters suffices even for $s+1=O(1+\log\log X)$ choices: take length greater than $(3^\omega+s+1)3^\omega$. Dividing the perturbation by the scale $X^{1/(2d)}$ of the parameter gives the stated relative error. The old product is polynomial in the requested root $X$ since $b_j=4X^{3/2}e^{3T_{\rm target}/2}$ with bounded target coordinate (and the adjusted preparation is comparable). Even parameters ensure disjoint split support after avoidance.

Let $t$ be the **target** at $J$. Direct inversion, before any rounding, gives
$$
N=(b_J/4)^{10/9}e^{-2t/3},\qquad
b_J=4N^{9/10}e^{3t/5},\qquad P=N^{3/5}e^{-3t/5}.
$$
Thus $b_J=N^{9/10+o(1)}$ uniformly, including the first preparation. Since $c\asymp N^{1/108}$, bounded rounding of $c$ changes the model by $O(N^{-1/108})$ relatively. B2's $O(1/x)$ correction is smaller. The same comparison holds for $b^*/(b_J P)$ since $b_JP=4N^{3/2}$. Rounding $b^*/b_J$ with $d=2$ costs $N^{-3/20+o(1)}$ relatively, smaller than $N^{-2/15}$; only the target $T_J$ incurs the coarser error.

**R248–259, radical.** The preparation base is $N^{3/10+o(1)}$. Roots from $l+6$ through $J-1$ are 64th powers, costing at most $b_J^{1/64}$. For the earlier part, prospective growth through $P,N$ is at least power $5/3$ per step by (16), since the targets decrease to zero. Hence $\log b_{l+6}\le(3/2)(3/5)^{i-l-6}\log N+O(1)$. There are at least 14 steps, not 13. For the first marker the earlier odd part is empty. The exponent sum is
$$
3/10+9/640+(3/2)(3/5)^{14}
=246279658173/781250000000<8/25.
$$
The character sum is $-1$ by the bijection with $p-1$ factorizations of 1, and $t=0$ supplies the positive option. Both chosen signs avoid zero. CRT step at most $4N^{0.32}$ in a variable of scale $N^{1/2}$ costs $O(N^{-0.18})$ relatively. Therefore $T_i=\sigma+O(N^{-2/15})$ and $2/15>1/9$ gives the required little-oh since $g/c^3\asymp N^{-1/9}$.

**R261–269, fitting and uniformity.** The next two log costs have exponents $5/6$ and $25/18$, both above $4/9$. Substitution gives the two equations to $o(\delta)$, with the same positive loss equivalents as B2 and $T_{i+2}\sim g/9$. Differences from the starred target logs are $O(N^{-2/15})$ first for $T,n$, then for the two losses and roots by the affine formulas. Neither matching nor positivity requires replacing the assigned roots by starred ones.

Put $a=5/3$, $n=n_i$. Even **halving** the available exponents to absorb subpower losses leaves $a^d/4$ at offsets 3–5, $a^d/256$ at ordinary offsets from 6, and $a^D/216$ for preparation at distance $D-1$, $D\ge20$. Their first values all exceed $1/12$ (at 6, $15625/186624>1/12$). Within each regime the excess $E_d$ over $1/12$ grows by at least $a$ per step. Thus $E_d/d$ has a positive uniform lower bound. For one sufficiently large entry, $n^{-E_d}$ beats any fixed constant times $0.4^d$ uniformly. This pays for rounding against the $0.1T_{j-1}$ margin; at preparation it also pays for $T_{\rm marker}=O(N^{-1/12})$, so the transition is strictly decreasing. The initial target $1/10$ has fixed slack. This induction needs no reset of $h$. The marker subsequence forces $T\downarrow0$, so (16) telescopes to actual budgets. The remaining real tail $O(n^{-10/3})$ fits below $\Delta(n)$.

**R273–277, formal lifts.** With $b_0=2^{2h}$ the formal starting amount is of order $b_0^{-1}$ versus $b_0^{-4/3}$ for the word; positivity is not greediness. Reduction modulo incoming and newly used primes separately proves the unit invariant. Modulo $p^{2v_p(n_j)}$ only $-(b_t/n_j)^2$ survives for $p\mid n_j$. At odd places the root of $-1$ has character $(2/p)$, so (17) makes $\alpha n_t$ and both signed units squares. Simple roots lift. For $h\ge3$, $F_0\equiv9\pmod{16}$ and all subtracted $b_j^2$ vanish there. Completed blocks contribute $9^2$, the current marker $9$, hence $F_t n_t^2\equiv1\pmod{16}$. Every solution of $(\alpha n_t)^2\equiv1\pmod{16}$ has $\alpha n_t\equiv\pm1\pmod8$; choose the sign giving 1. Both factors remain 1 modulo 8 and lift by toggling bit $2^{k-1}$ at precision $2^k$, $k\ge3$.

For **any** markers $i<t$, division of (17) at an old $p$ gives $(V/p)=1$ because $Un_t/n_i=V$. Every sign has character 1 there. The product $U$ includes whole blocks, hence $U\equiv1\pmod8$. Reciprocity with the old roots and square $b_0$ gives $(b_i/V)=1=(2/U)(1/V)$. Multiplying (17) over the entire previous product similarly gives $(b_t/n_t)=1$: cross terms cancel and that product is 1 modulo 8. This proves (11) for nonadjacent markers too. The recursion telescopes to (12) for $F$, not necessarily for global squares.

**R281–295, correction.** R130 and R138 imply $Q^2=16H^2s$, not $H^2s=1$. On general B1 the correct displays are
$$
b_j^2\sim Q^2p^3,\qquad b_j^2r_j-Z_j^{(2)}=(Q^2+o(1))p^{-23/9},
$$
since $3-2(25/9)=-23/9$. B3 specializes to 16. The gap on B1 is positive, below one and ends at an integer. For fixed multiplier $d$ the scaled truncation is still $O_d(p^{-5/9})$ after multiplication by $p^2$. This suffices for the two-digit version of A2.

On B3 the $q$ spacing is $\gg p^{5/6}$ and $2db_j^2/q^3\asymp dp^{-2}$. Thus image spacing is $\gg dp^{-7/6}$, exceeding $2p^{-3/2}$ uniformly since the ratio grows at least as $p^{1/3}$. Diameter is at most $O(sp^{3-10/3})=o(1)$. Even enlarged by both tolerances the interval has length below one, so at most one choice is excluded per $d$. Among $s+1$ choices one survives. For every fixed rational denominator $d$ all sufficiently late such cuts would require $db_j^2r_j$ integral by prefix clearing, impossible since $O_d(p^{-23/9})=o(p^{-3/2})$. The coefficient correction does not affect this argument.

### C1–C3

**R301–323.** The earlier references are context, not extra hypotheses: R7-X §1.2 and R6-X §5.1 concern reduced orders, R3-S §3 and R4-S §4 discuss restricted counting. No marked-prime or fixed-length assumption is imported. The pair has numerator $a^2+b^2$ prime to $ab$ over $(dab)^2$. With $m=v_p(dab)$, $v_p(c)=2t$ gives floor order $m-t$, while $2t+1$ gives $m-t-1$. Since $v_p(c)\le2v_p(d)$, $M(c)\mid d$. At 2 coprime $a,b$ give either odd sum or $2\pmod4$, hence at most one removed bit, still costing one full factor 2 if present.

Outside $S$ a negative valuation survives addition of the shift. The weight is thus at most $1/(a^\circ b^\circ h^\circ)$; $c\mid a^2+b^2$ and $h=d/M(c)$ reconstruct $d$. This gives exactly the divisor maximum times the cubed sum at R320. Uniformly for $S\le X^K$, factorial growth gives $\omega(S)=O_K(\log X/\log\log X)$. For fixed $\epsilon>0$ the supported-integer Euler product costs at most $(1-2^{-\epsilon})^{-\omega(S)}=X^{o(1)}$. The remaining harmonic factor, $X^\epsilon$ and the elementary divisor bound at R323 give (18) by taking $\epsilon$ arbitrarily small. A zero total has no outside denominator prime.

**R327–342.** Backwards growth bounds the root $j$ places before the end by $4X^{(2/3)^j}$. Leaving two free costs exponent $\sum_{j\ge2}(2/3)^j=4/3$ over all prefixes, with $O(\log\log X)$ lengths and shift denominator $\le X^{8/3+o(1)}$. Apply (18) once with $K=4$; singletons cost a harmonic sum. Splitting at $Z$ costs $ZX^{4/3+o(1)}+O(Y^2/Z)$ since $f(B)^2\mid B$. Taking $Z=Y^{1-2\beta/3}$ gives (20), also when $Z>\sqrt Y$ and the second class is empty. Deleting noncoprime pairs loses at most the fraction $\sum_{d\ge2}d^{-2}<1$ of the area main term plus $O_I(Y\log Y)$, giving $\gg_I Y^2$. The saving vanishes at $3/2$.

**R346–350.** At a nonhit the integer difference is already positive; a hit resets it to 1. The A2 correction is now between zero and the same upper envelope, strictly positive at every cut if repairs recur infinitely. That excludes rationality. With finitely many repairs the untouched suffix is positive rational and never hits zero, including the case of no repairs. For $(U_0,W_0)=(1,q^2)$ one has $U_i=1$, $n_i=q^{2^i}$, $W_{i+1}=W_i^2$. The original seed terminates at once. This example uses that representation: rescaling both integers need not preserve the repair process.

## Original verifier audit

|Lines|What was checked and what was not|
|---|---|
|P1–48, 356–363|Exact rational/integer helpers are sound on their positive inputs. Run without optimization: even the debug assertion disappears under optimization. Exit 0 reproduced.|
|P51–97|6,999 cuts, 5,630 exposed, 4,250 class checks including trivial $E=1$. Class factoring stops at 29 bits. Odd characters and the dyadic minimum are sufficient unit criteria, not explicit full-modulus witnesses. Some first roots are below the restart threshold 8; these are algebra controls, not mean or dichotomy tests.|
|P100–129|Eight decodings per mode, not eleven. Backward reconstruction tests a finite incoming endpoint; it does include index zero but not the whole correction interval. Constant modes do not test hit-dependent C3.|
|P132–178|Correct leading vectors and slope. The $16,3/8$ corrections are inputs. The seventh-degree upper sum and next term are valid; the tolerances use point estimates and reciprocal floor, not outward interval comparisons. A small error bound alone does not certify every strict comparison at its stated tolerance.|
|P181–205|Actual local pairs, but P189–192 rounds **down** a linearized target. Write $w=1/(1024x)$, $\rho=1/3+3/(2c^3)$. The exact multiplier lies between $1-\rho w$ and $1-\rho w+w^2$ by Taylor's theorem. For $c=3073$ the normalized position within the CRT step lies in $[0.836,0.837)$, so the nearest $y$ exceeds the script's by $8ax$. Same error order, different witness.|
|P208–266|Three separate joined blocks, eight bridge choices against seven multipliers each. P239–244 selects $b_0$ from $b^*$ rather than targeting $T_0=1/10$ then selecting $c$. Indeed $b_0\ge4(b^*)^{3/5}$ and $j\le(\sqrt{b^*/b_0}+1)^2$, so $b_0^2/(16j^3)\ge64/(1+\sqrt{b_0/b^*})^6$, far above $e^{0.3}$ for these samples. P221 checks positivity, not the 0.4–0.6 band. No arbitrary-gap induction or 64th-power regime is tested.|
|P269–321|All three pairs at indices 1, 5, 10 and seven old-prime checks. Prime search, not a literal marker CRT construction. Gaps below 20, prime roots only, low lift precision, $H=1$. Correctly separated from growth in R386.|
|P324–353|17,898 shifted checks and 1,950 two-root controls. No negative shifts, zero sum, first roots 1–3 in (18), summed majorant, all-length height count or C3 repair run.|

The independent script checks 2,921 cuts with explicit witnesses, cell envelopes, both $H$ and cancellation, certified nearest CRT choices and outward log bounds. Its first fitted block uses $h=1250$, $c=122258433$ and ten bridge choices against nine multipliers. A **separate** factored character history uses markers 1, 21, 43, repeated prime powers and all three pairs; it is not a growth construction. There are 20,025 signed pair/shift checks. Independent forward and backward enumeration at $X=Y=216$, $I=(0,1/49)$ agrees on 9 capped terminations among 282 reduced seeds. The backward search before imposing height reaches lengths 1–4. These are finite checks only.

## Progress toward unconditional Square Greedy

A1 constrains all putative rational counterexamples but leaves moving classes. A2 is an exact recognition criterion, not an existence proof. B rules out an inference from projected constraints to a common rational numerator; its irrational witness is not a counterexample to termination. C controls capped final height only. Neither a nonterminating rational seed nor universal termination follows.

## Required revisions

1. R285–289: use $Q^2$ in both general B1 occurrences, specialize to 16 for B3 or $Q=4$, and scale the gap by $d$ for a fixed multiplier.
2. R386 and P181–266: label the linearized floor and alternative entry preparation as finite variants, or test the prescribed nearest choice and first target. Describe the tolerance assertions as proxy checks unless interval margins are propagated. No change to (9)–(10), (15), the diagonal conclusion or (20) is needed.

## Reproduction

From the laboratory root, with assertions enabled:

~~~sh
python3 -B theory-exploration/round10/r10-redteam/verify_r10_rt_x.py
~~~

Observed exit status **0**. Final line: `R10-RT-X PASS (finite probes only)`.
