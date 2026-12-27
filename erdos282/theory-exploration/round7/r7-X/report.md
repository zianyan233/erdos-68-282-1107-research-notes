<!-- SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude -->
<!-- Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved. -->

# R7-X · Full numerator precision in positive square-greedy windows

**[OPEN]** No decision of `Erdos282.erdos_282.variants.sq`. I found no infinite rational seed. There are two different height inputs below; neither is needed for the square-pair theorem.

* **[PROVED — PAPER]** The specific seed interval of R6-X §4.3 misses the second digit of both schedules. Changing the seed with the horizon gives exact positive shadows at every depth, with **all** prefix numerators, the same denominator rule, and entry denominator at most \(8n_t^2\) when cutting just before index \(t\) at the prescribed next scale.
* **[CONDITIONAL]** Under sharp higher abc, that exponent 2 is necessary for dyadic shadows of either schedule. Even the never-repeated prime schedule, for **every** bit policy, has transcendental total under this input. The polynomial exception is handled, not assumed absent.
* **[CONDITIONAL]** Under bounded-degree truncated Vojta (TV), even without the two bands, a fixed positive fraction of the log of some root in every sufficiently long late window must come from its radical. The window length and fraction are existential. The point is to convert a bound on algebraic dimension into a bound on *approximate multiplicative rank* for low-radical columns.
* **[PROVED — PAPER]** Two successive rational-square remainders at the two jumps in (14) require \(A_i\ge(16-o(1))n_i\), and \(A_i\ge(64-o(1))n_i\) for even outgoing numerator. Both constants are sharp locally. In an infinite rational orbit with \(n_{i+1}\ge n_i^{5/3}\) eventually, infinitely many such square pairs would force **all** late roots pairwise coprime, supported on primes \(1\bmod4\), with no late cancellation. Any fixed multiplicative improvement over that growth excludes the pairs eventually.

Labels govern their sections until changed. The seven labels are [LEAN VERIFIED], [PROVED — PAPER], [PROOF CANDIDATE], [EXACT COMPUTATION], [CONDITIONAL], [CONJECTURE], [OPEN]. No local Lean verification or independent certification of either external height input is claimed.

## 1. [PROVED — PAPER] The affine lattice, with the correct integral scaling

Use the incoming indexing of [R5-X §1](../../round5/r5-X/report.md) and the square archive's `lean/GreedyTransfer.lean`. The positive rule is
\[
 n_i=\max(n_{i-1}+1,\lceil r_i^{-1/2}\rceil),\quad n_{-1}=0,\quad
 r_{i+1}=r_i-n_i^{-2}.
\]
The allowed intervals are \([0,\pi^2/6-1)\) and \([1,\pi^2/6)\). In the upper interval subtract 1 first. Zero stays zero. In the lower interval an infinite run cannot take every root from 2, by the strict bound on the input. A last skipped \(m\ge2\) would leave less than \(m^{-2}\) but require at least \(1/(m+1)\) for the remaining roots, by integration. After a sufficiently late skip the ordinary rule persists since for \(n\ge4\)
\[
 0<r_{i+1}<\Delta(n_i)=(n_i-1)^{-2}-n_i^{-2}
 <\min(n_i^{-2},4n_i^{-3})
\]
on positive steps. This cap does not apply to a forced initial choice. Write \(L_i=\log n_i\); then \(L_{i+1}-\log4\ge(3/2)(L_i-\log4)\). In particular the sum is the input. For a fixed rational seed and late positive cuts,
\[
 B_i\mid B_0\prod_{j<i}n_j^2,\qquad
 \log B_i\le4L_i+o(L_i),\qquad B_i>(n_i-1)^2 .
 \tag{1}
\]
Here and below \(r_i=A_i/B_i\) is **ordinarily reduced**. For the upper bound sum \(L_{i-j}\le(2/3)^j L_i+O(1)\) and use \(i=o(L_i)\). In particular \(L_{i+1}\le(3+o(1))L_i\).

### 1.1 A rank-one translate inside shrinking intervals

Freeze the positive cuts \(s,\ldots,t\), the roots through \(t-1\) and the proposed ordinary denominators. In the integer unknowns \(a_i\) impose the bidiagonal system
\[
 B_{i+1} n_i^2 a_i-B_i n_i^2 a_{i+1}=B_i B_{i+1}.
 \tag{2}
\]
If soluble its integer points form one translate of
\(\mathbb Z\cdot((B_s,\ldots,B_t)/\gcd(B_s,\ldots,B_t))\): the homogeneous solutions have constant \(a_i/B_i\), and the displayed direction is primitive. Intersect with the positive cells, the fixed entry coordinate and \((a_i,B_i)=1\). No rounding at intermediate cuts is allowed. Equivalently take, for **each** endpoint,
\[
 D=D_{s,t}=\operatorname{lcm}(B_s,n_s^2,\ldots,n_{t-1}^2),\quad
 Z=D r_s-\sum_{s\le j<t}D/n_j^2,\quad
 T=D/B_t .
\]
The forced values are \(Z>0,\ T=\gcd(Z,D),\ A_t=Z/T\). Thus even when \(B_t/n_j^2\) is not integral the row is an integral test. For proposed \(B_t\mid D\), the congruence is \(T a_t\equiv Z\bmod D\), **not** modulo \(B_t\) before division. It implies \(T\mid Z\), then \(a_t\equiv Z/T\bmod B_t\). If \(0<Z<D\) and \(0<a_t<B_t\) it is equality. Outside this range one must also test the real lift. All rows use the same \(r_s\). More explicitly at \(s=0\), for \(p^k\parallel D\) put \(h=v_p(B_0)\). The simultaneous test reads
\[
 (D/B_0) A_0\equiv T a_t+\sum_{j<t} D/n_j^2\pmod {p^k}.
\]
The right side must first vanish modulo \(p^{k-h}\); only after dividing that factor does it determine \(A_0\bmod p^h\) by a unit inverse. Different endpoints must give that same residue. When \(h=0\) this is entirely a test on the proposed lift and the roots.

### 1.2 Prime orders, residues and parity

At a positive step abbreviate \(A=A_i,\ B=B_i,\ n=n_i\), use primes on the next state, and put
\[
 w=(B,n^2),\quad X=B/w,\quad Y=n^2/w,\quad
 V=(AY-X,w).
\]
Since \((AY-X,XY)=1\), the exact relations are
\[
 VA'=AY-X,\qquad VB'=BY,\qquad G=wV,\quad
 G A'=An^2-B,\quad G B'=Bn^2 .
 \tag{3}
\]
In particular \(VA'\equiv-X\bmod Y\) and \(VA'\equiv AY\bmod X\), with the stated factors, even at a shared prime. At \(p^e\parallel n^2,\ p\nmid B\), the first congruence retains all \(e\) layers. If \((n,B)=1\), it reads \(A'\equiv-B\bmod n^2\) while \(A'\equiv An^2\bmod B\). **The fresh part alone does not fix a digit of the seed numerator**: its right side is independent of \(A\). The dependence is in the simultaneous old residue and short real lift. For example \(1/16\) and \(3/16\) formally subtracting \(1/25\) give numerators 9 and 59 over 400, identical modulo 25; neither authorizes 5. For the first, the formal residual equals the excluded upper cap.

Let \(U(b)\) be the odd-order primes and \(J_i=U(B_{i+1})\setminus U(B_i)\). By (3), as in [R6-X (8)](../../round6/r6-X/report.md),
\[
 U(G_i)=U(B_i)\triangle U(B_{i+1}),\qquad
 \sum_{i=s}^{t-1}|U(G_i)|=|U(B_s)|-|U(B_t)|+2\sum_i |J_i|.
\]
Unequal positive denominator orders leave the larger one in force, as does a single positive order. Thus a birth needs \(v_p(B)=2v_p(n)>0\) and \(p^3\mid G\). Two distinct costs will matter:
\[
 \prod_{s\le i<t} G_i=
 \frac{B_s\prod_{s\le i<t} n_i^2}{D}\,T,\qquad
 U(B_t)\setminus U(B_s)\subseteq U(T)=U(D)\triangle U(B_t).
 \tag{4}
\]
Indeed \(U(D)\subseteq U(B_s)\). A birth still present at the endpoint on a formerly even prime costs at least \(\log p\) in \(\log T\). Churn may disappear from \(T\); it cannot disappear from the product of the \(G_i\). Replacing \(B_i\) by the minimal square clearer of notes 02–05 would invalidate this accounting.

## 2. [PROVED — PAPER] A full-precision height identity and two finite controls

For \(s<t\), use the primitive positive coordinates
\[
 (D/n_s^2,\ldots,D/n_{t-1}^2,D r_t;\ D r_s).
 \tag{5}
\]
The entries before the semicolon sum to the last. At every prime of \(D\), a denominator attaining its order gives a unit, including \(B_s\) by reduction. Outside \(D\) the first coordinate is a unit. Write \(\operatorname{rad}\) for the product of distinct prime divisors,
\[
 R=\operatorname{rad}(D A_s A_t),\quad e(a)=a/\operatorname{rad}(a),\quad
 C=\frac{\operatorname{rad}(B_s)\prod_{s\le j<t} n_j
               \operatorname{rad}(A_s)\operatorname{rad}(A_t)}{R}.
\]
Here \(C\) is integral. It counts excess root powers and repeated primes across the listed factors; in particular \(C\ge\prod_j e(n_j)\). The radical of (5) is at most \(R\). Its maximum \(H=D r_s\) satisfies the exact identity
\[
 \boxed{\frac H R=
 \frac{T\,e(A_s)e(A_t) C}
 {r_t B_s\operatorname{rad}(B_s)\prod_{s\le j<t}n_j}.}
 \tag{6}
\]
This follows by cancelling factors, using **both** \(D r_t=T A_t\) and \(B_s r_s=A_s\). In particular the smallness of the outgoing *value* can be charged without upper bounding the outgoing numerator twice. The projected schedules need not satisfy the additive relation in (5).

### 2.1 What fails at the actual R6-X seed

For both schedules of R6-X §§4.1–4.2, its §4.3 takes \(x-n_0^{-2}>2/n_1^2\). Already \(2/n_1^2>(n_1-1)^{-2}\) for \(n_1\ge4\). The true second digit is smaller. This failure is independent of rank and does not address choosing a better \(x\).

### 2.2 Exact shadows of unbounded length, not of bounded entry height

Keep either infinite root schedule of R6-X, with sufficiently large entry scale. For any \(t\ge2\) put \(S_t=\sum_{j<t}n_j^{-2}\). Choose the first power of four \(B_0>2n_t^2\), and the least odd \(A_0\ge B_0(S_t+n_t^{-2})\). Then
\[
 B_0\le8n_t^2,\qquad n_t^{-2}\le r_t=A_0/B_0-S_t<2n_t^{-2}.
 \tag{7}
\]
By backward addition \(n_{i+1}^{-2}\le r_{i+1}<2n_{i+1}^{-2}\) at all preceding steps, since \(n_{i+1}^2\ge n_i^3\). Also \(2n_{i+1}^{-2}<\Delta(n_i)\). This is a genuine positive orbit through the first \(t\) subtractions, in the lower window. At **all** cuts the exact denominators are \(B_0\operatorname{lcm}_{j<i}(n_j)^2\): the roots are odd and each used prime order is a strict record, so the maximal denominator order has a unique source. The true numerators satisfy (2) and all the bands (7) of R6-X for \(0\le i<t\). The endpoint band here does not prescribe the literal next digit \(n_t\); to prescribe that digit too, go one step farther. The original §4.3 interval for \(x\) was necessarily changed. This is not one seed at all horizons.


## 3. [CONDITIONAL] Sharp cost of a common numerator for both R6-X schedules

**External input HA.** Use only the fixed-length, fixed-number-field specialization of [sharp higher abc, Theorem B](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/Vojta/Unbounded/SharpHigherAbc.lean#L7-L23), with the [height and radical conventions](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/SharpHigherABC.lean#L28-L58). For a nonzero-entry zero-sum tuple of length \(m+2\), \(m\ge1\), over fixed \(K\), off a nonzero homogeneous polynomial in its first \(m+1\) entries,
\[
 h_{\rm proj}\le (1+\epsilon)\mathcal R+O_{K,m,\epsilon}(1).
\]
Here \(\mathcal R\) counts each prime ideal with unequal coordinate orders once, by log norm divided by \([K:\mathbb Q]\). Take both fields equal to \(K\), relative degree bound 1 and fixed positive cost exponent. Only the last entry of (5) gets a minus sign. This uses the result as an external hypothesis, not the placeholder proof in the statement file. Compare the archive's `docs/r2/height/ATG.md` §1 and `updates/2026-12-21/atg-higher-abc-and-witt-bridge/REPORT.md` §1: here the last **positive remainder** is a coordinate; the tuple need not terminate.

**Theorem 1.** For either schedule, including the square-index switch and arbitrary adaptive switches, suppose for arbitrarily large \(t\) a rational \(x=A_0/B_0\) realizes the ordinary prefix through \(t-1\) with \(r_t\asymp n_t^{-2}\) (fixed comparison constants). Then
\[
 \liminf\frac{\log(B_0\operatorname{rad} B_0)}{L_t}\ge2.
 \tag{8}
\]
Thus dyadic entry denominators have sharp minimum exponent 2 by §2.2; unrestricted entry denominators need exponent at least 1. The infinite real total is transcendental under HA.

**Proof of exception avoidance.** Fix \(m\), then take \(s=t-m\). The log ratios of the \(m+1\) roots starting at \(s\), relative to \(L_s\), equal
\[
 (1,\lambda a^{b_1},\ldots,\lambda^m a^{b_m})+o(1)
\]
with finitely many lists of switch counts, \(\lambda\) transcendental and \(a>1\) rational as in R6-X (6). The base logs are negligible compared with the target logs: \(O(\log(i+2))\) for successive primes and \(O_h(i\log(i+2))\) for packages, by the elementary prime bound of note 01. This also handles a change of blocks. In the first \(m+1\) entries of (5) divide out \(D\); the last of these entries is \(r_t\), with log \(-2L_t+O(1)\). For any fixed polynomial in these scaled entries, different monomials have different limiting logarithmic sizes on every list by transcendence of \(\lambda\). The finite minimum separation makes the largest dominate. Homogeneity removes the common scale. In particular HA applies eventually even if the rational seed varies. No independence of the prime supports was used.

**Rational cost.** Work on any subsequence with \(\log B_0=O(L_t)\); larger heights cannot violate (8). For fixed \(m\), \(\log D=O(L_t)\) by the prefix product and reverse growth, so \(\mathcal R=O(L_t)\). Take the limsup for each fixed \(\epsilon\) then let \(\epsilon\) decrease to zero. By (6),
\[
 -\log r_t+\log T+\log e(A_s)+\log e(A_t)+\log C
 \le \log(B_s\operatorname{rad} B_s)+\sum_{s\le j<t}L_j+o_m(L_t).
 \tag{9}
\]
Retain in \(C\) at least \(\prod_j e(n_j)\). The sum of **all** root radical logs through \(t-1\) is \(o(L_t)\) by the base bounds. Thus
\[
 2L_t\le \log(B_0\operatorname{rad}B_0)
              +2\sum_{j<s}L_j+o_m(L_t).
\]
The last sum with its factor 2 is at most \(4(2/3)^m L_t+o_m(L_t)\). Send \(m\) to infinity **after** the height limit. This proves (8), without a varying-dimensional HA constant. Formula (9) also charges the surviving odd orders from (4).

**Algebraic total.** Suppose the genuine real total \(\alpha\) has degree \(d\), \(K=\mathbb Q(\alpha)\). Use the tuple without \(D\), with \(r_s=\alpha-S_s\). For \(z\in K^\times\), let \(\nu(z),\beta(z)\) be the normalized logs of the numerator and denominator ideals. They are at most the absolute logarithmic height \(h(z)\). The finite part of projective height is at least \(\beta(r_t)\) (one digit is present), and at infinity use \(r_t\) everywhere except that at the specified real place use \(r_s\). The product formula gives
\[
 h_{\rm proj}\ge \nu(r_t)+d^{-1}\log(r_s/r_t).
\]
The radical is at most
\(\nu(r_t)+\nu(r_s)+\beta(r_s)+\sum_{s\le j<t}\log\operatorname{rad}n_j\):
denominator primes of \(r_t\) come only from this list. All heights are \(O_\alpha(L_t)\), since \(h(r_s)\le h(\alpha)+2\sum_{j<s}L_j+O(1)\) by the bounded partial sums. HA and the same exception argument imply
\[
 (2L_t-2L_s)/d\le 2h(r_s)+o_m(L_t).
\]
Divide by \(L_t\) and let \(m\) grow as above. This is impossible. The package total already has an unconditional transcendence proof by R6-X; the new HA deduction includes the fully independent columns and quantifies the cost of shadowing.

**A general alternative.** For each \(\delta>0\) there are fixed \(m,M,C_0\) such that in any infinite rational orbit every sufficiently late endpoint \(t\) with
\[
 \sum_{t-m\le j<t}\log\operatorname{rad}n_j\le(2-\delta)L_t
\]
has integers \(b_0,\ldots,b_m\), not all zero, \(\sum b_j=0,\ |b_j|\le M\), with
\[
 \left|\sum_{j=0}^m b_j L_{t-m+j}\right|\le C_0 .
 \tag{10}
\]
Indeed choose \(m\) so \(10(2/3)^m<\delta/2\). By (1), \(\log(B_s\operatorname{rad}B_s)\le10L_s\) eventually. Away from the HA polynomial the inequality (9) with arbitrarily small fixed linear error contradicts the displayed saving, since \(C\ge\prod e(n_j)\). Fix one sufficiently small error coefficient using \(\log R=O(L_t)\) with an absolute late bound from (1). On the polynomial, two largest terms are comparable within the number of terms, giving (10) by homogeneity and \(\log r_t=-2L_t+O(1)\). This is a bounded real ratio of monomials, **not** a multiplicative identity or a low-rank conclusion. In particular (10) alone is weak near \(n_{i+1}\asymp n_i^{3/2}\).

## 4. [CONDITIONAL] Removing all log nonresonance hypotheses for small radicals

**Theorem 2 (radical in bounded gaps).** Assume TV. Given \(C_*>0\), there exist \(N,\eta>0\) and a threshold such that any ordinary rational segment of \(N\) positive subtractions, starting at a sufficiently large \(n_0\) with \(B_0\le n_0^{C_*}\), has
\[
 \max_{0\le j<N}\frac{\log\operatorname{rad}n_j}{L_j}\ \ge\ \eta .
 \tag{11}
\]
Consequently every sufficiently late \(N\)-window of an infinite rational orbit passes this test, with absolute constants. For a fixed algebraic total of degree \(d\) an analogous late test holds with constants allowed to depend on the total. Thus even arbitrary switching among new composite bases of log \(o(L_i)\), with multiplicative integer cofactors of log \(o(L_i)\), cannot persist. This includes arbitrarily many different prime directions per step and arbitrary overlap. It does not exclude squareful roots with radical of fixed positive relative log.

### 4.1 The only geometric estimate used

Use [bounded-degree truncated Vojta, Theorem A](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/Vojta/Main.lean#L39-L60) as an external hypothesis, separately from HA. The following is the logarithmic Gauss bound of the archive's `docs/r2/polynomial/gauss.md` and `docs/r3/audit/gauss_audit.md` applied to an arbitrary fixed torus tuple \(z\). Along a generic sequence on an irreducible closure over a fixed number field, with point heights \(O(W)\), let \(\mathcal G\) be the projective vector of maximal minors of the columns \(d\log z_j\) in the function field over the ground field. Then
\[
 h(\mathcal G)\le \sum_{\mathfrak p:\,\exists j,\ v_{\mathfrak p}(z_j)\ne0}
             \frac{\log N\mathfrak p}{[K:\mathbb Q]}+o(W).
 \tag{12}
\]
For clarity, resolve the closure in a product of projective lines with reduced simple normal crossings inverse boundary at coordinate zeros and poles. Pullback of the product ample bundle is big and costs \(O(W)\). Outside fixed bad primes, boundary contact implies some coordinate is not a unit by spreading out the morphisms and the support equality. The truncated count has the displayed upper bound; fixed bad primes cost \(O(1)\). Wedges of top degree of the log differentials are sections of \(K_X+\text{boundary}\) by local monomial factorization. Their joint projective height is at most that line bundle height plus \(O(1)\) by the local maximum bound for finitely many sections in one trivialization. Use TV on the resolution, degree one for the rational lifts over the fixed field, and genericity for each fixed error coefficient. This is (12). Generic means eventually avoiding every fixed proper closed subset. Such a subsequence on a fixed closure exists by taking a minimal closed locus supporting infinitely many terms and diagonal avoidance over a countable algebraic closure. Projections remain generic on their image closures. All coordinates below are in a fixed field, and a component with dense rational points descends to it.

### 4.2 Why the dimension stops increasing

Fix a length \(N\) for now. Suppose \(n_0\to\infty\) and all \(N\) radical fractions tend to zero. Use \(W=L_0\). Set \(K=\mathbb Q,d=1\) for rational segments; for a fixed algebraic total \(\alpha\) take \(K=\mathbb Q(\alpha),d=[K:\mathbb Q]\). All root logs are comparable to \(W\) at fixed \(N\) by (1) and its finite version from \(B_i\le B_0\prod_{j<i} n_j^2\). For algebraic totals, \(h(r_0)\le 4W+o(W)\) on late restarts by the prefix product, and
\(2L_j\le d h(r_j)+O(1)\) by the real place. The same product estimate on the segment gives comparability and \(O_N(W)\) heights, also for the outgoing remainder. Write \(h(r_0)\le C_* W\), enlarging \(C_*\) to 5 for the fixed-total application.

Take a generic subsequence including \(r_0\) and all the roots. If \(n_i\) is transcendental over \(K(r_0,n_0,\ldots,n_{i-1})\) on this closure, apply (12) to
\[
 (r_0,n_0,\ldots,n_i,r_{i+1}).
\]
Choose a log differential basis from the earlier coordinates and adjoin \(d\log n_i\). Since \(r_{i+1}=r_0-\sum_{j\le i}n_j^{-2}\), replacing that last column by \(d\log r_{i+1}\) gives minor ratio **exactly** \(2/(n_i^2 r_{i+1})\), up to sign. Its height is bounded by \(h(\mathcal G)\), so \(h(n_i^2 r_{i+1})\le h(\mathcal G)+\log 2\). But
\[
 \begin{split}
 h(n_i^2 r_{i+1})&\ge \nu(r_{i+1})+(L_i-\log4)/d,\\
 h(\mathcal G)&\le \nu(r_{i+1})+2h(r_0)
                 +\sum_{j\le i}\log\operatorname{rad} n_j+o(W).
 \end{split}
 \tag{13}
\]
For the first line write height as numerator log plus archimedean negative parts. Multiplying by an integer cannot reduce the numerator ideal log, and \(n_i^2r_{i+1}<4/n_i\). The second follows from the actual subtraction for the denominator support. In rational coordinates the exact height in the first line is \(\log(B_{i+1}/(B_{i+1},n_i^2))\) when the product is below one. The same \(\nu(r_{i+1})\) cancels. Separate small representatives would not justify the differential identity.

Hence independence requires \(L_i/d\le2 C_* W+o(W)\). Choose \(k\) with \((3/2)^k>2d C_*\). No index \(i\ge k\) is independent, so the field of the roots alone has transcendence degree at most \(r=k+1\), **independent of \(N\)**. For \(d=1,C_*=5\), \(k=6\) works. This step is related to `docs/r3/height/chronological.md` in the archive but needs only one exchanged minor, no terminal identity or affine saturation.

### 4.3 From small Gauss height to approximate multiplicative rank

Here is the additional bridge. Work on the closure of the **roots alone over \(\mathbb Q\)**. Its dimension \(b\le r\) is unchanged by extension of constants. Put \(F=\mathbb Q(n_0,\ldots,n_{N-1})\) in that function field. Express their logarithmic differentials in a basis selected from them. By (12) on this smaller tuple every coefficient of the \(b\times N\) matrix \(M\) has height \(o(W)\) on specialization: each is a ratio of two minors and the total root radical log is \(o(W)\). Let \(E\subset F\) be the field generated over \(\mathbb Q\) by these finitely many coefficients. Every fixed member specializes with height \(o(W)\). **Do not** assume the coefficients constant over \(\mathbb Q\).

For any \(v\in\ker_E M\), \(\sum v_j\,d\log n_j=0\) still holds in the relative differentials over \(E\). For any transcendence basis \(z_1,\ldots,z_f\) of \(F/E\), take traces to \(E(z_1,\ldots,z_f)\) and residues at \(z_1=0\). The resulting integer row
\[
 \left(\operatorname{ord}_{z_1=0}
       \operatorname{Norm}_{F/E(z_1,\ldots,z_f)} n_j\right)_j
\]
annihilates \(v\). Indeed the extension is finite separable and tracing a logarithmic differential gives the logarithmic differential of the norm, by summing conjugates. All these rows lie in the \(E\)-row space of \(M\); their rational span has dimension at most \(b\) since rational matrix rank is invariant under field extension. If a character \(n^u=\prod n_j^{u_j}\), \(u\in\mathbb Z^N\), is transcendental over \(E\), take it as \(z_1\). The pairing with that row is the positive extension degree. Thus every integer vector annihilating the rows gives a character algebraic over \(E\). For \(f=0\) this is automatic.

Each such fixed character has specialized height \(o(W)\): clear the small coefficient denominators of its polynomial and use the rational root test, keeping the leading and constant coefficients nonzero by genericity. Choose pivot columns of the rational row space and clear denominators in one relation for each nonpivot. With \(X_j=(v_p(n_j)\log p)_p\), the \(\ell^1\) norm of \(\sum u_j X_j\) is at most \(2h(n^u)\). Consequently **all** columns have distance \(o(W)\) from the moving real span of at most \(b\) pivot columns. This uses no bound on how many primes occur in a column.

### 4.4 Closing the quantifiers with R6-X

For a single fixed algebraic total choose \(N\) sufficiently large that (5) of [R6-X Theorem 2](../../round6/r6-X/report.md) with dimension \(r\) has a strictly positive right side (take width \(m\) with \(2(2/3)^m<1/d\)). A vanishing mean fitting price on a late sequence of that **fixed** length is impossible. For rational varying entries, here is the uniform detail using R6-X Theorem 1 and its height calculation, checked in [R6-redteam §4.1](../../round6/r6-redteam/report_OX.md).

Take width 4 there, so the dimension of its auxiliary vector is 5. At cuts \(j\le N-1\) the right side of R6-X (4) is bounded by
\[
 (2(2/3)^4-1)L_j+(5/2)C_*W+o_N(W)
\]
for the above plane, since the asymmetric price is bounded by ordinary distance. Choose fixed \(j_0\ge4\) with \((3/2)^{j_0}>10 C_*\). For \(j\ge j_0\) this is at most \((-115/324+o_N(1))L_j\). Hence the same fixed-radius net and twisted-height argument there with \(\eta_{\rm net}=1/4\) applies: the perturbation costs at most \(L_j/16\) in this scaled bound. The number of such cuts is at most \(C_1^{r+1}\), independent of \(N\) and the entry, by the uniform subspace count and the spaced determinant in that proof. Choose \(N>j_0+C_1^{r+1}\) **before** the generic extraction. Failure of (11) for that \(N\) would give exactly the sequence just contradicted. This proves (11). Partitioning into disjoint windows gives lower density at least \(1/N\) for roots meeting the test on an infinite orbit.

**[OPEN]** The argument gives no numerical \(\eta\) or \(N\). The field \(E\) need not be small-height when root radicals have positive relative log. Algebraic dependence then need not approximate a multiplicative relation. This is the obstruction to extending §4 to general high-rank roots.


## 5. [PROVED — PAPER] A coupled-square construction and its sharp local obstruction

Try to keep the remainder the square of a rational, paying for each subtraction with a Pythagorean identity, allowing arbitrary cancellation and a fresh hypotenuse factor at each step. There is no assumption of nested denominators, a finite prime pool, a recurrence for the roots, or a small denominator for the square gap. We test even **isolated pairs** on a faster-growing trace. The archive's `updates/2026-12-19/creative-C/DISCOVERY.md` §2 controls long square-gap blocks with small gap denominators; `updates/2026-12-22/squareclass-gap-and-probe-obstructions/squareclass-independence.md` treats general squareclasses at higher growth. Here both classes must be trivial.

**Theorem 3.** Suppose \(r_i=(a/b)^2,\ r_{i+1}=(a'/b')^2\) in lowest terms, with ordinary roots \(n,m\) and a positive next remainder of root \(z\). Thus \(A_i=a^2,\ B_i=b^2\). Along any such sequence with \(n\to\infty\) and
\[
 m\ge(1-o(1))n^{5/3},\qquad z\ge(1-o(1))m^{5/3},
 \tag{14}
\]
one has
\[
 A_i\ \ge\ (16H^2-o(1))\,g n,\qquad g=(n,b),\quad H=(an/g-b/g,an/g+b/g)\in\{1,2\}.
 \tag{15}
\]
In particular the constant is at least 16, and at least 64 for even \(a'\). Both constants are sharp under the stated two-square hypothesis, not asserted sharp for three squares.

### 5.1 Two integer divisions using the next ceiling

Put \(d=an-b,\ D'=a'm-b'\), so \(0<d<a,\ 0<D'<a'\). Put \(g=(n,b),\ n=gq,\ b=g\ell\). The **exact** unreduced square numerator satisfies
\[
 v^2=(an)^2-b^2=d(2an-d),\qquad
 c=(v,bn),\qquad a'=v/c,\quad b'=bn/c.
\]
The integer \(v\) exists because the square root of an integral rational square is integral. We have \(g\mid c\mid g^2\): \(v/g\) is coprime to \(q\ell\) since \((aq,\ell)=1\). Set \(u=c/g\mid g\). In particular \(G_i=c^2\) in (3). The primitive hypotenuse \(aq\) is odd: if even, \(\ell\) is odd and the square \((v/g)^2\) is \(3\bmod4\). Thus \(a\) is odd, and the same holds for \(a'\) if one more square follows.

The factors \(aq-\ell,aq+\ell\) have gcd \(H=1\) or 2 and square product. After division by \(H\) both are squares, say \(x^2,y^2\), \(0<x<y\). Therefore
\[
 d=gH x^2,\quad 2an-d=gH y^2,\quad
 u a'=Hxy,\quad 4a u b'=g H^2(y^4-x^4).
 \tag{16}
\]
Here \((a,x)=1\), since \((a,d)=1\), and \(x^2+y^2\equiv0\bmod a\). From the **same** \(b'=a'm-D'\) one obtains
\[
 K=\frac{4a u D'-gH^2 x^4}{y}\in\mathbb Z,\qquad
 J=\frac{K^2+g^2 H^4 x^6}{a}\in\mathbb Z_{>0}.
 \tag{17}
\]
Indeed \(K=4aHxm-gH^2 y^3\). Squaring \(K y\equiv-gH^2x^4\bmod a\) and using \(y^2\equiv-x^2\bmod a\) gives the second division after cancelling \(x^2\). This cancellation is modulo \(a\), not \(a'\).

In fact, writing \(e=d/a,\ e'=D'/a'\), (17) gives an exact quantization:
\[
 \boxed{\quad
 \frac{A_i}{g}\,e\left(e^2+(4e'-e x/y)^2\right)
       =\frac J H\ \in\ 2H^2\mathbb Z_{>0}.
 \quad}                                                       \tag{18}
\]
Indeed \(K=Hx(4ae'-d x/y)\), \(gH^2x^3=Hxd\), and \(H^2x^2=Hd/g\). For \(H=1\), \(x,y\) are odd and \(K\equiv g\bmod2\), so \(J\) is even. For \(H=2\), use the **integral** expression \(K=4aHxm-gH^2y^3\) to see \(4\mid K\), whence \(16\mid J\) since \(a\) is odd. This proves (18) with all cancellation factors allowed. When \(H=1\), \(u a'=xy\) is odd, so even \(a'\) forces \(H=2\). The converse need not be used.

### 5.2 The limiting constants

Exact subtraction gives
\[
 e=n\left(1-(1+n^2r_{i+1})^{-1/2}\right)
       \le n^3 r_{i+1}/2 .
\]
Thus \(e\le(1/2+o(1))n^{-1/3}\), and \(e'\le(1/2+o(1))m^{-1/3}=o(n^{-1/3})\). Also \(x^2/y^2=e/(2n-e)=o(1)\). The factor multiplying \(A_i/g\) in (18) is at most \((1/8+o(1))/n\). This proves (15). In fact only \(z/(m^{3/2}n^{1/6})\to\infty\) is needed for the second jump. More generally, for fixed \(\theta>3/2\), replacing both exponents in (14) by \(\theta\) gives \(A_i/g\ge(16H^2-o(1))n^{6\theta-9}\), by the same comparison with \(n^{3-2\theta}\) in place of \(n^{-1/3}\).

### 5.3 Sharpness by a two-modulus construction

Choose either \(H=1\) or \(H=2\). Let \(t\to\infty,\ t\equiv3\bmod4\), and set
\[
 k=t^3,\quad x=2t\lfloor t^8/2048\rfloor+H,\quad
 a=H(k^2+x^6)/2,\quad f=4a/H^2 .
\]
Here \((k,Hx)=1\), \(a\) is odd and coprime to \(kx\), and the integer \(f\) is coprime to \(kHx\) (for \(H=2\), \(f=a\)). Take the least integer \(D'\ge\lfloor Hkx^3/16\rfloor\) satisfying
\[
 fD'\equiv x^4\bmod k,\qquad fD'\equiv x^4-tk\bmod Hx .
\]
The rounding cost is less than \(Hkx\) from the floor. Define
\[
 y=(fD'-x^4)/k,\quad n=H(x^2+y^2)/(2a),\quad b=an-Hx^2,\quad
 a'=Hxy,\quad b'=bn,\quad m=(b'+D')/a'.
\]
We have \(y\equiv-t\bmod Hx,\ (x,y)=1\). For \(H=1\) also \(y\equiv-t\bmod4\) since \(ky\equiv-1\bmod4\); for \(H=2\) the modulus \(Hx\) is already even. Thus \(y\) is odd. Modulo \(2a/H=k^2+x^6\), we have \(k^2\equiv-x^6,\ ky\equiv-x^4\), giving integrality of \(n\). We have \((a,b)=1\) and \((b,n)=(Hx^2,n)=1\) by the formula for \(n\), using that \(n\) is odd when \(H=2\). Thus \(a',b'\) are coprime by the primitive identity \(a^2 n^2-b^2=H^2x^2 y^2\). For \(m\), use
\[
 4a(b'+D')=H^2 y(y^3+k),\qquad
 m=\frac{H(y^3+k)}{4ax}.
\]
Since \((a,Hy)=1\), the first identity gives \(a\mid y^3+k\). For \(H=1\) the congruences give \(4x\mid y^3+k\); for \(H=2\) they give \(2x\mid y^3+k\). Hence \(m\) is integral. This realizes (16)–(18) with \(g=u=1,\ K=H^2 k,\ J=2H^3\).

Specifically \(k^3/x\to1024,\ a\sim Hx^6/2,\ D'\sim Hkx^3/16,\ y\sim x^9/8\). Therefore
\[
 n\sim x^{12}/64,\quad m\sim x^{20}/1024,\quad
 a^2/n\to16H^2,\quad m^3/n^5\to1 .
\]
Both ceiling errors \(Hx^2/a,D'/a'\) lie strictly between 0 and 1 eventually. The next positive remainder is \((m-D'/a')^{-2}-m^{-2}\sim 2D'/(a'm^3)\); hence \(z^2\sim a'm^3/(2D')\), giving \(z^3/m^5\to1\) by \(k^3/x\to1024\). This proves both constants sharp by actual ordinary steps, without requiring the next remainder to be square.

### 5.4 All-cut consequence for the adaptive cascade

For arbitrary rational positive steps let \(Q_i=\sqrt{B_i}/n_i^{3/2}\), \(\mu_i=n_{i+1}/n_i^{5/3}\). From (3),
\[
 Q_t=Q_s\prod_{s\le i<t}G_i^{-1/2}\mu_i^{-3/2}.
 \tag{19}
\]
At the first member of a square pair \(Q_i=(1-d/(an))a/\sqrt n\), so (14) gives \(Q_i\ge4-o(1)\). Under eventual \(\mu_i\ge1\), infinitely many pairs would therefore imply
\[
 \sum_{i\ge s}\log G_i+3\sum_{i\ge s}\log\mu_i<\infty .
\]
In particular \(G_i=1\) eventually, \(\mu_i\to1\), and any fixed factor gain \(\mu_i\ge1+\epsilon\) infinitely often is impossible. Even infinitely sparse parity births would break (19). When \(G_i=1\), (3) gives \((n_i,B_i)=1,\ B_{i+1}=B_i n_i^2\). The late roots are pairwise coprime. A later square state forces every intervening denominator back to this cutoff to be a square. For any such \(n_i\), at a later square cut \(t>i\),
\[
 A_t\equiv-B_i\prod_{i<j<t} n_j^2\pmod {n_i^2}.
\]
All factors on the right are units there. Thus \(-1\) is a square modulo \(n_i^2\); reduction modulo 4 excludes 2 and modulo odd primes requires \(p\equiv1\bmod4\). A late block now has **full** multiplicative rank, not just logarithmic rank. It still need not exist. In particular the attempted repeated Pythagorean construction cannot gain any fixed factor above the critical growth indefinitely or use infinitely many nontrivial cancellations there. This does not exclude slower square runs, nor general nonsquare remainders.

### 5.5 Discrete limits and a spacing condition

Still assume eventual \(\mu_i\ge1\) and infinitely many square pairs. By (19) let \(Q_i\to Q\ge4\). Since all late roots are odd and \(G_i=1\), the denominator parity is constant. On all sufficiently late square pairs \(g=u=1\), and \(H=1\) for even \(b\), \(H=2\) for odd \(b\). As \(\mu_i\to1\), we have \(e\sim n^{-1/3}/2\) by §5.2 and \(A_i/n\to Q^2\) along the pairs. Equation (18) now gives
\[
 J/H\longrightarrow Q^2/8,\qquad Q^2\in16H^2\mathbb Z_{>0}.
\]
In particular \(J\) stabilizes **on the pairs**, even if they have zero density. For \(H=1\), \(J\equiv2\bmod8\): \(K,x\) are odd and every prime of \(a\) is \(1\bmod4\) since \(a^2n^2=b^2+v^2,\ (a,b)=1\) and \(a\) is odd. Hence \(a\equiv1\bmod4\). Moreover \(x^2\sim(Q/2)n^{1/6}\), \(e'\sim n^{-5/9}/2\) and \(e x/y=O(n^{-1})\). Thus \(K\sim2Qx n^{-1/18}\), so \(K^3/x\to4Q^4\). The ratio 1024 in §5.3 is forced in the case \(H=1,Q=4\).

For \(H=2\), \(4\mid a'\) since \(u=1\) and \(x^2+y^2=an\) is odd. At a square-pair start \(A_i=a^2\equiv1\bmod8\), and throughout the late part (3) gives \(A_{j+1}\equiv A_j-1\bmod8\) since \(B_j\) is an odd square. Thus all late pair starts belong to one residue class modulo 8. This case cannot support an all-square tail.

## 6. [EXACT COMPUTATION] Reproduction and limits

From the lab root, with assertions enabled:

~~~sh
python3 -B theory-exploration/round7/r7-X/verify_r7_x.py
~~~

Exit 0, stdout:

~~~text
prefix height identities: 2228 births: 170 lost-layer cuts: 248
fresh exact dyadic shadows: 12 longest: 13
packages exact dyadic shadows: 12 longest: 13
square locks: 1974 parity and cancellation types: 6
sharp constant 16 : 49 exact two-jump checks
sharp constant 64 : 49 exact two-jump checks
~~~

The first scan takes reduced inputs in \((0,1)\) of denominator at most 150, first digit at least 4, and up to three subtractions. Births count prime events and lost-layer cuts mean \(T>1\). The verifier also checks longer traces including the distinct-root start of \(1/2\), the cubefree boundary control \(1/35\) of [R6-redteam §4](../../round6/r6-redteam/report_OX.md), and the cubic birth \(1/92\). The shadow replays use integer targets \(4(\lfloor n^{3/2}\rfloor+1)\) after the initial target, with fresh primes or three disjoint packages per dyadic block, not simulated transcendental ratios. They recompute every rational remainder and denominator for each horizon. The square scan uses \(4\le n<150,\ 2\le a<200,\ 1\le d<a\) and tests all surviving pairs; types record \(H,g>1,u>1\). Each sharp family uses \(7\le t<200,\ t=3\bmod4\) and checks the three cubed or squared ratios against a one-percent band. Nothing numerical verifies HA, TV, a limiting assertion or nontermination.

## `xhigh` / Next-Step Recommendation

**[OPEN]** No upgrade for a full solution on this evidence. For a focused follow-up, test the critical \(H=1\) regime of §5.5. In the minimum case \(Q=4\), an all-square tail would have \(J=2,\ K^3/x\to1024\) and \(a'=xy\). At the next cut the integer identity \(2xy=K_{\rm next}^2+x_{\rm next}^6\) must hold together with \(D'=x_{\rm next}^2\) in (17). The CRT construction enforces neither requirement. Can both divisions persist with split, disjoint root supports? No such compatibility is established.

## Mechanism Classification

* **[PROVED — PAPER] Self-developed here, relative to the supplied material:** the two successive divisions (17), the \(5/3\) square-pair threshold, its two parity extremizers and the use of the complete cancellation product at recurrent pairs. These are not general squareclass independence.
* **[CONDITIONAL] New combination:** the live-endpoint HA price with a sharp dyadic scale, and the log-minor to small character conversion by traces of norms in §4.3 followed by the R6-X obstruction. Neither is an unconditional substitute for its stated external input.
* **[PROVED — PAPER] Reorganizations and standard applications:** the bidiagonal lattice, ordinary gcd and parity accounting, primitive height bookkeeping, and one-sided dyadic approximation. **[CONDITIONAL]** The resolution and log-section estimate in (12) is the archive's method, not a new height theorem. Note 01 concerns compatible distributions, note 02 and notes 03–05 concern actual terminal families and splice constraints, and [R4-S](../../round4/r4-S/report.md) separates short representatives from occupied lifts. No terminal unit sum, distributional assumption, exchange representation or area estimate is imposed on the positive endpoint here.

## Handoff Candidates

1. **[PROVED — PAPER]** Independently check (16)–(19), especially the \(H=2\) case, cancellation \(u\), and the second CRT modulus in §5.3. These can be reviewed without either height hypothesis.
2. **[CONDITIONAL]** Check (5)–(9) with \(r_t\) as the last free coordinate, the fixed-width exception avoidance, and the degree factor for algebraic totals. Distinguish (7) from a prescribed literal next root.
3. **[CONDITIONAL]** Audit (12)–(13), then test §4.3 on nonconstant small coefficient fields. The essential quantifier is a fixed \(N\) chosen beyond the R6-X bound before taking the height limit.
4. **[EXACT COMPUTATION]** Replay the companion script independently; compare \(G\), \(T\), \(U(B)\) and the ordinary numerators rather than square-cleared substitutes.
