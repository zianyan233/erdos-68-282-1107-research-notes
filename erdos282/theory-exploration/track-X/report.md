<!-- SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude -->
<!-- Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved. -->

# Track X — A sign interval forces two incompatible rational fibres

**[PROVED] Main result (paper proof).** There is no identity over the rationals
\[
 F-F\circ G=N^{-2}+U^{-2},\qquad
 (\deg N,\deg U,\deg G,\deg\operatorname{den} F)=(3,6,3,8)
 \tag{1}
\]
with polynomial \(N,U,G\) and reduced rational function \(F\). Consequently, in the archived two-output rational self-map model of an infinite greedy orbit, the first output cannot have projective degree **three**, even allowing rational rather than polynomial outputs. This removes the entire degree-three row of the December 21 classification, not just a choice of coefficients or seeds.

**[OPEN]** Neither version of #282 is decided. The new argument is not Lean-checked. Its inputs from the archive are identified below; the elliptic-curve calculation is included, not inferred from a search.

## 1. First-principles diagnosis

The square question is about a *particular expansion*, not existence of an expansion. The archived Lean definition `lean/LocalObstructions.lean:77–78`, the application to the imported declaration in `lean/GreedyTransfer.lean:213–225`, and the type equivalence in `updates/2026-12-19/creative-D/proofs/Recycling.lean:1085–1086` give the rational input window
\[
 [0,\pi^2/6-1)\ \cup\ [1,\pi^2/6).
\]
In particular it is not all of \((0,1)\). The endpoints 0 and 1 are trivial; the upper interval starts by removing 1. All archive paths below are relative to the authorized square archive.

**[CANDIDATE] Diagnosis.** To construct an infinite expansion one could try to make the tail a rational function of a parameter that regenerates after two steps. But a formula valid at infinitely many parameters continues as an identity, including at real parameters never visited. The missing constraint in that construction is the geometry of the *negative* values of a tail that is positive on the orbit. Subtracting squares traps a negative interval strictly inside itself. Across the interval there must then be two exterior periodic poles. The cost of making the identity singular at those poles leaves very little freedom inside.

This uses the even exponent twice: positivity on the whole punctured real line and even pole orders of the output terms. Odd greedy would involve first powers with changing signs under continuation; I see no comparable automatic trapping law there. The argument deliberately tests a possible **disproof** of square termination, rather than assuming termination.

## 2. Exact object: signed pole incidence with a contact budget

Take any nonconstant real polynomial \(G\), real rational \(F\) with only even-order finite real poles, and nonzero real polynomials \(N_i\). Put \(D=\sum_i N_i^{-2}\). The following data can be read off the functions without assuming an identity or iterating any greedy algorithm:

* Mark each finite real pole of \(F\) by its sign on a punctured neighborhood and half its order \(s_x\); set \(s_x=0\) elsewhere. Mark the intervals on which the sign is negative, filling in negative poles. Draw \(x\to G(x)\) between poles whenever the image is a pole.
* At real points put \(m_x=\sum_i\operatorname{ord}_x N_i\) and \(e_x=\operatorname{ord}_{t=x}(G(t)-G(x))\). A **contact** is a pole with \(m_x>0\). The local cost is
  \[
  w_x=s_x+m_x-e_xs_{G(x)}.
  \]
  When \(F=R/S^2\) in lowest terms, extend these multiplicities to complex points using \(s_x=\operatorname{ord}_x S\). Then \(w\) is the finite divisor of \(W=S\prod_i N_i/S(G)\).

**[PROVED] Budget law.** If \(F-F\circ G=D\) and the denominator is \(S^2\), then \(W\) is polynomial. Indeed the pole order of \(F\circ G=F-D\) is at most twice the maximum of \(s_x\) and the individual output multiplicities. Hence \(w_x\ge0\), and at any contact \(w_x\ge1\). Its total cost is
\[
 \deg W=\sum_i\deg N_i-(\deg G-1)\deg S.
\]
A stronger real rule holds: if \(G(x)\) is a positive pole, then \(x\) is a positive pole and \(s_x\ge e_xs_{G(x)}\), by adding nonnegative singularities in \(F=F\circ G+D\).

For odd-degree \(G\), surjectivity and finiteness now imply that the positive poles are permuted, each with exactly one real preimage. Around each cycle the inequalities force \(e_x=1\) and constant \(s_x\). Thus at these poles \(w_x=m_x\). The permutation preserves order for positive leading coefficient and reverses it for negative: the sign of \(G(t)-y\) on either side of its unique real root is fixed by its signs at infinity. This part is close to the archived positive-pole method. The new use below is to make an *interior negative component* force two separate rational splitting conditions.

## 3. Proof and construction tests

### 3.1 [PROVED] Reduction to a quadratic sign test

Use the archived theorem `SqAdjacent.adjacentSquare` (`updates/2026-12-20/core-obstructions/proofs/Adjacent.lean:222–239`). It applies to (1): the identity clears to `SqBlock.Telescope [N,U] R P G 1`, the denominator degree is even and \(8+1=3+6\). It gives \(P=aS^2\) over \(\mathbb Q\). Absorb the constant into the numerator. This is the only prior block theorem needed to prove (1) impossible.

A pole of \(F\) at infinity would triple its order under composition, impossible in (1). Subtract \(F(\infty)\); the vanishing order is then exactly six, since composition triples it and the right side has order six. Make \(S\) monic and divide both outputs by the leading coefficient of \(N\), multiplying \(F\) by its square. Thus
\[
 F=R/S^2,\quad S,N,R\text{ monic of degrees }4,3,2,\quad
 W=SNU/S(G),\quad \deg W=1.
\]
There is at most one contact, necessarily rational if it occurs. Define the intermediate numerator
\[
 T=RN^2-S^2,\qquad
 \frac{T}{S^2N^2}=U^{-2}+F(G),\qquad
 TU^2-S^2N^2=W^2 R(G).                                    \tag{2}
\]
The middle expression has order 12 at infinity (the two terms have orders 12 and 18), so \(T\) is quadratic with positive leading coefficient.

### 3.2 [PROVED] Nonnegative case: the intermediate square forces an impossible composition

Suppose \(R\ge0\) on the real line. A real zero of \(R\) is impossible: there \(F\) is regular and zero by coprimality, whereas nearby \(F\ge N^{-2}\) is bounded away from zero. Thus after translating the parameter, conjugating \(G\) accordingly, \(R=t^2+q\) with \(q>0\).

Equation (2) gives \(T\ge0\) everywhere by continuity. At a real root \(z\) of the cubic \(N\), \(T(z)=-S(z)^2\), so \(S(z)=T(z)=0\). This contact exhausts \(W\); hence \(T=c^2W^2\) for a real \(c\ne0\). Put \(M=SN/W\), a polynomial of degree six. Then
\[
 (cU-M)(cU+M)=R(G),\qquad S(G)=MU.
\]
One factor has degree six, so the other is a nonzero constant. Therefore both \(U,M\) are affine functions of \(R(G)\), and injectivity of substitution by \(G\) shows \(S\) is quadratic in \(R\). In particular \(S\) is even. Subtracting the reflection of \(T=RN^2-S^2\) gives \(R(t)(N(t)^2-N(-t)^2)=T(t)-T(-t)\) of degree at most one. Hence \(N\) is odd, \(z=0\), and
\[
 S=t^2(t^2+s),\quad N=t(t^2+u).
\]
The degree-six and degree-four coefficients in \(T\) give \(2s=2u+q\), \(s^2=u^2+2uq\), i.e. \(u=q/4,\ s=3q/4\).

Now \(S(G(0))=M(0)U(0)=0\), so \(G(0)=0\) since \(S\) has no other real root. As \(M\) is affine in \(G^2+q\) and vanishes at zero, it is proportional to \(G^2\). But up to a nonzero scalar it is
\[
 t^2(t^2+3q/4)(t^2+q/4),
\]
with four simple complex roots. Contradiction.

### 3.3 [PROVED] Negative case: trapping forces a contact on a swap

Suppose \(R\) has distinct real roots \(l<h\). On \(I=[l,h]\) the sign is negative in the interior, including negative poles. In fact **\(G(I)\subset(l,h)\)**. At ordinary points this follows from \(F(G)=F-D\); near any point of \(I\), approach from the interior avoiding the finitely many singularities. There \(D\) has a uniform positive lower bound (polynomials are bounded on \(I\)). The image cannot limit to an endpoint, where \(F\) is continuous and zero, or to the positive region. This proves strict trapping even at poles.

There is a fixed point \(c\) inside. For \(H=G\circ G\), the signs of \(H(t)-t\) at \(-\infty,l,h,+\infty\) are \(-,+,-,+\). So there are fixed points outside on both sides. Every real periodic point is a pole: if any member is regular then its successor cannot be a positive pole, but could a priori be a negative pole. To rule this out, note that a negative pole maps to a negative pole by \(F(G)=F-D\); a positive pole is already on a positive cycle. Hence a cycle containing a pole consists of poles. On a wholly regular cycle summation contradicts strict decrease. Thus \(c\) is a negative pole and both exterior points are positive poles.

We use a local observation. At a pole of even order \(m\) with leading term \(a t^{-m}\) in centered coordinates, if a return map \(J\) has multiplier 1 and first displacement \(J(t)-t=b t^k+\cdots\), then
\[
 F(t)-F(J(t))\sim ma b\,t^{k-1-m}.                         \tag{3}
\]
This follows by expanding each Laurent term. For a cycle with no contact the return difference is regular and strictly positive at its center, so \(k=m+1\) and \(ab>0\). Before applying (3), cancellation of the top pole requires multiplier \(\pm1\) (a critical return would increase pole order).

If the cubic has positive leading coefficient, every positive pole is fixed. At least one of the two exterior poles is not a contact. Its multiplier is positive by unique preimage and simplicity, hence 1. By (3), \(G-t\) has a triple root there, excluding every other fixed point. Impossible.

For negative leading coefficient the positive poles are reversed, and none can be fixed: a positive fixed pole \(p\) would have a unique real preimage and \(G(t)-p\) would have sign opposite to \(t-p\), impossible at \(c\). Thus they occur in swaps. **Every such swap needs a contact.** Otherwise normalize its members affinely to 0 and 1 and write
\[
 g(t)=1-t+t(t-1)(At+B),\qquad A<0.
\]
The two slopes \(u=-1-B,\ v=-1+A+B\) are negative. Their product must be 1. The quadratic coefficient of \(g^2_{\rm iter}(t)-t\) at zero, multiplied by \(u^2\), is
\[
 u^2\{v(B-A)+(2A+B)u^2\}=(u+1)^3(u^2-1).
\]
It cannot vanish: \(u=-1\) would imply \(A=u+v+2=0\). This contradicts (3), which demands order at least three.

There is therefore exactly one positive pair \(p<l<h<q_1\), and the unique root of \(W\) is one member. Both are rational since \(G\) is rational over \(\mathbb Q\). Each is a simple root of \(S\): the contact has \(m_x=w_x=1\), so the two-step difference has a pole of order two. If the return multiplier were 1 the quadratic-coefficient computation would give pole order \(2s_x-1\), odd; otherwise the order is \(2s_x\). Thus \(s_x=1\).

### 3.4 [PROVED] The other two slots force a second rational fibre

There are no contacts left at negative poles. At any negative fixed point the multiplier is \(\pm1\). For \(+1\), (3) forces a triple fixed point and pole order two. For \(-1\), translate to the fixed point and write
\[
 G(t)=-t+B t^2-Ct^3,\quad C>0,\qquad H(t)=t+2(C-B^2)t^3+O(t^4).
\]
If \(C=B^2\), the first displacement is \(+4B^4t^5\), impossible by (3) with negative leading pole coefficient. Otherwise (3) gives pole order two and \(B^2>C\). Hence every negative fixed point is a simple root of \(S\) and crosses the diagonal downwards (also in the triple case). There is only one: two downward crossings require another intervening fixed point not crossing downwards. No positive fixed point exists.

After removing the two rational positive roots of \(S\) there is a rational quadratic with one simple real root \(c\), hence another distinct real root \(d\). It is a negative pole and must map to \(c\), since negative poles map to negative poles and \(d\) is not fixed. Both are rational: if conjugate, the fixed-point equation at \(c\) would also hold at \(d\). We can translate \(c\) to 0 over \(\mathbb Q\). The swap still straddles 0.

* **Multiplier \(+1\).** Now \(G(t)=t-Ct^3\), \(C>0\). The nonzero preimage \(d\) has \(Cd^2=1\). For swapped \(x,y\), adding the equations gives \(x^3+y^3=0\), so \(y=-x\) and \(Cx^2=2\). This would make \((x/d)^2=2\) over the rationals.
* **Multiplier \(-1\).** Choose \(k^2=C\) with \(r=B/k>0\). In coordinate \(z=kt\) the map is \(g(z)=-z+rz^2-z^3\), with \(r>1\). For swapped points \(z,w\) put \(s=z+w,\ P=zw<0\). Subtraction gives \(P=s(s-r)\); addition gives \(2s=2s(s-r)^2\). Thus \(s=r-1\), \(P=1-r\). In the original centered coordinate the sum is \(B/C-1/k\), rational, so **\(k\) itself is rational**. The swap and the nonzero preimage of zero now require, respectively,
  \[
    (r-1)(r+3)\quad\text{and}\quad r^2-4
    \quad\text{both rational squares}.                    \tag{4}
  \]
  Indeed the two polynomials are \(z^2-(r-1)z+1-r\) and \(z^2-rz+1\).

### 3.5 [PROVED] The two splitting conditions never coexist

We have \(r\ge2\); equality fails the first test. For \(r>2\) put \(v=\sqrt{r^2-4}/(r+2)\in(0,1)\). Then \(r=2(1+v^2)/(1-v^2)\), and (4) gives
\[
 j^2=(1+3v^2)(5-v^2),\qquad
 (X,Y)=(-3v^2,3vj)\in E:\ Y^2=X(X-1)(X+15).
\]
There is no rational point with \(-3<X<0\). The change \(X=4x-3,\ Y=4(2y+x+1)\) identifies this with [LMFDB 15.a6](https://www.lmfdb.org/EllipticCurve/Q/15/a/6), which lists rank zero and torsion of order eight. Here is a separate elementary descent check using only the standard Mordell–Weil finite-generation and prime-to-good-characteristic torsion reduction theorems.

On \(E(\mathbb Q)\), take the square class of \(X\), with class 1 at infinity and \(-15\) at \((0,0)\). This is a homomorphism: intersecting a line with the cubic gives product of the three abscissas equal to the squared intercept; through the origin the other two have product \(-15\). Vertical lines and the point at infinity give the same rule. A negative valuation of \(X\) is even by the equation, and a positive one away from 3 and 5 is even. Of the eight possible classes \(\pm1,\pm3,\pm5,\pm15\), the image contains \(1,-15,-3,5\) by the points listed below. Class \(-1\) is impossible: writing \(X=-m^2/n^2\) in coprime integers would make
\[
 -m^4+14m^2n^2+15n^4
\]
an integer square, whereas its residues modulo 16 are only 7, 12, 15. Thus the image has exactly four elements.

The kernel is \(2E(\mathbb Q)\). Indeed for a nonzero square \(X\), either \(X=1\) or \(X>1\), and \((X-1)(X+15)\) is a square. In the latter case the two factors have the same class, either 1 or 2: their difference is 16 and negative valuations inherited from \(X\) are even. Class 2 is impossible at 5. If \(v_5(X)\le0\), then \((X+15)/X\) is a unit congruent to 1 modulo 5, whereas 2 is nonsquare. If \(v_5(X)>0\), it is at least two, and \(X+15\) has odd valuation. Thus all three differences from \(0,1,-15\) are squares, also at \(X=1\). To see divisibility by two directly, choose their square roots with product \(-Y\), and let \(s_i\) be the elementary symmetric functions of the roots. In coordinate \(T=X'-X\), subtracting the square of the line \(Y'=s_3-s_1T\) from the cubic gives \(T(T-s_2)^2\). The line passes through the negative of our point and is tangent at a rational point, proving the claim. The reverse inclusion follows from the homomorphism.

Since there are four rational 2-torsion points including infinity, index four implies rank zero by finite generation. Good reduction gives 8 points modulo 7 and 16 modulo 11. The prime-to-7 torsion therefore has order dividing 8 and there is no 7-primary torsion by reduction at 11. The eight points are
\[
 O,\ (0,0),\ (1,0),\ (-15,0),\ (-3,\pm12),\ (5,\pm20).
\]
This excludes the required interval and completes the proof of (1). ∎

### 3.6 [PROVED] Consequence for a rational orbit model

Precisely, suppose \(x_i\in\mathbb Q\) evolves by a rational self-map over \(\mathbb Q\); two rational functions evaluated there give the successive integer roots \(n_{2i},n_{2i+1}\). Assume strictly increasing roots at least 2, positive rational remainders with \(r_j(n_j-1)^2<1\) and \(r_{j+1}=r_j-n_j^{-2}\), and a rational function taking values \(r_{2i}\) plus a fixed rational constant. Functions are reduced and defined on the orbit; projective degree means the maximum of numerator and denominator degrees.

If the first output has degree three, `SqTransfer.oddReduction` gives a polynomial identity preserving degrees, with cubic transition and the greedy degree spacing. Then `SqCross.oddOutput` forces \((b,f)=(6,8)\), contrary to (1). See `updates/2026-12-21/cubic-and-multi-rational/proofs/{Transfer,Cross}.lean`. These are imported mathematical results here, not a claim of a new kernel verification. Arbitrary rational orbits need not admit any such functions.

## 4. Self-audit: what breaks, what was already known

**[EXACT COMPUTATION]** Run from the repository root:

```sh
python3 -B theory-exploration/track-X/verify_track_x.py
```

The verifier uses integers and rational arithmetic only. Observed output:

```text
identity grids: flip, swap, quartic gap and nonsquare remainder OK
E: affine witnesses = 7 good reduction = {7: 8, 11: 16} excluded quartic mod 16 = [7, 12, 15]
one-sided toys OK; reduced 0<s<1, denominator <=200: 12231 tested, 0 hits
note 02: 6 double-Chebyshev words, 24 greedy cuts, 6 exact stops
```

The grid identities have degree at most nine in either variable after clearing the displayed denominators (the swap identity has degree at most five in \(u\)). The finite scan of \(v\), called \(s\) in the output, is only a sanity check. It is **not** the descent.

**[PROVED] Stress tests.**

* The flip with \(r=7/3\) swaps \(2,-2/3\), but the other discriminant is \(13/9\). At \(r=5/2\), both \(2,1/2\) map to zero but the swap discriminant is \(33/4\). Neither rationality condition alone suffices. The first gap also survives alone: \(R=t^2+4, S=t^2(t^2+3), N=t(t^2+1)\) gives \(RN^2-S^2=4t^2\). It is the second subtraction and composition that fail.
* The lab’s `notes/02-sublinear-families-and-a2-audit.md` supplies finite double-Chebyshev words. They really do stop in the tests. Two uses of a cubic formula inside a word are not a cubic self-map regenerating its tail. Neither these words nor the negative Pell terminal family are excluded. No lower bound for a projected denominator was assumed.
* The sign interval is not a certificate extracted from a finite greedy prefix. It comes from an identity on the entire parameter line. Finite shadows, individual congruences and local square classes cannot supply it. The square classes in §3.5 concern a fixed auxiliary curve *after* the global identity has forced two rational fibres; they are not probes of the input denominator.
* The archive already uses real positivity, neutral multipliers and the cost polynomial. In particular see `Positive.lean`, `RealCubic.lean`, `Dynamics.lean`, and the December 20 `core-obstructions/STATUS.md` paper discussion of maximal degree. The December 21 `cubic-and-multi-rational/STATUS.md` explicitly leaves \((3,6,3,8)\) open. The additional steps here are the negative-interval argument with **one** allowed contact, the forced simultaneous splitting in (4), and the alternative intermediate-square argument when there is no negative interval. The curve and its rational points are classical, not new.
* [Erdős Problems #282](https://www.erdosproblems.com/282) distinguishes the greedy question from representability by distinct reciprocal squares. A targeted literature search did not establish priority for this block exclusion. No priority claim is made; the comparison is to the stated archive frontier.

## 5. Verdict and one next question

**[PROVED]** The result removes an entire rational two-output degree, independently of orbit length, integrality tests on individual seeds, or a numerical height cutoff. **[OPEN]** It gives no mechanism forcing a general infinite word into this model. In particular it is evidence against a specific counterexample construction, not evidence that every input stops.

**[OPEN] Single next question.** Can a cubic two-output identity with \((a,b,f)=(4,7,10)\) have a negative interval? This is the next degree row with a quadratic normalized numerator and exactly one unit of contact cost. Section 3.3 still forces a rational exterior swap. But \(\deg S=5\) now leaves **two** slots after the swap and the interior fixed point, so the nonzero preimages of that fixed point could be a conjugate pair rather than a rational point. Deciding whether that pair is compatible with the output factorization is the precise place to test whether the method scales.
