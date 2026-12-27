<!-- SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude -->
<!-- Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved. -->

# R3-S · One terminal multiplier for the entire chain

**[PROVED — PAPER] Gate 1: negative for the bounds developed here.** The
same unknown square controls integrality at *every* cut. The modulus
accumulates by lcm, not by multiplying independent probabilities. This
gives an exact reconstruction test, a counting bound for every subset of
frozen roots, and a precise obstruction: a class with room for **at most
one** short lift need not contain **any**. The original lifted ray and a
perturbation survive the upper bounds. In fact there are more than the
target number of integer root lists passing the simultaneous residue
test and the separate real test, although almost all lists in the
construction fail the joint short-lift test.

**[PROVED — PAPER] Gate 2.** The identities, reconstruction and packing
bounds below have no length cutoff. The obstruction is a family of
proofs for every length, not an extrapolation of the numerical replay.
**[OPEN]** Neither realization of the lifted exponents by actual words
nor a power saving for those words follows. There is no change here to
the three-term optimization or to the status of a prescribed seed.

## 1. What must cross the cut

**[PROVED — PAPER]** Use the strict cells of [03 §1](../../../notes/03-double-transfer-bound.md):
\(x_i^{-2}\le r_i<(x_i-1)^{-2}\), increasing integer roots at least
two, \(r_i=\sum_{j=i}^R x_j^{-2}=A_i/M_i^2\), \(N_*=x_R\).
The minimality test is \(p\mid M_i\Rightarrow p^2\nmid A_i\).
Indeed a reduced denominator of order \(f\) at \(p\) requires order
\(\lceil f/2\rceil\) in the clearer. All counts are of words; a given
word determines its input. We use the homogeneous log conventions of
[T-C §4](../../track-C/report.md); a zero exponent is not an integer
equality. Tags apply also to the displays in their paragraphs.

**[PROVED — PAPER]** With \(f=(M_i,M_{i+1})\), put \(u_i=M_i/f\),
\(v_i=M_{i+1}/f,\ d_i=x_i/(u_iv_i),\ e_i=f/d_i\).
The lcm of any two of the three clearers \(M_i,M_{i+1},x_i\)
clears the third when squared. Thus at each prime the maximum order
occurs twice or more; unequal clearer orders force the root to have
the larger order. This proves integrality and gives
\[
 (M_i,M_{i+1},x_i)=(d_ie_iu_i,d_ie_iv_i,d_iu_iv_i),\qquad
 A_iv_i^2=e_i^2+A_{i+1}u_i^2.
\]
In particular \((e_i,u_iv_i)=1\) by minimality. Write \(b_i=d_i u_i^2\).
The exact forward equations are
\[
 b_i M_{i+1}=M_i x_i,\qquad b_i^2 A_{i+1}=A_i x_i^2-M_i^2.
\]
Eliminating the *same* \(M_i^2\) from consecutive transfers gives
\[
 \boxed{ A_i x_i^4-b_i^2 A_{i+1}(x_i^2+x_{i+1}^2)
                      +(b_i b_{i+1})^2 A_{i+2}=0. }                 \tag{1}
\]
Thus for two clean cuts the coefficients are exactly \(1,-1,1\)
on the three indicated terms. One clean cut is not enough. In the
general case the middle expression is
\(A_{i+1}\operatorname{Norm}_{\mathbb Z[i]}(b_i(x_i+\mathrm i x_{i+1}))\);
simultaneously \(e_i^2-A_iv_i^2=-A_{i+1}u_i^2\). Neither this norm
nor a Pell solution alone recovers the common clearer.

**[PROVED — PAPER]** On a clean step let \(t=M_i/\sqrt{A_i}\).
Exactly \(A_{i+1}=A_i(x_i-t)(x_i+t)\), with \(0<x_i-t<1\)
at a nonterminal strict choice. For \(t\ge1\) the scale
\(M_i\sqrt{A_i}\) applies if the fractional gap is bounded below.
There is no such general lower bound here. In the flat part of the
unperturbed prefix the gap has exponent \(1/2-m_i\) in units of
\(\log M_1\), since consecutive numerator logs are both one.
The *last* prefix transfer instead sees the attached numerator
\(2(h-W_0)\) in §4, not necessarily one. This is why a generic-step
estimate cannot be iterated as an inequality.

## 2. Exact compositional test: the square of one integer

**[PROVED — PAPER] Theorem 1.** Freeze all digits but the last. Let
\(L=\operatorname{lcm}_{j<R}x_j,\ T=(L,N_*),\ a=N_*/T\).
Then \(T\mid L,\ (a,L/T)=1\). Conversely these conditions recover
that gcd. Put \(F_i=\sum_{i\le j<R}x_j^{-2}\), including \(F_R=0\).
There are divisors \(C_i\mid L\) such that
\[
 M_i=aC_i,\quad C_R=T,\qquad
 A_i=H_i a^2+J_i,\quad H_i=C_i^2F_i,\quad J_i=(C_i/T)^2.       \tag{2}
\]
Indeed \(M_i\mid aL\); at a prime where \(N_*\) exceeds the order
of \(L\), the terminal summand alone has maximal denominator order,
so \(M_i\) has the full terminal order. This proves \(a\mid M_i\),
even if \(a\) shares factors with \(T\).

**[PROVED — PAPER]** Fix proposed \(T,C_i\). Write \(H_i=h_i/D_i\)
in lowest terms, using \(0/1\) for zero. The row is impossible unless
\(D_iJ_i\) is integral. Otherwise it is the single condition
\[
 a^2\equiv -(D_iJ_i)h_i^{-1}\pmod {D_i},                       \tag{3}
\]
vacuous at modulus one. Two states \((r,D),(s,E)\) fail if
\(\gcd(D,E)\nmid r-s\); otherwise they intersect in exactly one
class modulo \(\operatorname{lcm}(D,E)\) by the linear congruence
for \(r+Dk\). Intersection is associative, including the empty
state. The block must also retain its exact sum: prepending a block
adds its sum to the incoming suffix sum when computing (2).
Equivalently store the block as a function of the incoming frozen
sum, returning the updated sum and the intersection of its rows.
Composition sends the **same** \(a^2\) through both blocks. This
works before any dyadic grouping.

**[PROVED — PAPER]** At a proposed integer lift require \((a,L/T)=1\),
and for each \(p\mid aC_i\) reject \(H_i a^2+J_i\equiv0\bmod p^2\)
after exact integer evaluation. Equivalently at that prime, after
(3), reject \(h_i a^2+D_iJ_i\equiv0\bmod p^{v_p(D_i)+2}\).
Keep the size conditions, increasing roots and all real cells using
\(F_i+1/(aT)^2\). These tests are necessary **and sufficient**:
the sums give a single seed, subtraction gives every proposed tail,
and the prime tests prove the claimed minimal clearers. A prescribed
seed \(r\) additionally requires \(r-F_1=1/(aT)^2\); one may not
change \(a\) while keeping that seed.

**[PROVED — PAPER] Primewise minimum formula.** On any realizable
list the denominator test has a stronger form:
\[
 D_i=\left(\frac{T}{(T,C_i)}\right)^2,\qquad
 D=\operatorname{lcm}_i D_i
   =\left(\frac{N_*}{\gcd(M_1,\ldots,M_R)}\right)^2,\qquad
 (a,D)=1.                                                       \tag{3a}
\]
To see this, if \(p\mid a\), the terminal is strictly above every
frozen root at \(p\) (also when \(p\nmid L\)). Thus
\(v_p(C_i)=v_p(T)=v_p(L)\) for every \(i\), so both \(H_i,J_i\)
are integral there. At every other prime multiplication by \(a^2\)
is a unit operation. The two summands of an integer in (2) must
have equal denominator orders whenever either has a denominator.
This proves the first identity and the unit assertion; taking
maxima of denominator orders proves the second, since \(C_R=T\).
One may therefore discard a mismatched denominator **before**
searching for lifts. In particular different primes can reach their
lowest clearer orders at different cuts. Keeping only the first and
last clearers can miss part of the modulus.

**[EXACT COMPUTATION]** For \(b=113,\ t=1282\) the greedy word
\((65,5b,65t)\) has minimal clearers \((5bt,13bt,65t)\).
The two endpoints give modulus \(13^2\); all cuts give
\(65^2=4225\). The mark for five is the second cut and that for
thirteen the first. The verifier reconstructs the common square
class from those different tails.

**[PROVED — PAPER]** For the merged class \((r,D)\), the number of
positive lifts in \([l,u]\) is at most
\(1+\lfloor (u^2-l^2)/D\rfloor\) for \(0\le l\le u\).
If \((r,D)=1\), it is also at most
\(4\,2^{\omega(D)}(1+(u-l)/D)\): at odd primes a unit root has
at most two choices and lifts uniquely; at two, dividing by one
root reduces to \(z^2=1\), with at most four choices since one of
\(z\pm1\) has order one for odd \(z\) at precision at least three.
The first bound needs no unit hypothesis. The additive one in
either bound is a capacity, not an occupancy estimate.

## 3. A global counting consequence without fixing all digits

**[PROVED — PAPER] Theorem 2 (arbitrary frozen subset).** Choose any
set \(I\subseteq\{1,\ldots,R-1\}\) of frozen positions; write
\(F=\sum_{i\in I}x_i^{-2}\), \(L_I=\operatorname{lcm}_{i\in I}x_i\)
(empty lcm one). Select any primes at which
one can mark a cut \(i_p\) with \(e=v_p(N_*)>m=v_p(M_{i_p})\)
and **every unfrozen nonterminal** root at or after that cut has
order at most \(m\). The marks need not coincide. Put
\[
 E=\prod p^e,\qquad Q=\prod p^{e-m},\qquad N_*=Ez,\qquad
 F_p=\sum_{\substack{i\in I\\ i\ge i_p}}x_i^{-2}.
\]
Then \(Q\mid E\mid L_I\), and \(H_p=E^2 F_p\) is a unit at its
selected prime, with
\[
          H_p z^2\equiv-1\pmod {p^{2(e-m)}}\quad(p\mid E).       \tag{4}
\]
Together these fix one unit square class modulo \(Q^2\); with
all marks at the first cut the coefficient is simply \(E^2F\).
Rational congruences use unit denominators. Indeed multiply the
marked tail identity by \(N_*^2\). The marked remainder and all
omitted terms in that tail vanish modulo \(p^{2(e-m)}\); the
terminal contributes one. Since \(p\nmid z\), this forces
\(v_p(F_p)=-2e\), hence \(p^e\mid L_I\).
This also covers cancellation *inside* the frozen sum. Replacing
\(e-m\) by \(e\) without checking \(m=0\) is not valid.

**[PROVED — PAPER]** For fixed frozen values, marks and \(E,Q\), the
number of terminal choices in \([N,2N)\) is at most
\[
              4\,2^{\omega(Q)}(1+N/(E Q^2)).                   \tag{5}
\]
This follows from (4) and the unit-root bound. All remaining digits
divide \(N_*\prod_{j<R}u_j\): use \(x_i\mid u_i M_{i+1}\) and
\(M_j\mid u_j M_{j+1}\). Thus for any specified common multiplier
\(G\) with all missing digits dividing \(GN_*\), charge at most
\(\tau(GN_*)^{R-1-|I|}\) completions per terminal choice. For an
unknown \(G\) sum over its allowed values. Even the choices of
\(E,Q\) cost at most \(\tau(L_I)^2\); allowing all marks
costs at most \(R^{\omega(L_I)}\) more. For a completely frozen
list one may mark a minimum-order cut at each active prime,
recovering \(Q^2=D\) of (3a). These are explicit finite
bounds for **every** \(R\); they do not assert a uniform
\(N^{o(1)}\) for an unbounded power of a divisor function.

**[PROVED — PAPER]** For the usual fixed-length homogeneous count,
write \(X_i=\log x_i,\ n=\log N_*,\ B=\log M_1\),
\(b=\sum_{i\in I}X_i,\ e'=\log E,\ q'=\log Q\). With
\(g\) the log price of enumerating the multiplier, (5) gives
\[
 C_{\rm count}\le b+g+[n-e'-2q']_+ +o(n),\qquad
 0\le q'\le e'\le b.                                           \tag{6}
\]
Here and below a homogeneous price omits the \(o(n)\). To justify
the loss, every relevant integer has polynomial height for fixed
length, and \(\tau(t)\ll_\epsilon t^\epsilon\) by bounding each
large-prime factor \(j+1\le 2^j\le p^{\epsilon j}\) and treating
the finitely many smaller primes separately. A refined dyadic box
uses the actual scales of \(E,Q,G\). No independence of different
frozen subsets is assumed. The same proof restarts on any suffix.

## 4. Falsification on the lift, including a perturbation

**[EXACT COMPUTATION]** The suffix input is the **small** witness of
[R2-A §5](../../round2/r2-A/report.md), audited in
[red-team A](../../round2/r2-redteam/report.md), not the full-cone
witness. In the order \((j,w,y,k,a,b,c,u,h,z,l,r)\) it is
\[
 (0,45480882,65711170,0,0,0,2510153,0,0,54837458,0,0).
\]
Write \(B_0=c+z=57347611,\ n_0=w+y+z=166029510,\ \theta_*=B_0/n_0\).
We use the reported terminal feasibility as input, not a new LP
certificate. Direct integer checks give
\(3w=2(c+y),\ 4w>3B_0,\ 3(c+y)<2n_0\) and
\(\min(2(B_0-w)+2(w+z-y),c+2(w+z-y))\ge B_0\).

**[PROVED — PAPER]** Normalize \(B=C_{\rm count}=1\).
Let \(k=R-3,\ s=1/2\) or \(17/32\). For \(1\le i\le k\) set
\(p_i=q_i=0,\ s_i=s,\ m_1=1,\ X_i=m_i-s,\ m_{i+1}=2m_i-s\).
Consequently \(X_i=(1-s)2^{i-1}\), and
\[
 h=m_{k+1}=s+(1-s)2^k,\quad
 (W_0,V_0,K_0)=h(w,y,c)/B_0,\quad n=h/\theta_*.
\]
The final three root logs are \(W_0,K_0+V_0,n\); the clearer logs
are \(h,h+W_0,n\). Only the last transfer has nonzero \(q_i=K_0\);
all \(p_i=0\). Prefix spacing follows from doubling; at the join
\(X_k=(h-s)/2<h/2,\ W_0>3h/4\).
The incoming suffix deficit \(h-W_0<h/4<m_k\) fits the preceding
positive sum. Inside the prefix \(s\le m_i\), and the adjacent-Pell
price already receives \(2s\ge1\) from its own cut. Inside the
triple use the displayed integer tests. Its relative excess zero
permits suffix count \(h\), hence also a whole-word count of one.

**[PROVED — PAPER]** Even giving away \(G\) for free, every (6)
costs at least \(b+[n-3b]_+\ge n/3\). For \(k\ge1\),
\(h\ge47/32\), hence \(n/3>1\). This applies to **all** subsets,
including partial prime selections, on the whole word or a suffix
still containing a prefix root. On the final triple, if the second
root is frozen the price is at least \(K_0+V_0>h\); freezing just
the first costs at least \(n-2W_0>h\); freezing neither costs \(n\).
The same alternatives cover the terminal pair. This handles \(k=0\)
as well. The scalar price of §2 obtained by enumerating the frozen
roots and charging the interval bound likewise pays at least
\(W_0+K_0+V_0>h\) on a full triple or longer suffix, and at least
\(K_0+V_0>h\) on a pair. These are statements about the enumerations
specified here, not lower bounds on the cost of optimal algorithms.

**[PROVED — PAPER]** Thus adding these prices does not move the
order of the named menu edge: the product inequality
\(m_{i+1}\le2m_i\) gives the lower bound \(2^{1-R}\) and \(s=1/2\)
gives the upper bound \(2\theta_* /(2^{R-3}+1)\). The perturbation
has \(B/n=\theta_*/h=\Theta(2^{-R})\) too. Relative to
\(3(2/3)^R\) either upper witness has ratio \(O((3/4)^R)\).
This does **not** say that all three-term or fixed-length methods fail.

## 5. Why the missing short lift is substantive

**[PROVED — PAPER] Theorem 3 (separation with integer frozen roots).**
For either prefix in §4 and each \(k\ge1\), let \(Y\) tend to infinity;
logs in this section are exponents to base \(Y\). There are at least
\[
                  Y^{(W_0+V_0)/2-2K_0-o(1)}                   \tag{7}
\]
distinct frozen lists with the indicated exponents. The exponent
exceeds one. For each list the real conditions hold throughout
\(Y\le a\le2Y\), and the *whole* arithmetic system (2)–(3),
including minimality, has a common positive integer solution if the
height restriction on \(a\) is dropped. In contrast, only
\(Y^{W_0/2+o(1)}\) lists in this construction **at most** have a
joint solution in that interval. This separation is not a count
over all words at those scales.

### 5.1 Construction and exact local orders

**[PROVED — PAPER]** Take the first \(k-1\) digits to be powers
of distinct odd primes admitting a square root of minus one,
different from five. Take \(x_k=KZ\), with \(K\) a power of five
of exponent in scale \(K_0\), and \(Z\) a power of another such
prime, its power index a multiple of four, of scale \(X_k-K_0>0\).
Primes are available indefinitely: a prime divisor of
\((2\prod p)^2+1\) avoids the preceding list and admits the
required root. Rounding power indices costs fixed factors at fixed
length. Put
\[
 P=\prod_{i\le k}x_i=KU,\qquad
 x_{k+1}=W,\quad x_{k+2}=KV,\quad x_R=aUWV=aT .
\]
Choose \(W,V\) odd, with \(U,K,W,V\) pairwise coprime, all prime
factors of \(W,V\) admitting a root of minus one, and require
\[
                       V^2+Z^2\equiv0\pmod {K^2}.              \tag{8}
\]
Here \(U\) has log \(U_0=h-1-K_0\), \(T=UWV\), \(L=KT\).
Take \(C_i=\prod_{j<i}x_j\) through \(i=k+1\), then
\(C_{k+2}=PW,\ C_R=T\). The intended suffix factor \(t\) in
R2-A notation is \(aU\). The only nontrivial gcd between two
frozen roots is \(K\). At five the pair
\(1/(KZ)^2+1/(KV)^2\) is integral by (8); thus the suffix
clearer acquires \(K\) precisely when \(x_k\) is removed and
loses it when \(KV\) is removed, provided \(5\nmid a\).

**[PROVED — PAPER]** At \(p^j\Vert T\) there is exactly one
frozen root \(x\) with that prime, to order \(j\).
Before and including its position the necessary cancellation is
exactly
\[
           (aT/p^j)^2+(x/p^j)^2\equiv0\pmod {p^{2j}}.           \tag{9}
\]
Indeed all other frozen terms are integral there. After removal
only the terminal carries that prime, forcing the full order \(j\).
Every (9) has two unit roots for \(a\), by lifting a root of
minus one (the derivative is a unit). CRT gives a common \(a\)
modulo \(T^2\); in terms of **squares** it is one unit class.
In fact \(D_1=T^2\) because \(F_1\) has denominator of order \(2j\)
at each such prime and none at five. All other \(D_i\) divide
\(T^2\) by the specified \(C_i\) and (8). At primes dividing \(a\)
outside \(KT\) the terminal alone forces the full order in every
clearer. No other primes occur. This proves all minimality claims,
not just divisibility by a proposed clearer.

**[PROVED — PAPER]** Choose a representative in \([0,T^2)\)
and add \(T^2\) or \(2T^2\) to avoid five. This gives a genuine
word with the very same frozen list but a much larger terminal
root. For the short interval the last root has the required log
\(1+U_0+W_0+V_0=n\). All spacing inequalities have strict exponent
slack except at \(W\) to \(KV\); choose the fixed size factor of
\(V\) sufficiently large that \(W^3/(KV)^2<1/2\) uniformly.
Then at every nonterminal root \(x\) the later tail times \(x^3\)
is less than two for large \(Y\), since the other terms are
negligible at fixed length. The available scaled gap is
\(x(2x-1)/(x-1)^2>2\). Making the last root larger preserves
these inequalities. In the short interval the proposed real
\(A_i=(aC_i)^2 r_i\) have the required sizes but need not be
integers. The two tests do **not** use the same lift.

### 5.2 Quantity of lists and a second, incompatible size constraint

**[PROVED — PAPER]** To produce \(V\), lift \(i^2=-1\) with
\(i\equiv2\bmod5\) to \(K^2\). Since \(Z\equiv1\bmod5\),
\(iZ-1\equiv1\bmod5\) has a square root modulo \(K^2\), again by
the unit derivative. Take \(V=m^2+1\) with \(m\) in this root
class, even and divisible by the fixed primes of \(U\).
These independent conditions give one progression of step
\(O_k(K^2)\). In a fixed positive interval times \(Y^{V_0/2}\)
there are \(\gg_k Y^{V_0/2-2K_0}\) choices, giving (8).
The interval can implement the preceding large size factor.

**[PROVED — PAPER]** For each \(V\), take \(W=l^2+1\) for
positive \(l\asymp Y^{W_0/2}\) divisible by \(10\operatorname{rad}U\).
Exclude the at most two forbidden classes at each \(p\mid V\)
where \(W\) would vanish. Inclusion-exclusion over these primes
on that fixed progression gives a main term proportional to the
interval length times \(\prod_{p\mid V}(1-2/p)\), with error at
most \(3^{\omega(V)}\): each subset uses at most two classes per
prime and incurs at most one rounding error per combined class.
The product is at least \(3^{-\omega(V)}\), and
\(3^{\omega(V)}\le\tau(V)^2=Y^{o(1)}\). This proves (7);
every prime of the two norms has the indicated square root.
The inequalities used here reduce to
\[
 X_k=(h-s)/2>K_0,\quad V_0/2>2K_0,\quad
 h\,\frac{w+y-4c}{2B_0}>1,\quad 1+V_0<2(U_0+W_0).
\]
For the first use \(s\le17/32,\ h\ge47/32\); for the last two
substitute \(h\ge47/32\) and the integers in §4
(the last is \(h(2B_0+2w-2c-y)>3B_0\)).

**[PROVED — PAPER]** Now fix the prefix and \(W\) but **not**
\(V\). Freeze precisely those first \(k+1\) digits in (4).
For any short solution with the proposed clearers,
\(E=Q=UW\): the missing nonterminal \(KV\) is prime to this
product and \(M_1=a\) is a unit there by (9).
Consequently \(z=aV\) satisfies a single unit square class
modulo \((UW)^2\) independent of \(V\). Since \(1+V_0<2(U_0+W_0)\),
(5) gives \(Y^{o(1)}\) possibilities for \(z\), and factoring \(z\)
gives only \(Y^{o(1)}\) pairs. There are at most
\(O_k(Y^{W_0/2})\) possible \(W\)'s in this construction.
This proves the asserted upper bound and a vanishing proportion,
since \(V_0/2-2K_0>0\). In particular one cannot sum the
separate real and congruence survivors as actual solutions.
Conversely even this last upper bound costs more than \(Y\)
for \(k\ge3\); it is not a length-independent power saving.

**[PROVED — PAPER]** At \(k=0\) no prefix cancellation at five
is required: take \(K\) of log \(K_0\), \(U=1\), \(T=WV\),
\(C_1=K,C_2=KW,C_3=WV\), and \(a\) of log \(1-K_0\).
Use coprime \(W,V\) of the above norm type avoiding five.
Then \(KV\) alone carries five, and (9) at \(W,V\) supplies
the same unrestricted-height lift. No quantitative claim (7)
is needed at this endpoint.

**[PROVED — PAPER]** The obstruction has two distinct levels.
The exact state of §2 never forgets provenance. Projecting it to
nonempty congruences plus a separate interval loses the common
integer, even with all primes checked. Applying the stronger
joint packing bound (6) over arbitrary subsets instead loses
the frequency of occupied classes among the frozen lists. The
first loss is witnessed by Theorem 3; the second is the explicit
no-saving calculation of §4. Neither is a proof that an exact
integer chain lies on either log ray.

## 6. Reproduction and adverse controls

**[EXACT COMPUTATION]** From the lab root, with assertions enabled:

~~~sh
python3 -B theory-exploration/round3/r3-S/verify_r3_s.py
~~~

**[EXACT COMPUTATION]** The standard-library replay uses only integers
and fractions; no imported project data, external calls or generated
tables. The tested scopes are as follows.

- **[EXACT COMPUTATION]** [02](../../../notes/02-sublinear-families-and-a2-audit.md):
  29 twice-cubic members, including \(19^2\mid d\) and the smaller
  multiplier \(6b/19\) at member 29; 500 quintic words with both
  nonterminal clearers, the corrected class \(50\bmod59\), and
  three cross-prime controls. The smaller multiplier is not asserted
  to be minimal.
- **[EXACT COMPUTATION]** 47 words \((5,8,g,gb)\) from
  \(b^2+1=2g^2\) or \(26g^2\), testing the exact tail and, for
  coefficient two, clearers \((40b,8b,b,gb)\). Also 18 cubic ladders
  with the cancellation gcd from [T-C §4.5](../../track-C/report.md).
- **[EXACT COMPUTATION]** 48 dense words of lengths 3–8 with
  \(q=F+25j+7\), where \(F\) is the last repeated-squaring prefix
  root. The undersized \(q=7\) control after \(625\) is rejected.
  **[PROVED — PAPER]** For fixed length the prefix has slack:
  after \(x\) its infinite squaring tail is at most
  \(x^{-4}/(1-x^{-4})<2x^{-3}\), and \(q\ge F\) suffices.
  Over \((Fq)^2\) the numerator is \(1+q^2 A\) with
  \(A\equiv1\bmod25\), hence is prime to \(q\) and divisible
  by 25. Thus \(q\mid M_1\mid Fq/5\). The progression gives
  \(\gg_R N\) words in \(N\le Fq<2N\) with \(M_1<N\) and
  \(M_1\asymp_R N\); boundedly many dyadic slices suffice.
  This is a real obstruction at cap one.
- **[EXACT COMPUTATION]** Twelve changes from \((3,D)\) to
  \((3,Dp,pq,qu)\), \(D=7,8,11\). The verifier tests both greedy
  traces, the unchanged prefix difference, and the positive integer
  \(u^2(x-y)\) divisible by \(10\) and prime to \(u\).
  **[PROVED — PAPER]** The numerator over \(D^2p^2q^2\) of this
  scaled difference is
  \(u^2((p^2-1)q^2-D^2)-D^2p^2\). The script checks the necessary
  cancellations directly. These are moving inputs, not counterexamples
  to same-seed reconstruction.
- **[EXACT COMPUTATION]** Four integer skeletons of lengths 4–7:
  all binary split points of (3), every nonempty mask of the selected
  prime-power blocks in (4), no lift \(1\le a\le100\), and a larger
  genuine greedy lift with all minimal clearers checked. The replay also\n  tests (3a) on every word supplied with clearers and uses distinct\n  prime marks on a word with an interior minimum. These are
  arithmetic controls, not samples claimed to fit the asymptotic ray.
- **[EXACT COMPUTATION]** Every length 3–40: (1) on positive
  minimal clean integer segments (not claimed greedy), and coefficient
  by coefficient on the greedy repeated-squaring family using sparse
  powers; both rational log profiles, the join, spacing, prices and
  size inequalities. **[PROVED — PAPER]** In the latter polynomial
  check \(x_i=B^{2^{i-1}}, B\ge5\), every clearer is \(x_R\)
  since the cleared numerator is one modulo \(B\), and \(b_i=x_i\).
  Sparsity avoids materializing doubly exponential integers.
  The all-subset result at large lengths uses the algebraic envelope
  in §4, not an enumeration of exponentially many masks.

## 7. Academic value assessment

- **[PROVED — PAPER] (a) Specific to #282.** The exact loss factors
  in (1), the terminal multiplier with minimality filters, and the
  split-prime construction at the attached scaling locate a concrete
  failure of separate height and residue tests. They do not improve
  the current exponential order of the specified upper-bound menu.
- **[PROVED — PAPER] (b) Independent scope.** The frozen-subset
  implication (4)–(5) works for any finite sum of reciprocal squares,
  without greediness or order. Its useful feature is that both the
  forced factor \(E\) and the remaining modulus \(Q^2\) enter the
  count. The affine congruence intersection is elementary. The
  separation theorem is more specialized.
- **[PROVED — PAPER] (c) Overlap.** The ingredients are classical
  CRT, lifting of unit roots, divisor estimates and sums of two
  squares. [03 §§1–4](../../../notes/03-double-transfer-bound.md)
  already uses minimal coordinates, square locks and Pell fibers;
  [R2-A](../../round2/r2-A/report.md) prices Gaussian cofactors.
  The authorized square archive's
  <code>updates/2026-12-19/creative-D/DISCOVERY.md</code> discusses
  moving-input shadows and cancellation across subsets. This is a
  comparison with those arguments, not an exhaustive literature
  review or a priority claim.
- **[OPEN] (d) Next gap.** One needs a bound for the number of
  frozen lists whose prescribed square class actually has a root in
  the required short interval, with the other subset locks imposed
  on that very root. Theorem 3 gives a saving on a restricted
  construction only. **No xhigh proof push is justified yet**:
  there is no demonstrated uniform occupancy lemma that beats the
  additive one after summing over the remaining frozen roots.
