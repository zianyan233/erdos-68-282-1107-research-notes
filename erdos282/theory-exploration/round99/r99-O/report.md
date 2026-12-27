SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R99-O | Incompatible quadratic demands at two moving odd primes

Consider the original odd greedy trajectory from a fresh prime head X, with all heads above one, and support contained in two odd primes X and q. We allow all true fees. This report treats sufficiently large X and q **both variable**, without any moving-place Diophantine approximation theorem. It rules out coexistence of the two quadratic critical types, not all critical types.

For such a surviving trajectory the two odd scales are $X$ and $Z=q^a$ as in [R96-O §2](../../round96/r96-O/report.md). A scale R is seen at a head R or twice R. Write S for the other scale. Let $p$ be the prime of R, $e=v_p(R)$, and $W=v_p(2b+r)$ with b the current denominator, $r=g y$ the raw gap of a row with fee g and next head y. A demand is **deep** if $2W\ge e$. Consider these two types, starting at the row of that derivative, where A,B,E are pure powers of two:
$$
 \begin{array}{c|l}
 I & A\xrightarrow{h}S\xrightarrow{g}2R\xrightarrow{l}S\\
 II& S\xrightarrow{g}B\xrightarrow{h}R\xrightarrow{t}E .
 \end{array}                                                              \tag{1}
$$
Type II here requires a **pure** E.

**Theorem.** For all sufficiently large X and q no pair can support a deep type I or II demand for each scale. Even the two witnesses may come from **different** survivors at the same X,q.

**Consequence.** Suppose all deep demands in the two-prime class for this pair are of types (1), or count just survivors with that restriction. Then in B consecutive integers the count of starting denominators is $O(B^{\log_X C})$ with an absolute C. There is no restriction on how many shallow demands occur. Thus an exception to a uniform thin-set conclusion needs a genuinely nonquadratic configuration somewhere. The last statement is not a prohibition on isolated ordinary seeds.

## 1. Geometry of the two scales

Use the exact shape reduction of R96-O §§1,2,4. Both primes recur and all denominators are units at them. The odd heads can only be X and Z. A repeated odd head can only be the larger U, through twice the smaller V; then the two fees have product three, with placement determined by the size bounds. Different odd heads are joined by a pure power of two. Every fee is bounded. A last change followed by indefinite repetitions of U is consistent with recurrence of both primes as head factors. We do not infer recurrence of pure passages from support recurrence.

The labels in type II force changes in both directions, since from E the next odd head must be S. A type I can occur only for $R=V$, since S repeats. Thus if both scales have witnesses, at least one is of type II. Its two directions imply the **size and product bounds** below for all possible transitions, even on a different path.

Let $D=2^{\lfloor\log_2 V\rfloor}$, and normalize by D. Then
$$
                    1<V/D<2,\qquad V/D<U/D<4.                              \tag{2}
$$
Indeed the pure head between $V,U$ must be below $2V<4D$ hence at most $2D$, so $U<4D$. Consequently all pure intermediates normalize to $1,2,4$. All pure two-row passages have the same fee product class $7XZ\bmod8$ by the true even-head congruence of R96-O. Since both directions are possible this class, denoted M, is 1 or 3. If $M=3$ one has $U/V<4/3$ and every such product equals three. For $M=1$ the only products are 1 and possibly 9 from U to V. In the latter case both fees are three: if the incoming fee were nine, $9D<2U<8D$; if outgoing were nine, $9V<2(4D)$. Both are impossible. Hence all pure passage fees belong to $\{1,3\}$.

**Beginning of a word.** A demand starts with a specific row. If it involves a pure head as its first label this is not the initial head X, so both neighbors exist. In type II the first odd head S may itself be the initial head. No assertion here relies on a predecessor before the initial cut.

## 2. An exact conic and its tangent

At a deep row the actual first output is congruent to the critical-center output modulo R by completing the square in
$$
                        b'=\frac{b(b+r)}{g x}.                              \tag{3}
$$
All intervening divisions through the input at the next R-contact are units. In type I the input forced at S is $-hS^2/(4A)$ modulo R. At $2R$ its square divided by $g S$ must equal $-lS$. Since $gl=3$, the demand is
$$
                  S^2+\lambda D^2=0\bmod R,\qquad
                         \lambda=48(A/D)^2/h^2 .                          \tag{4}
$$
In type II the input forced at B is $-gB^2/(4S)$ and the same calculation gives
$$
                  S^2+\lambda D^2=0\bmod R,\qquad
                         \lambda=g^2(B/D)^3/(16ht(E/D)).                   \tag{5}
$$
The two coefficients come from fixed finite lists of positive rationals. Denominators in these lists are prime to both large primes. Call them $\alpha$ for scale X, $\beta$ for scale Z, and put $\kappa=\alpha/\beta$.

If both demands exist, $Z^2+\kappa X^2+\alpha D^2$ vanishes modulo **both** X and Z. Thus there is an exact conic
$$
                         Z^2+\kappa X^2+\alpha D^2=2\gamma X Z.              \tag{6}
$$
Here $\gamma>0$ is in a fixed finite set of rational numbers. In fact a fixed common denominator times $2\gamma$ is an integer by coprimality; its size is bounded by (2). In particular
$$
                           2\gamma>Z/X,\qquad \gamma^2>\kappa .            \tag{7}
$$

The X demand has extra information: X is prime, so $W\ge1$ there and the first center output actually matches to precision $X^2$. Use normalized coordinates $x=X/D,\ z=Z/D$. At $x=0$ the conic has $z^2=-\alpha$ and tangent $z'= \gamma$. Here is the exact modular meaning, to be used throughout. Write $s=i\sqrt\alpha$ in $\mathbb C$. Map the ring of fixed rational expressions in s into residues modulo X by sending s to z. At precision $X^2$ one can send s to $z-\gamma x$ since
$$
                  (z-\gamma x)^2+\alpha=(\gamma^2-\kappa)x^2.
$$
Thus use $z=s+\gamma x\bmod X^2$ with $s^2=-\alpha$. Work with a localization containing only the finitely many denominators needed in these expressions, all units for sufficiently large X. A fixed nonzero element of this imaginary quadratic field from a finite list cannot vanish modulo unbounded X: its nonzero rational norm would have to vanish. Consequently any required residue equality at the next X-contact translates into a genuine equality in this field when X is sufficiently large.

In the next two sections use **normalized** pure heads A,B,E, etc., in $\{1,2,4\}$. Denominators are likewise divided by D in the normalized maps (3). The second X-contact always exists and is within four rows of the first. After the first division by the X-contact, precision $X^2$ leaves precision X. The actual input at that second contact must be minus its outgoing raw gap modulo X; hence only fixed field expressions as above are tested.

## 3. Type I at X is impossible

Here $Z>X$. At the first X-contact $2x$ the normalized center orbit has value
$$
                c=\frac{h^2z^3}{16g A^2}-\frac{hzx}{2A}.
$$
This follows by substituting $-h z^2/(4A)$ in the row from z. The next output at z is $c(c+l z)/(2l x)$. Substitute (6) and reduce after division to obtain
$$
                     y=l\gamma s-\frac{12A}{h}.                            \tag{8}
$$
Indeed $(c+l z)/x=-2l\gamma-hs/(2A)$ modulo X. Both real and imaginary parts of (8) are nonzero.

If z immediately repeats through $2x$, the input y must satisfy $y^2=-3s^2$, impossible since its square is nonreal. Otherwise z passes through a pure B to x, say with fees k,n, and x must then go through another pure J, say with outgoing fee m, since x is smaller. The input at B is $y(y+kB)/(k s)$ and its square must be $-nmBJ<0$. Thus $y(y+kB)$ is real. The nonzero imaginary part forces $kB=-2\Re y=24 A/h$. But $h z<2A,\ kB<2z$ in the actual sizes imply $hkB<4A$. This is impossible.

## 4. Type II at X: square roots on a finite list

Continue the type II labels as $E\xrightarrow{v}Z$. The initial critical center at z maps to $-g B^2/(4z)$ at B and then to
$$
                           c=\frac{g^2 B^3}{16h z^2}-\frac{g B x}{4z}
$$
at x. Using (6) and $\alpha=g^2B^3/(16htE)$, the coefficient $(c+tE)/x$ reduces to $K/s$ with $K=2tE\gamma-gB/4$. Therefore the inputs at E and then z reduce respectively to
$$
           -\frac{E K}{s},\qquad
                   y=-\frac{K(EK+v\alpha)}{v\alpha}\in\mathbb Q .           \tag{9}
$$

If the next X-contact is $2x$, necessarily $z>x$ in actual sizes and
$$
                                    y^2=3\alpha.                           \tag{10}
$$
Otherwise write the rest $Z\xrightarrow{k}A\xrightarrow{n}X\xrightarrow{m}J$. The input at A is $y(y+k A)/(k s)$. Its square is real, so J must be pure since $-nm A(2s)$ is nonreal. In this case
$$
                            [y(y+kA)]^2=\alpha k^2 nm A J.                 \tag{11}
$$
Thus every possibility can be enumerated by **rational** square roots. For (11) let L run over the square roots of its right side, then take $y=(-kA\pm\sqrt{k^2 A^2+4L})/2$. For (10) take the two indicated roots directly. With these y use
$$
 K=\frac{-v\alpha\pm\sqrt{v^2\alpha^2-4E v\alpha y}}{2E},\qquad
                         \gamma=(K+g B/4)/(2t E).                         \tag{12}
$$
Skip negative radicands and positive nonsquares at every step.

Here is the complete finite menu calculation for positive $\gamma$. For the smaller and larger actual normalized heads take any of the open subintervals of $(1,4)$ cut by $1,2,4$ and all numbers $fT/2,2T/f$ with $f=1,3$ and $T=1,2,4$. No endpoint can occur for sufficiently large primes by the denominator D of either normalized odd head. Keep pairs of intervals with the smaller below 2 and admitting the required order. Choose both orientations, i.e. z the smaller or z the larger, and both product classes M, imposing $U/V<4/3$ for class 3. Form the set of pure transitions from L to R by
$$
      (T,f,j)\in\{1,2,4\}\times\{1,3\}^2,\quad
                   fT<2L,\quad jR<2T,\quad fj=M\bmod8.                    \tag{13}
$$
All tests in (13) are constant inside each pair of intervals. Independently take $(B,g,h),(A,k,n)$ from $z\to x$ and $(E,t,v),(J,m,\cdot)$ from $x\to z$, or drop the last two-row passage in each direction when using (10). For (10) also require that some ratio in the intervals permits a repeated z, i.e. $z/x\in(1,4/3)\cup(3,4)$. The following are the **distinct** outputs of (9)–(13) with $\gamma>0$ before the inequalities (7). All are in class 1 with all fees one, and none uses (10).
$$
\begin{array}{c|cccc|c}
 \text{actual order}& B&E&A&J&\gamma\\\hline
 z<x&2&1&2&1&1/2\\
 z>x&2&1&2&1&1/2\\
 z>x&4&2&1&2&1/2\\
 z>x&4&2&4&2&1/2
\end{array}
$$
Full exact loops and an independent polynomial check are listed in §6.

By $2\gamma>Z/X$ only the first survives, with $\alpha=1/2$. Since $\kappa<\gamma^2=1/4$, the partner coefficient $\beta$ must be above two. But for a type II at Z the coefficient is at most two. Indeed with its normalized incoming pure label $B'\le2$, one has $g'^2/h'\le3$ in product class 1 and $E'\ge1$, giving $\beta\le3/2$. If $B'=4$ then $g'=h'=1$ by the size inequalities, $x>2$ and $E'>x/2>1$, so $\beta\le2$.

For type I at Z one has $v_2(\beta)\ge4$ by (4). Hence $v_2(\kappa)<0$, whereas
$$
                         \kappa X^2=X Z-Z^2-D^2/2
$$
is integral with X odd. This final contradiction proves the theorem.

## 5. From critical demands to a thin set

Consider only the stated class of survivors in the consequence. For at least one scale R every row of every such survivor has $W<e/2$ at its prime p, by the theorem; here $e=v_p(R)$. Each R-contact has $W=0$, as does a row entering it. All contact gaps contain at most three intervening heads. At most one row per gap has even $W\ge1$ for all sufficiently large p. For a three-head gap, this is exactly the proof of [R97-O Lemma A](../../round97/r97-O/report.md) applied **modulo p**, not requiring the scale R itself to be prime. Explicitly, in the pattern $A,S,B$ the two centers would imply $g S^2=2hAB$ and $h^2B^3+16tv S^2 E=0$ modulo p. A pure E is excluded by positivity after elimination and normalization, and $E=2S$ by $g^3h B^3=2^{13}t^2v^2 A^3$ and dyadic orders. These exclusions use finite lists with coefficients independent of p. With fewer intervening heads there is nothing further to prove.

Pull back from unrestricted output through j contacts, including their outgoing rows and all preceding rows up through the initial one. If the initial head is not an R-contact, the first R-contact occurs within two rows, by the shape in §1. Each group ending at an R-contact gains at least $e/2$ digits at p. Indeed (13) of [R98-O](../../round98/r98-O/report.md) follows directly from the secant identity for (3), at a cost of at most two inverse classes per row. Mark the possible losing row per gap before doing the count. Fees, labels, marks and inverse choices together cost at most $C_1^j$ classes for an absolute $C_1$. Their moduli are at least $R^{j/2}\ge X^{j/4}$ for large X, since $R>X/4$. Taking $j=\lceil4\log_X B\rceil$ for $B>1$ proves the interval bound for this pair; $B=1$ is immediate.

For clarity on the remaining demands: relative to R the possible other configurations are
$$
                    S,B,R,2S,\qquad A,S,B,R,E
$$
starting at the derivative row, with A,B pure and E either pure or $2S$. These produce respectively cubic, sextic or quintic equations after deletion of nonzero factors, not automatically irreducible equations. No assertion here removes those configurations.


## 6. Exact checks and limits

* **python3 -B menu.py** enumerates the exact open cells in §4. The 34 oriented cell/class options with transitions in both directions give 69 positive outputs with repetitions; deduplicating leaves the four rows shown.
* **python3 -B check.py** constructs cells on a separate grid of step $1/6$ (every transition threshold lies on that grid) and tries both orders even when the normalized heads share a cell. It clears denominators in (9)–(11) and tests each primitive polynomial by the rational-root theorem, without the nested square-root algorithm. It finds 68 label configurations, 38 distinct primitive polynomials and the same four positive-root configurations. It additionally computes the critical center forward modulo $p^2$ then reduces after the division at p, comparing (8) in 288 tests and (9) in 3,072 tests. These are synthetic local comparisons, not proposed integer trajectories.

This is a finite calculation with a paper proof, not a kernel-checked certificate. It uses neither an estimate for the distribution of prime pairs nor a moving-prime Subspace Theorem. Excluding a simultaneous quadratic demand does not imply that a single critical row is impossible or that a sparse set of ordinary starts is empty.
