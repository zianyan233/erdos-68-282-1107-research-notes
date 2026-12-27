SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R98-O | Two consecutive large-order hits remove every fixed partner exception

Fix **any** odd prime q, possibly 3. Let X be another odd prime. For an interval I of B consecutive integers, write $N_{X,q}(I)$ for the number of odd reduced denominators $b>3X$ in I for which the original odd greedy trajectory from $X/b$ stays above head one forever and the union of the odd prime factors of its heads is contained in $\{X,q\}$. No fee, height, or periodicity condition is imposed.

**Theorem (paper, using the p-adic Subspace Theorem stated below).** There is an absolute constant C such that for every fixed q and all sufficiently large $X=X(q)$ in the sense $X\ge X_0(q)$,
$$
                         N_{X,q}(I)\ll B^{\log_X C}.                        \tag{1}
$$
In particular the upper Banach density is **zero** for every such X. This includes the exceptional pairs in [R96-O](../../round96/r96-O/report.md) and [R97-O](../../round97/r97-O/report.md) when q is fixed. The threshold is ineffective and is **not uniform in q**.

The key point is a dichotomy at fixed q. Either there is no critical residue at X, or every q-adic gap loses at most about half the large precision it gains. The proof uses two consecutive high-order q contacts. One contact alone gives an approximation at exactly the wrong threshold. The second gives a new algebraic coefficient in a three-variable approximation with a strict exponent gain. If the resulting rational relation holds, the first obstruction forces its signs and a critical residue at X becomes impossible.

## 1. Structure and two bounded return times

Reuse (2)–(6) and the color convention from [R97-O](../../round97/r97-O/report.md). Write
$$
 r_i=g_i x_{i+1},\quad b_i(b_i+r_i)=g_i x_i b_{i+1},\quad
 g_i=\gcd(r_i,b_i^2),\quad b_i+r_i=0\bmod x_i,\quad 0<r_i<2x_i.               \tag{2}
$$
These are the true reduced rows. Both odd primes recur and $X/576<x_i<576X$, $g_i<2\cdot576^2$. For sufficiently large X every head has exactly one of three colors:
* P, a multiple $jX$, $1\le j<576$;
* D, a power of two;
* Q, a power of q or twice such a power.

A nonpure even P has the form $2^u X$, $u\ge1$, and both neighbors are odd Q's. An even Q is twice a q-power with neighbors X. An odd P is $q^j X$ for some $j\ge0$, using $j$ here as an exponent.

Both P and Q occur with **absolutely bounded gaps**. Between P contacts the odd heads are q-powers and between Q contacts they are of the form $q^j X$. In either list successive odd heads must be separated by a pure power of two; a nonpure even would either be the missing color or violate coprimality. Across a pure power the exponent must strictly decrease. Indeed the ratio is below four, and an equality or increase would require the even head to be 2 by the mod-eight and size test of R96-O §1 (the common odd factor X contributes a square). This is excluded by (4) of R97-O. There are only absolutely boundedly many exponents in the size interval, also for the beginning before the first Q. For definiteness 40 rows is enough for each waiting time, since $3^{13}>576^2$. All denominators are X-units by recurrence and the fee bound.

Set
$$
             D=2^{\lfloor\log_2 X\rfloor},\qquad
             Q=q^a,\quad a=\lfloor\log_q X\rfloor,\qquad
             z=X/D,\quad \tau=Q/D.                                        \tag{3}
$$
D and Q without indices also denote reference sizes, not necessarily actual heads. Each head normalized by D, denoted $H_i=x_i/D$, is a constant, a multiple of z, or a multiple of $\tau$, according to its color D, P or Q. All coefficients are positive rationals from a **fixed finite list** for fixed q; its entries can be q-dependent. The number of choices per row, including the fee, has an absolute bound. All Q contacts have order $a+O(1)$ at q. The adjacent heads of any Q contact are not Q.

## 2. The only high derivative positions at q

Write $W_i=v_q(2b_i+r_i)$. For a row with $q\mid x_i$ one has $W_i=0$ by reducedness and (2). If $q\mid x_{i+1}$ then $v_q(g_i)=2v_q(b_i)$ by the exact gcd and $W_i=v_q(g_i)/2=O(1)$.

So a row with large W must be a pure power followed by X, or X followed by a pure power. Indeed odd mixed P's have q as a factor, and even P's are flanked by Q's. After an odd X and a pure head, the next odd head must be Q by strict decrease on P lists. Consequently the only possible stretches from a high-W row through the next Q and its following head are
$$
 \begin{array}{c|l}
 I   & A,\ X,\ [Q],\ X \\
 II  & X,\ B,\ [Q],\ E \\
 III & A,\ X,\ B,\ [Q],\ E .
 \end{array}                                                             \tag{4}
$$
Here A,B are pure powers, the brackets indicate a Q contact (even in I and odd in II, III), and E is pure or $2^u X$, $u\ge1$. All fees are allowed. In particular there are at most two possible positions per gap, and if both exist they are the initial positions of III and its suffix II.

### 2.1. There are not two large losses in a gap

For fixed q there exists a constant $K_q$ such that on any gap, including the initial one, at most one W exceeds $K_q$. Suppose instead that both of the indicated orders in III tend to infinity along a sequence. For any bounded X this is already impossible by the exact relation at the two critical centers: with fees g,h on the first two rows their simultaneous approximation requires
$$
                              gX^2=2hAB
$$
to unbounded q-precision, whereas the two sides have opposite parity. Thus we can pass to $X\to\infty$, fix all normalized labels, and take a subsequence on which z converges to a q-adic unit, since $q\ne X$. To obtain the limiting equations below, divide all heads and denominators by D, take $\tau\to0$ at q, and replace z by that limit. All divisions before the first Q cost boundedly many q-digits. The two critical centers force, with fees $g,h,t,v$ in order,
$$
                    gX^2=2hAB,\qquad h^2 B^3+16tv X^2 E=0.                 \tag{5}
$$
These are homogeneous notations for the normalized equations at the limit. The first follows by propagating the first center to the second. For the second, the center at X maps to $-hB^2/(4X)$ at B, which squares and divides by $tB$ to give the forced input $-vE$ at the Q contact.

When E is pure, elimination in (5) would give $gh B^2+32tv A E=0$, impossible by positivity. For $E=2^u X$, squaring after substitution gives
$$
                         g^3h B^3=2^{11+2u}t^2v^2 A^3.
$$
But $B/A<4$ by $gX<2A,\ hB<2X$, and the two sides cannot agree in dyadic order. These are contradictions between fixed rational coefficients, although the intermediate z is q-adic.


### 2.2. Simple nonzero roots of the first demand

Start the normalized orbit at the critical center $-g_i H_{i+1}/2$ of the first row of (4), and apply (2) forward to the indicated Q contact k, but do **not** divide by that head yet. Let
$$
              \Phi(z,\tau)=\widehat b_k/D+g_k H_{k+1},
$$
where $\widehat b_k/D$ denotes the propagated normalized denominator. This is polynomial in $\tau$ and Laurent polynomial in z. At $\tau=0$ its nonzero roots are given by the following homogeneous equations with all heads normalized by D, X replaced by z. Deleted factors are nonzero constant multiples of powers of z. Fees are $g,h,t$ or $g,h,t,v$ in order.
$$
 \begin{array}{c|l}
 I   &g^2X^2+16ht A^2\\
 II  &g^2B^3+16ht X^2 E\\
 III &g^2 X^2(gX^2-4hAB)^2+256h^2tv A^4 B E .
 \end{array}                                                             \tag{6}
$$
For instance in III the first two center outputs are $-gX^2/(4A)$ and $gX(gX^2-4hAB)/(16hA^2)$, before the final square and division by $tB$. In I the factor X has been divided out.

Every nonzero root in (6) is simple and no root is positive real. The latter is immediate. Simplicity is clear in I and II. In III, write $c=4hAB$. For pure E the variable part is a square of $X(gX^2-c)$; all derivative roots are real and the full polynomial is positive there. For $E=2^u X$, first strip X. The derivative of $X(gX^2-c)^2$ is $(gX^2-c)(5gX^2-c)$. A multiple root could only satisfy $5gX^2=c$ and
$$
                         g^2 X B=-25\cdot 2^u tv A^2.
$$
Squaring and substituting would give
$$
                         4g^3 h B^3=5^5 2^{2u}t^2v^2 A^3 .
$$
Taking dyadic orders yields $3\log_2(B/A)=2u-2\ge0$, hence $B\ge A$. The raw inequalities give $gh<4A/B\le4$, in contradiction to $g^3h=5^5 t^2 v^2$ after removal of the dyadic powers.

## 3. A second Q contact supplies a strict exponent gain

Fix $0<\epsilon<1/2$. Consider any sequence with fixed q and $X\to\infty$ of actual surviving paths with some row i satisfying
$$
                              W_i\ge(1/2+\epsilon)a .                      \tag{7}
$$
The row may be arbitrarily far from the start. Pass to fixed normalized labels through the second later Q contact l and its outgoing row; denote the first contact by k. This uses only a fixed length by §1. Throughout the argument $O(1)$ losses of valuation are independent of X on the subsequence. Use $O_q[m]$ to denote a quantity of valuation at least $m-O(1)$, including in a fixed algebraic extension of $\mathbb Q_q$. Write $y_j=b_j/D$ and $R_j=g_j H_{j+1}$. The normalized row map is
$$
                   f_j(y;z,\tau)=y(y+R_j)/(g_j H_j).
$$

**First demand.** Completing the square, the first actual output differs from that of the critical center by $(2y_i+R_i)^2/(4g_i H_i)$. Thus the difference has valuation at least $(1+2\epsilon)a-O(1)$. The same holds up to the input at k by the finite number of bounded-cost divisions: all non-Q heads have bounded order at q. Therefore
$$
 y_k+R_k=\Phi(z,\tau)+O_q[(1+2\epsilon)a],\qquad
                     \Phi(z,0)=O_q[a].                                    \tag{8}
$$
The latter uses $y_k+R_k=0\bmod q^{a-O(1)}$ and $v_q(\tau)=a$.

Along a further subsequence $z\to\beta$ at q with $\beta$ a unit, so $\Phi(\beta,0)=0$. By (6) the root is algebraic and simple. Factoring out the simple root in a neighborhood gives $v_q(z-\beta)\ge a-O(1)$. In particular
$$
                              u=(z-\beta)/\tau
$$
is bounded q-adically.

**Second demand.** Write partial derivatives of $\Phi$ at $(\beta,0)$ with subscripts. Taylor expansion on this fixed unit neighborhood gives
$$
 \Phi(z,\tau)/\tau=\Phi_z u+\Phi_\tau+O_q[a],\qquad \Phi_z\ne0.
$$
With $H_k=c_k\tau$ and $c_k$ fixed, (8) yields
$$
              y_{k+1}=-\frac{H_{k+1}(\beta,0)}{c_k}
                                (\Phi_z u+\Phi_\tau)+O_q[2\epsilon a].      \tag{9}
$$
Indeed $y_k=-g_kH_{k+1}(\beta,0)+O_q[a]$. The affine coefficient of u in (9) is nonzero because the next head is non-Q and $\beta\ne0$.

Starting with just this affine expression, apply each map $f_j$ for $k+1\le j<l$ at the fixed coefficients $(\beta,0)$, and add $R_l(\beta,0)$. This gives a **nonconstant polynomial** $G(u)$ with algebraic coefficients: each non-Q row used is quadratic with nonzero leading coefficient. Its value is $O_q[2\epsilon a]$, since replacing coefficients by their limiting values costs errors $O_q[a]$, all intervening divisions are bounded-cost, and $y_l+R_l=O_q[a]$. In particular this remains true when the raw gap entering l becomes zero in the limiting map; that map is then a nonconstant square.

Factor G over the algebraic closure. With $d=\deg G$ some root $\gamma$ satisfies $v_q(u-\gamma)\ge (2\epsilon/d)a-O(1)$; take it fixed by passing to a subsequence. Thus for a fixed $\delta>0$,
$$
                 v_q(X-\beta D-\gamma Q)\ge(1+\delta)a-O(1).               \tag{10}
$$
Here the coefficient of Q is precisely the first normalized displacement after the simple root. A one-contact argument would not have gained the $\delta$.

## 4. A forced sign contradiction between the two primes

**External theorem used.** As in [R13-O, external inputs](../../round13/r13-O/report.md), [R14-O](../../round14/r14-O/report.md) and [R90-O §1](../../round90/r90-O/report.md), use the p-adic Subspace Theorem (Schlickewei; [Bilu, Astérisque 317, Theorem 2.3](https://www.numdam.org/item/AST_2008__317__1_0.pdf#page=5)). Specifically, in dimension three, for the fixed places $\infty,2,q$, let each place have three independent linear forms with algebraic coefficients, with normalized absolute values $|p|_p=p^{-1}$ extended to the algebraic closure. Nonzero integer vectors for which the product of the nine absolute values is below their sup norm to a fixed negative power lie in finitely many proper rational linear subspaces. This is the algebraic-coefficient form as in R13-O and R14-O, **not** restricted to rational coefficients. The theorem is a named external input, not reverified here. No moving-place form is used.

Use $(X,D,Q)$, all coordinate forms except for replacing the first one at q by $X-\beta D-\gamma Q$. The determinants are one. The product is at most
$$
                    XDQ\cdot D^{-1}\cdot Q^{-1}\,q^{-(1+\delta)a+O(1)}
                         \ll_q X^{-\delta}                                 \tag{11}
$$
by (3), (10). Apply the theorem with exponent $\delta/2$. A further subsequence lies on a fixed rational plane. The relation must involve X, since $D/Q$ cannot be constant for unbounded X by unique factorization. Write
$$
                              X=\beta_0 D+\gamma_0 Q
$$
with rational coefficients. Passing to the q-adic limits of z and u gives $\beta_0=\beta,\ \gamma_0=\gamma$. In particular $\beta$ is rational, **negative** by (6) and nonvanishing, and $\gamma$ is rational and **positive** by the exact relation and the positivity of the three ordinary coordinates. This argument takes signs only after proving rationality.

Now suppose there is any X-critical row, i.e. $X\mid 2b_i+r_i$, anywhere on such a surviving path for this pair. It can even be a different path from the one giving (7). Such a row neither has color P nor immediately precedes P, by X-unit denominators and (2). Propagate the center $-r_i/2$ to the next P input at j. Modulo X this forces a zero of a fixed Laurent polynomial
$$
                               L(Q/D)=0\bmod X .                            \tag{12}
$$
To see this directly, divide by D throughout. At every non-P row use the normalized map in §3 with its head either a positive constant or a positive multiple of $Q/D$. The raw gap into P is zero modulo X, making the final map a square divided by a positive coefficient. Add the normalized raw gap leaving P, again a positive constant or a positive multiple of $Q/D$. All divisions are by X-units. In particular L is **strictly positive at every positive real argument**. There is a finite menu of L by §1.

But $Q/D=-\beta/\gamma\bmod X$ from the exact relation, and $-\beta/\gamma$ is a fixed **positive** rational. The nonzero rational $L(-\beta/\gamma)$ from a fixed finite list cannot vanish modulo unbounded primes X. This contradiction proves the dichotomy:

> For any fixed q and $\epsilon>0$ as above, for all sufficiently large X, either every survivor using the pair has no X-critical row, or every such survivor has $W_i<(1/2+\epsilon)a$ at every row.

The proof used a subsequence only to exclude unbounded counterexamples to this uniform assertion in X for each fixed q.


## 5. Counting ordinary starts

Use the two-ball argument of [R97-O §2](../../round97/r97-O/report.md), repeated here at an odd place p. In the inverse of a target residue class of depth d under one row, fix a possible input c of a surviving path. Any other such input b satisfies
$$
           v_p(b-c)+v_p(b+c+r_i)\ge d+v_p(g_i x_i).
$$
At least one order is at most $v_p(2c+r_i)$. Therefore two input classes suffice at depth
$$
                   \max(0,d+v_p(g_i x_i)-v_p(2c+r_i)).                     \tag{13}
$$
For the q application mark the possible single row from §2.1 in each gap before doing the count. This costs only an absolute factor per gap and makes all derivative bounds uniform on a marked list.

Take $\epsilon=1/8$. In the first case of the dichotomy, choose $p=X$ and end a prefix at the j-th P row, including its outgoing label. Inverting from unrestricted output gains at least j digits at X by (13). In the other case choose $p=q$ and end at the j-th Q row. Group each Q row with all preceding rows since the previous Q, or since the start. Each group gains at least
$$
                      a-O(1)-(5/8)a-40K_q\ge a/4
$$
digits at q for sufficiently large X, by (13) and §2.1. Rounding negative intermediate depths up to zero can only help. Thus in either case the j groups give a modulus at least $X^{j/8}$, since $q^a>X/q\ge\sqrt X$ for sufficiently large X at fixed q.

There are at most $C_1^j$ resulting initial classes for an **absolute** $C_1$: each group has bounded length, an absolutely bounded number of choices per head, fee and mark, and at most two inverse choices per row. Take $j=\lceil 8\log_X B\rceil$ for $B>1$. Each class contains at most one input from I. This proves (1) with $C=C_1^8$. The bound is on ordinary denominators, not just a single prime's Haar measure.


## 6. Checks and remaining scope

Run **python3 -B check.py** here. Direct rational iteration of the three center demands checks 258,048 identities. Polynomial Euclidean gcd checks 2,484 type-III simple-root cases. Independent q-adic calculations use the normalized label list $X,1,Q,2X,Q,1$ with fees $1,1,1,3,1$, in 96 lifts at $q=11,23,47,59$ through $a=13$. They reconstruct the two successive demanded residues from the first correction coefficient; these are local tests only.

An actual ordinary example is
$$
             29/3396709:\quad 29,32,19,16,29,16,19,32
$$
with seven unit-fee rows. The first derivative has 19-order one, so the first center gives both contacts in this finite test. With $D=16$, the first demand is $2\beta^2+1=0$ with $\beta=212\bmod361$. The correction u is $13\bmod19$, one of the two roots 11,13 of the second demand modulo 19. The script uses ordinary unreduced integer digit and gcd calculations to verify the heads independently. No survival is claimed.

No calculation replaces the external theorem in §4. For a finite list of fixed partners (including $3,5,7,11,13$) the theorem holds simultaneously by taking the largest threshold. It **cannot** be applied directly when a different q is chosen at every X. In particular a remaining large-X exception to a power-saving interval bound on the two-prime class would need an unbounded partner and the exceptional relation in R96-O. The argument does not exclude isolated ordinary seeds, unbounded head support, or prove the original conjecture.
