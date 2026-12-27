SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R84-O | Near-doubling without a support bound

**Setting.** On an actual fresh positive odd greedy trajectory write a pair of rows as
$$
 X_i \xrightarrow{g_i} 2m_i \xrightarrow{h_i} X_{i+1},\quad
 u_i=X_i-g_i m_i,\qquad v_i=4m_i-h_i X_{i+1}.
$$
Here X is odd, the arrows show actual cancellation factors, and the **deficits from twice the old numerator** are $2u_i$ and $v_i$. Both are positive and v is odd; no bound on the numerators, their prime support or the lengths of the two-adic divisions is imposed. We give two restrictions. The first tolerates arbitrarily large square fees prime to three. The second applies in particular to every unit-fee run with deficits at most 16.

## 1. A charged phase every four pairs, with one exception

Fix any positive d prime to six dividing every $u_i,v_i$ in the segment. Assume all fees are squares prime to three. Write $U_i=u_i/d,\ V_i=v_i/d$, and define x, b modulo 12 by dividing the actual odd head X and its denominator by d. In residue calculations the even head is also scaled by $d^{-1}$. Put $\chi=(3/d)$ in Jacobi notation.

Call an interior i a test phase if $x_i=1\bmod4$ and
$$
                          S_i=(U_i/X_i)=-1.
$$
These phases occur exactly once per four pairs. At **every such phase except at most one**, subject to having all indicated rows in the segment, at least one of the following is necessary:

* One of $V_{i-1},V_{i+1}$ is not three times a square.
* Among $U_i,V_i,U_{i+1}$ there is a nonsquare congruent to $\chi\bmod3$.

In particular for d=1 a segment on which all $u_i,v_i$ are square multiples of elements of $\{1,2,3,5,6,30\}$ has bounded length. The square multipliers can be completely unrelated and arbitrarily large. In this alphabet every v in class 3 modulo four is three times a square, and every value 1 modulo three is a square. Two test phases with both neighbors inside suffice for the contradiction.

**Wheel calculation.** The square-fee form of [R82-O, §1](../../round82/r82-O/report.md) gives $-X_iX_{i+1}$ a unit square modulo $4m_i$ and $-m_{i-1}m_i$ a unit square at all odd prime divisors of $X_i$. Consequently
$$
 (v_{i-1}/X_i)=(u_i/X_i),\qquad
 (u_i/X_i)(v_i/X_{i+1})=(-1/X_i).
$$
For the second relation, the two factors on the left are $(-m_i/X_i)$ and $(m_i/X_{i+1})$. By reciprocity $(m_i/(X_iX_{i+1}))=1$: the sign of the odd part cancels because $X_iX_{i+1}=-1\bmod4$ and the negative product is a square at that odd part; any factor two contributes one since then the product is $-1\bmod8$. The square conditions follow from the odd digit identity in R82 even if an incoming fee shares a prime with the new head.

Now $d$ is coprime to all these X by the adjacent coprimality and the formulas for $u_i,v_i$. Modulo d, $g_i h_i X_{i+1}\equiv4X_i$, and the two fees are units there since $X_i$ is. Hence $(d/X_i)(d/X_{i+1})=(-1/d)$ by reciprocity. Division by d in the Jacobi numerators gives
$$
    S_i=(V_{i-1}/X_i),\qquad
    S_{i+1}=(-1/x_i)S_i,\qquad x_{i+1}=-x_i\bmod4.
$$
For the last equality use square fees and the dyadic sign. This is the period-four rule on odd cuts. Here and below residue representatives in Jacobi signs modulo four are taken positive.

**What an unpaid test phase forces.** Suppose neither alternative holds. At the two outer positions $V_{i-1}$ and $V_{i+1}$ are three times squares, so $S_i=-1$ and $S_{i+2}=1$ give
$$
 x_i=-\chi,\qquad x_{i+2}=\chi\pmod3
$$
by quadratic reciprocity, since both scaled heads are 1 modulo four. For the terminal sign one only needs $(V_{i+1}/X_{i+2})$, even at the last cut. All three $U_i,V_i,U_{i+1}$ have Jacobi sign $-1$ against $X_i,X_{i+1},X_{i+1}$ respectively, so all are nonsquares.

Work now solely modulo three and multiply **all** scaled variables, including denominators and deficits, by $\chi$. This preserves the row law: fees are 1 modulo three and both head and denominator coordinates scale together. Denote the three odd heads by $-1,z,1$. The outer even heads (before $-1$, before 1) are respectively 1 and $-1$ by the vanishing outer V's. The three normalized inner deficits are all 0 or $-1$. Since $U_{i+1}=z-1$ in these coordinates, $z\ne-1$.

At a unit head a scaled denominator t becomes $t(t+y)/x$ where y is the next scaled head. If $z=0$, the preceding even head is a unit. That head is $2(-1-U_i)$, hence necessarily 1. But the passage $1,-1,1$ forces the denominator into zero modulo three in two steps, impossible at the next 3-head z since there is no fee divisible by three. Indeed the first map has image $\{0,-1\}$ and the second kills both elements.

Thus $z=1$. The scaled odd recurrence gives $1=-1-U_i-V_i\bmod3$, forcing both inner deficits $U_i=V_i=-1$. The even head just before z is therefore zero modulo three. The three successive heads $z,-1,1$ now force the denominator into zero modulo three by the same two maps. The denominator remains a multiple of three throughout the remaining segment, since each fee is a 3-unit. No later test phase can go unpaid: it would need another 3-head. This proves the claim.

## 2. A small deficit alphabet, with arbitrary square multipliers

**Theorem (paper plus finite check).** There is an absolute bound on the length of a unit-fee segment with $2a_j-a_{j+1}\le16$ on every row. More generally put
$$
            M=8\cdot3\cdot5\cdot7\cdot11\cdot13,\qquad L=16\cdot17M.
$$
Take any **fixed odd positive d** that is a unit modulo L. The length bound is uniform even with the following relaxation:

* All fees are squares and coprime to L.
* With $G_j$ the product of the earlier fees in this segment, the actual positive deficits are
$$
        2a_j-g_j a_{j+1}=d\,c_j w_j^2,\qquad
        1\le c_j\le16,\qquad G_j w_j^2=1\bmod L.
$$
Here the fee on a single row is denoted by $g_j$ regardless of parity. The original bounded-deficit case is $d=w_j=G_j=1$. In this wider statement the deficits and multipliers need not be bounded. All restrictions are local to the segment. In particular, an infinite unit-fee tail has infinitely many deficits at least 17.

**Normalization.** Multiply each current head and denominator by $G_j/d$ in the residue rings modulo L. If $a,b$ are the normalized residues, with successor $a',b'$, then the actual odd digit n satisfies
$$
        an=b+a',\qquad b'=bn,\qquad a'=2a-c_j\pmod L .
$$
The assertions follow by scaling the original integer equations, not by assuming unit cancellation in the rational input. At each p dividing L, the two residues of a reduced fraction cannot both vanish. Likewise the normalized heads inherit adjacent coprimality locally. In the exact Jacobi tests against odd heads an extra factor $w_j^2$ can be removed: the actual corresponding half-deficit $u_j$ or deficit $v_j$ is coprime to the adjacent odd head being tested. For $u_j$ use its own starting odd head, and for $v_j$ use the landing odd head. Thus d is also a unit there.

Write x for the scaled odd head modulo M and a for the preceding odd core $c_{j-1}$. On the current two rows denote the cores by $2u$ and v, and put $m=x-u,\ z=4m-v\bmod M$. Multiplication by the square $G_j$ changes none of the signs in §1. More explicitly, for a core t the Jacobi symbol $(t/X)$ at the actual odd head is a multiplicative character of X modulo M by reciprocity, since all prime factors of t divide M. It equals $(t/d)(t/x)$, as $G_j$ is a square unit. Write $\tau(t)=(t/d)$. All its possible restrictions to the core alphabet are covered by the 64 assignments of signs to $2,3,5,7,11,13$, extended multiplicatively. The normalized odd-head rule is therefore
$$
 \tau(a)(a/x)=\tau(u)(u/x)\in\{\pm1\},\qquad
 \tau(v)(v/z)=(-1/x)\tau(a)(a/x).
$$
As in §1, $a=-x\bmod4$. Require also $xv=1\bmod\gcd(8,4m)$, and that $au$ and $uv$ be unit squares at each odd prime dividing M and dividing x and m, respectively. These tests follow either from (1) of R83-O at the actual centers using square fees, or directly from the three adjacent normalized head equations: a normalized deficit is its core modulo L, with odd-to-even core $2u$. A vanishing m residue in these expressions imposes all the visible prime and dyadic tests.

**Graph check.** Use vertices $(x,a)$ and arcs to $(z,v)$ with $1\le u\le8$ and $v\in\{1,3,\ldots,15\}$. It is enough to retain arcs internal to cyclic strongly connected components. For each $p=3,5,7,11,13$ in turn lift by one denominator residue b modulo p. Keep only transitions
$$
 x n=b+2m,\quad t=bn,\quad 2m n'=t+z,\quad b'=tn'\pmod p
$$
with all three fractions locally reduced. Find cyclic components of each lifted graph and project their arc sets back to the original labels. One can discard contained projections and repeat. Every infinite admissible path has a suffix in a surviving component at each stage. All these are necessary conditions; no local sufficiency is assumed.

Next lift by x modulo 17 with $z=4(x-u)-v$, imposing the two corresponding odd-prime square tests whenever 17 divides x or $x-u$. Finally lift by x modulo 128 extending the known class modulo eight, also tracking the odd denominator modulo 128 and requiring both digit equations with odd digits. The final test is not just the mod-eight turn test.

[carrier.cpp](carrier.cpp) performs these projections, enumerating the digit pairs directly at the five denominator primes and at 128. Repeating the odd prime pass twice leaves 59 of 64 assignments. Only 11 survive the modulus-17 lift and their projections consist of 15 directed cycles. None survives modulo 128. A uniform finite-length bound follows: for any fixed sign assignment, a joint vertex consists of the current x and odd denominator modulo L, and previous v. There are at most $8L^2$ such vertices. A repeated interior vertex would enable an infinite walk satisfying all these finite tests, hence surviving the sequence of projections; no actual lift of the repeated walk to integers is needed. It is therefore enough to have $8L^2+1$ interior pair positions for a contradiction. This very coarse bound is not a claimed cutoff for general trajectories.

### Two cross-checks

For $d=1$ there is a short explanation of the modulus-17 stage. [wave.py](wave.py) independently uses the Jacobi symbol at the odd part of $x-u$ rather than the wheel transfer. This is determined from the residue modulo M: when $8\mid x-u$, the odd product $uv$ is 1 modulo eight and the two-part can be dropped by reciprocity; for exact order two, $uv=1\bmod4$ so only odd divisor residues of the stripped value matter; at order one the residue modulo four remains visible. When $x-u$ is odd its full residue modulo M suffices. The script propagates denominator residues by division or all lifts rather than digit enumeration. The two stable graphs have 5 vertices / 6 arcs and 15 / 18. Both impose the same label cycle
$$
  (u,v)=(4,15),\ (5,5),\ (2,3),\ \{(2,9),(4,1)\}.
$$
The last two choices give identical $4u+v=17$, so the four-pair return is $x\mapsto256x-2445$. Modulo 17 it is translation by a nonzero amount. At the $(2,3)$ phase $x-u$ therefore vanishes at some return, requiring 6 to be a square modulo 17, impossible.

For the eleven surviving sign assignments, [last.py](last.py) reduces the cycle labels to four primitive words, computes their **rational periodic centers** and checks the denominator by backward elimination. Indeed for a length-k list with total shift C, the affine return $x\mapsto4^k x-C$ has fixed point $C/(4^k-1)$. Modulo a fixed power of two all iterates coalesce with that point after sufficiently many repetitions. Thus a terminal cycle can be checked at this exact dyadic center. The primitive four-pair word $(3,7),(5,9),(4,3),(6,5)$ has centered heads $7,8,9,8,7,6,9,6$ and appears on eight projected cycles. Modulo 64 it still passes; modulo 128 no walk remains. The other seven cycles first fail at 16 (six cycles) or 32 (one).

Run [full_check.sh](full_check.sh) locally with C++17 and Python 3.9+ with assertions. It regenerates the complete graph ledger and performs both checks.

**Scope.** Neither result assumes a fixed bound on the prime divisors of the actual heads. Neither proves that an unbounded escape must have these restricted deficits. General fee patterns, varying square classes, and all possible isolated integer survivors remain open.

