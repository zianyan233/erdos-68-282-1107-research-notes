SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R100-O | Two rigidity rules for repeated contacts, with both primes moving

Continue on the original odd greedy map from a fresh prime head X. A survivor here means an ordinary reduced odd denominator $b>3X$ giving a path staying above head one with all odd head primes among X and q. Both primes are sufficiently large and may vary. Use [R96-O §2](../../round96/r96-O/report.md) and [R99-O §1](../../round99/r99-O/report.md): the scales are X and $Z=q^a$, the latter unique in $(X/4,4X)$ for the pair. Write
$$
            U=\max(X,Z),\quad V=\min(X,Z),\quad
                       D=2^m,\quad D<V<2D.
$$
A nonpure even head is always $2V$ and has two U neighbors. Call $U,2V,U$ a repetition. A pure passage is $U,B,V$ or $V,B,U$ through a power of two B; its price is the product of its incident fees.

For an odd scale R, let p be its prime and $e=v_p(R)$. On a row $x\xrightarrow{g}y$ with denominator b put $W_p=v_p(2b+g y)$. A row is **deep** at R if $2W_p\ge e$, and **full** if $W_p\ge e$. These definitions agree for a prime scale. The same derivative notation $W_2$ is used at two.

## Results

1. If a pair admits **any** survivor with a full V row in the position marked by the star in
$$
                  V,\quad A^\star,\quad U,\quad 2V,\quad U,\quad 2V,\quad U, \tag{1}
$$
where A is pure, then **no** survivor of the pair has a deep U row. This covers any number of repetitions from two onward and any subsequent behavior. In particular it excludes opposite cubic, quintic and sextic demands, not just quadratic ones.

2. If a pair admits **any** survivor with
$$
                          U^\star,\quad 2V,\quad U,\quad B,\quad V          \tag{2}
$$
where B is pure, the price through B is 3 or 9, and $W_2\ge m/2$ at the marked row, then **no survivor has a critical residue** ($W_p\ge1$) at either odd scale.

3. In either of the above cases the number of all two-prime survivors of the pair in an interval of N consecutive integers is $O(N^{\log_X C})$ with absolute C. The same count applies, without either premise, to the subclass in which **every nonpure head is followed immediately by a pure passage of price 3 or 9** (that is, its next three heads are $U,B,V$ of that price). In particular this gives an unrestricted count for the pair if $7UV=3\bmod8$ and the prime dividing U is 2 modulo three.

One can also replace the last subclass by the following disjunction: whenever a nonpure head occurs it is immediately followed by a passage as above, **or**, for at least one pair of consecutive repetitions entered from V, the starred row of (1) is full at V. This follows by union, not by requiring individual rows to make different choices of the disjunction.

All counts refer to ordinary inputs and are uniform over the location of the interval. None proves the set empty.

## 1. A rational-root obstruction for the larger scale

Suppose a passage from V to U occurs, as it does in (1). Then $U<4D$, since the intermediate power of two is below $2V<4D$. Any pure intermediate belongs to $\{D,2D,4D\}$ and one on a passage from V to U is at most $2D$. All pure-passage fees are in $\{1,3\}$, even if a given path has no reverse passage. In fact the passage from the smaller to the larger scale forces price class 1 or 3 modulo eight. Class 3 forces $U/V<4/3$ and prices three. In class 1 the extra price nine on the reverse must have both fees three by the strict sizes. The placement of the two fees on a repetition is unique: $g,h=1,3$ for $1<U/V<4/3$ and $3,1$ for $3<U/V<4$.

For a deep U row, let $s=V/D$. Write the pure labels in units of D just in this section. We claim that
$$
                        F(s)=0\bmod U                                    \tag{3}
$$
for a polynomial in a fixed finite list with **no rational roots**. Only the next U-contact is needed here. This cannot be the row itself or the immediately following row, by the unit denominators and exact raw gaps; no even head is a multiple of U. The intervening heads must either end in $V,B$ or be a single nonpure head (which leaves no deep row). Thus there are only these two patterns with the marked row first:
$$
 \begin{array}{ll}
 V\xrightarrow{k}B\xrightarrow{n}U\xrightarrow{t}E
  &: F(s)= k^2 B^3+16nt\,s^2 E,\\
 C\xrightarrow{f}V\xrightarrow{k}B\xrightarrow{n}U\xrightarrow{t}E
  &: F(s)= f^2 s^2(f s^2-4k C B)^2+256 k^2nt C^4 B E.
 \end{array}                                                             \tag{4}
$$
Here $E$ is pure or $2s$. These demands follow by starting at the exact critical center and using the two or three rows to the next U as in [R98-O (6)](../../round98/r98-O/report.md). A deep initial row gives precision U after the first row by the completed square, which is preserved until the input at U. The initial head may itself be V.

For pure E both polynomials are strictly positive on the whole real line. With $E=2s$, the first polynomial cannot have a rational root: it would require $3v_2(s)=3v_2(B)-5$. In the second delete the factor s, a unit. At any rational root $s=-r$ one must have $r>0$ and
$$
                     f^2 r(f r^2-4k C B)^2=512 k^2nt C^4 B .               \tag{5}
$$
This is a tiny rational-root test even without the product-class restrictions. For $C=1,2,4$, $B=1,2$, $f,k,n,t=1,3$ independently, take each positive divisor of the right side as numerator and each positive divisor of $f^4$ as denominator. No equality occurs (see §5). An independent modular certificate takes the first prime in $5,7,11,13,29$ at which (5) has no solution. Respectively 24,31,20,18,3 polynomials are excluded, all 96 of them. No prime on this list divides the possible denominators.

Bounds here hold across different paths of the pair since X and q determine the same scales.

## 2. Full entrance to two repetitions

Restore the actual label sizes. In (1) denote the fee $A\to U$ by f and the two repetition fees by g,h in order, $gh=3$. Let $p$ be the prime of V. All denominators are p-units, all fees p-units, and the actual recurrence at each row is
$$
                b'=b(b+g y)/(g x),\qquad b+g y=0\bmod x .                 \tag{6}
$$
Fullness at A means that the true first output agrees modulo $V^2$ with that from the critical center $-fU/2$. At U this output is $-f U^2/(4A)$. The next input, at $2V$, therefore satisfies
$$
                 c=\frac{f^2 U^3}{16g A^2}-\frac{f U V}{2 A}
                                        \pmod {V^2}.
$$
The required $c+hU=0\bmod V$ gives
$$
               U^2+48 A^2/f^2=0\bmod V,\qquad
                        L=(U^2+48 A^2/f^2)/V .                             \tag{7}
$$
The denominator of L divides $f^2$ in lowest terms. At the next U the input becomes
$$
   y=\frac{c(c+hU)}{2hV}
     =-\frac{U}{2}\left(\frac{f^2 U L}{16g A^2}-\frac{fU}{2A}\right)
     =h L/2-12A/f\bmod V.                                                   \tag{8}
$$
This is where the extra precision in the full hypothesis is used. The next repetition requires $y^2=-3U^2=144 A^2/f^2\bmod V$. As V is a power of one large odd prime, the two square roots are $\pm12A/f$. Consequently
$$
                        L=0\quad\text{or}\quad 48A/(fh)\pmod V.
$$
In either case, after normalizing by D we get an **exact** conic
$$
                  U^2+\alpha D^2=d D V+K V^2,\qquad
           \alpha=48(A/D)^2/f^2,\qquad d\in\{0,48(A/D)/(fh)\}.              \tag{9}
$$
The rational K is on a finite list: it has bounded denominator by the last congruence, and bounded absolute value by $U,V,A\asymp D$. No sign of K is assumed.

Suppose there were a deep U row anywhere. Then (3) holds and $s=V/D$ solves
$$
                              K s^2+d s-\alpha=0\bmod U .                   \tag{10}
$$
The polynomial in (10) is negative at 0 and **positive** at the actual real $V/D$ by (9). It has a positive real root. No such root is shared with F. If the polynomial has a second root, a nonrational negative root could be shared only together with its positive conjugate, and rational roots have all been excluded in §1. Thus the polynomials have no common root. After clearing fixed denominators their nonzero integer resultant would be divisible by the unbounded prime of U, impossible since both lists are finite. This proves result 1.

## 3. The final dyadic derivative of a paid passage

In (2) write $g,h$ for the repetition fees and $k,l$ for the fees through B. Put $M=kl$. If $M=3$, the reverse passage $V\to U$ has the same price class and forces $U/V<4/3$. Such a reverse passage always exists, since V cannot repeat. Thus $(g,h)=(1,3)$. If $M=9$, then $U/V>9/4$, hence $(g,h)=(3,1)$ by the repetition bounds. In both cases $D\le B\le4D$.

Write b for the first input at U and T for the next input at U after the repetition. The value of T from $b_0=-gV$ is
$$
                            T_0=\frac{g V(g V^2-h U^2)}{2h U^2}.
$$
Both T and $T_0$ are odd at two, the latter since $g V^2-h U^2$ has order one. By completing a square at the first row, the two outputs at $2V$ differ to exact order $2W_2-2$. The next map has odd derivative numerator and loses one bit through $2V$, so
$$
                         v_2(T^2-T_0^2)\ge2W_2-2.                          \tag{11}
$$
From the actual input at B the raw gap gives $T(T+kB)/(kU)=B-lV\bmod 2B$. Because T,U are both odd this yields $T^2=-MUV\bmod2B$.

Let $r=V/U$. Combining with (11) and multiplying by the two-adic factor $4h^2/(UV)$ gives
$$
 P(r)=g^2 r(g r^2-h)^2+4h^2 M,\qquad
                        v_2(P(r))\ge\min(2W_2,m+3).                        \tag{12}
$$
In the two cases of interest P has a simple **rational** root:
$$
 \begin{array}{c|c|c|c}
 g&h&M&r_0\\\hline
 1&3&3&-3\\
 3&1&9&-1
 \end{array}
$$
For any odd r one has $v_2(P(r))=2+v_2(r-r_0)$. Indeed $P'(r_0)=g^2(g r_0^2-h)(5g r_0^2-h)$ has order two. In the Taylor expansion around $r_0$ the coefficients of degrees two and three are $g^3 r_0(10g r_0^2-6h)$ and $g^3(10g r_0^2-2h)$, each divisible by four. The higher coefficients are integers. Thus for any even increment the linear term strictly dominates.

It follows from $W_2\ge m/2$ that $V-r_0 U$ is divisible by $2^{m-2}$. Equivalently
$$
                              V-r_0U=cD                                   \tag{13}
$$
for a **positive** rational c on an absolute finite list, since all scales are comparable and $r_0<0$.

At either odd prime consider any occurrence of a critical row, even on another path. It is a noncontact not immediately preceding a contact, because the denominators and fees are units. Propagate the center to the next contact modulo this prime. After normalization by D every intervening head is a positive constant or a positive multiple of the opposite normalized scale. The last row before the contact is a square divided by a positive expression because the raw gap becomes zero. Adding the raw gap leaving the contact gives a Laurent polynomial **strictly positive at every positive real argument**, exactly as in [R98-O §4](../../round98/r98-O/report.md). There are only finitely many such expressions, since contacts are at most four rows apart and the first contact is within two rows.

But (13) sets the opposite normalized scale equal to c or $-c/r_0$ modulo the prime, both positive fixed rationals. None of the resulting nonzero rationals can vanish for a sufficiently large prime. This proves result 2.

## 4. Counting and the order-three test

In case 1 the U-place gains at least half its contact order per contact, by [R99-O §5](../../round99/r99-O/report.md): no deep row, at most one row with positive derivative order per gap. In case 2 every X inverse is simple. In both cases the bounded menu of choices and the secant bound give $O(N^{\log_X C})$ for the whole pair.

For the stated subclass, if case 2 never arises on the pair then each odd row leading to a nonpure head loses at most $m/2$ bits in the dyadic inverse. Every odd row leading to a pure head loses at most one, and every even row gives at least its own two-order. These are the elementary two-ball estimates in [R97-O §2](../../round97/r97-O/report.md). Take the first n complete pairs (odd head then even head), of which j have a pure even head. No two nonpure heads are consecutive in the even subsequence. Thus $j\ge(n-1)/2$ and the inverse cover gains at least
$$
                       j(m-1)-(n-j)m/2\ge nm/8
$$
bits when $n\ge8,\ m\ge16$. This is at least $(n/16)\log_2 X$, since $X<4D$. The count of labels and inverse choices is at most $C_1^n$ for an absolute $C_1$. Use $n=8+\lceil16\log_X N\rceil$, giving the desired count.

Finally, consecutive repetitions force $-3$ to be a square at the prime p of U by the neighboring-fee square test at the common U. Equivalently $T^2+T+1$ has a root there, impossible if $p=2\bmod3$. Under this hypothesis every nonpure head is followed by a pure passage. If the product class is three then that passage has price three, proving the unrestricted example in result 3.


## 5. Certificates and boundaries

**python3 -B check.py** verifies the 96 modular certificates for (5) independently of 6,880 reduced rational substitutions. It tests (7)–(8) with 1,152 forward synthetic prime-power lifts, including both signs and perturbations by V at the first center. It also checks the valuation identity for the two dyadic polynomials on 65,536 odd inputs. These local tests are not assertions of greedy realizability.

Two actual ordinary examples from direct odd-digit and gcd replay are
$$
\begin{array}{c|c|c|c}
 \text{start}&\text{heads}&\text{fees}&W_2\\\hline
 113/16194603 &113,218,113,64,109&1,3,3,1&4\\
 61/591891 &61,38,61,32,19&3,1,3,3&3 .
\end{array}
$$
They check the two paid exits and give $V-r_0U=448,80$ respectively. They do not establish longer paths.

In particular (1) has a **full** requirement, not just depth half the scale exponent; (2) tests the last repetition before the paid passage, not all earlier repetitions. No conclusion rules out a single ordinary survivor or handles arbitrary support. A chain of isolated unit-price exits and the earlier rows of longer repeated runs are not controlled by the dyadic part of this report.
