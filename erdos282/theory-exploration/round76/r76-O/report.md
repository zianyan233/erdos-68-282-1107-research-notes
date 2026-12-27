SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R76-O | A two-sided odd peak passes every fixed small-prime test on its first three choices (with 3 extracted)

Use the short-drop peak of [R75](../../round75/r75-O/report.md) under the same survivor assumptions when deriving necessary conditions. Put $s=h^2+h+1,\ A=B+3s,\ C=B+3,\ D=C+3,\ X=A-1$. The four choices at $X,A,B,C$ are $L,P,3Q,d$. The four steps have no cancellation. We give a further necessary condition, and an unconditional family of genuine **finite** odd greedy words which realizes the minimum drop 63, after a rise, even with $63\le A^{1/4}/3$. The family is not asserted to lie on any infinite trajectory.

## 1. The even height and the second side of the lift

From $(X L-A)L=AP-B$ and $3BQ=AP^2-BP+C$, oddness implies
$$ L^2+3s\equiv0\pmod{2A},\qquad sP^2+1\equiv0\pmod{2B} $$
(the second uses $3\nmid B$). In particular it is **not** legitimate to impose $L^2=B\bmod 2A$. The necessary table is
$$
\begin{array}{c|c|c}
s\bmod8&B\bmod8&B\bmod3\\ \hline
1&3,7&1\\
5&1,5&1\\
5&3,7&2\\
3&2,6&1\\
7&0,4&1\\
7&2,6&2
\end{array}
$$
In particular if $B\equiv2\bmod3$ then the even height among A,B has order exactly one at 2. Also $h\equiv0\bmod4$ is impossible: s would be 1 modulo 4, forcing A even, hence C even, contrary to $hP=-1\bmod C$.

Here are details to reproduce the table. Odd squares are 1 modulo 8. When A is even this requires $s=1\bmod4$, tightened to $s=5\bmod8$ if $4\mid A$; for even B the corresponding conditions are 3 modulo 4 and 7 modulo 8. With $A=2^e a,B=2^f b_*$ and a and $b_*$ odd, $(B/a)=(-3A/b_*)=1$ in Jacobi notation. Multiply these tests and apply quadratic reciprocity, obtaining
$$
 (B/3)=(-1)^{f+(a-1)(b_*-1)/4}(2/a)^f(2/b_*)^e .
$$
For $e\ge2$, $B\equiv1\bmod4$ and if $e\ge3$ then $B\equiv1\bmod8$, giving 1. For $f\ge2$, $A\equiv1\bmod4$ and if $f\ge3$ then $A\equiv5\bmod8$, again giving 1. For $e=1$ substitute $a=(B+3s)/2$ modulo 4; for $f=1$ use $b_*=B/2$ modulo 4. These give the table.

At C there is also a third simultaneous square test. Since $AP-B=-3h\bmod C$ by R73, $X L^2-AL+3h=0\bmod C$. Its discriminant reduces to
$$ 3h(3h^3-6h^2-9h+4)\pmod C. $$
This must be square modulo C, including possible zero. In particular local compatibility of the **preceding** choice is not tested solely at A and B.

## 2. Explicit infinite progression of finite words

Take $h=-5$, $s=21$ and
$$
 A=1280083576,\ B=1280083513,\ C=1280083516,\ D=1280083519 .
$$
In particular $A>189^4$. Let
$$
 t=2295903123987484244036191082806210529,\qquad
 m=8055166012226213241245912054797969056 .
$$
For each $L=t+k m^2$, integer $k\ge0$, start at $X/(XL-A)$. Set
$$ b=(XL-A)L,\quad P=(b+B)/A,\quad x=(bP+C)/B,\quad Q=x/3,\quad d=(bP x+D)/C . $$
The four choices are exactly $L,P,x,d$ with successive outputs $A,B,C,D$. They have $P\equiv Q\equiv-1\bmod3,\ 5P\equiv1\bmod C,\ x\equiv-1\bmod C$. To verify the progression it suffices to check at t that L is odd, $P,x,d$ are odd integers, x is divisible by 3, the displayed congruences hold, and the four output gcd's with the corresponding unreduced denominators are one. These are literal integer checks in the [independent verifier](../r76-redteam/word.py). For propagation, $m=3ABCD$ (using $A=8a,C=4c$ in the [construction](build.py)). Thus b and L remain constant modulo $m^2$, P modulo $m^2/A$, x modulo $m^2/(AB)$, d modulo $m^2/(ABC)$; all four moduli are multiples of m, and Q is fixed modulo 3 since $9\mid m^2/(AB)$. The gcd's and parities persist. The start is reduced since $(X,A)=1$. Each displayed output is strictly between zero and twice its input; that certifies the least allowed odd choice. The denominators grow and choices strictly increase (after subtraction with root n and input numerator a the residual is $<2/[n(n-2)]$ for $n>2$, here $n>4$).

The orientation also has the right leading margin. With $e=(-45P-3B)/C$ integral, $Qe\equiv-1\bmod P$ by $3BQ=bP+C$ and $(C,P)=1$. The number $Q(P+e)$ is 1 modulo 3 and between 0 and $PQ$; $(P,Q)=1$. Moreover $Q(P+e)/P^3\to (1-45/C)A/(3B)>1/3$ since $45A<63C$. Thus the R72 lower floor would not discard this pair merely on size.

## 3. No fixed-prime obstruction to simultaneous primality of L, P and Q

For every fixed cutoff K there are infinitely many k such that none of $L,P,Q$ has a prime divisor at most K. Indeed these three are integer-coefficient polynomials in k by $3AB\mid m^2$. At primes dividing m they are constant nonzero modulo that prime, by the same divisibility and $(tP(t)Q(t),m)=1$. At other primes, L varies freely. The product of the three polynomials has degree seven with unit leading coefficient unless the prime divides X. If it divides X, b becomes linear with nonzero slope in L and both $b+B$ and $b(b+B)+AC$ are nonzero polynomials. Thus all primes above seven allow an avoiding residue. Directly, $L=1\bmod p$ works for $p=5,7$ when $p\nmid m$. CRT proves the claim.

Even a forced factorization over the rationals is absent. P has negative discriminant $A^2-4XB$ before affine substitution and constant scaling. The quadratic $b^2+B b+AC$ has nonreal roots, and for such a root z the discriminant $A^2+4X z$ of $X L^2-AL=z$ has norm
$$ A^4-4A^2XB+16X^2AC=34905722750804126204897854067386667776 ,$$
strictly between consecutive squares with lower root 5908106528389965160. It is therefore not square in the quadratic field. The field tower gives degree four, proving irreducibility of Q over the rationals.

**Limit.** No simultaneous prime-values theorem is used or claimed. The construction tests only a finite segment, not its entire past or future, and no prescribed dominant factor of d. It defeats an exclusion relying only on these peak identities and fixed small-prime tests on L, P, Q, not the original conjecture.
