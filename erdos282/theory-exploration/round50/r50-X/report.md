SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R50-X | Five more greedy roots suffice, with just one new denominator prime

This is about the **original** square rule in [the two windows](../../round38/r38-X/report.md), not about a modified alphabet. It puts a limit on what the [R49 certificates](../../round49/r49-X/report.md) alone could prove.

Let z be a reduced rational of denominator q in one of the windows. Mark any finite greedy prefix of sum A (include 1 in the upper window); write $R=z-A\ge0$. Fix a finite set S of primes including all divisors of q and the marked roots, and prescribe arbitrary integers $d_p\ge0$ on S. Then there are a fixed coprime arithmetic progression and constants independent of P such that **for every sufficiently large prime P in that progression** there is a start $z'$ in the same window with:

* exactly that prefix followed by exactly five more roots, then termination;
* $\nu_p(z'-z)\ge d_p$ on S, and **reduced denominator exactly $qP^{16}$**, $P\notin S$;
* first extra root tending to infinity and last root a fixed constant times $P^8$.

Five cannot be replaced by at most four uniformly. The assertion concerns the denominator of the **start**; roots may contain a helper prime. The limit in the real topology is A, not z unless $R=0$.

## 1. Pattern and the local problem

Adjoin 2,3,11 to S at precision zero if missing. Fix an S-supported multiple C of 198 with $D=C^2 R$ integral, divisible by every odd prime of S and by 16 (including D zero). Use a helper prime $\ell>C$ outside S and the roots
$$
 CP/9,\quad CP^2/11,\quad C\ell P^3,\quad CP^5/6,\quad C\ell P^8 .
$$
With $x=P^{-1}$ their inverse-square sum U satisfies
$$
 (C\ell)^2(U-R)=H(x)+\ell^2(K(x)-D),\quad
 H=x^6+x^{16},\quad K=81x^2+121x^4+36x^{10}.
$$
At each old prime seek units x and $\ell$ annihilating the right side modulo $p^{d_p+2\nu_p(C)}$. At 2 take $x=1$: we need $\ell^2=-1/(119-D/2)$ to sufficient precision. The right side is 1 modulo 8, so a root 1 modulo 4 exists: starting at 1, adding $2^{j-1}$ if necessary toggles the square's bit j for $j\ge3$. Strengthen the precision to at least 3 here.

At odd p it suffices to find nonzero x with
$$
 -HK=x^8 f(x),\qquad f(x)=-(1+x^{10})(81+121x^2+36x^8)
$$
a nonzero square mod p. Then take either square root divided by K as the initial helper residue. Keep x fixed and lift the helper one digit at a time using $2\ell(K-D)\ne0\bmod p$.

## 2. No untested large primes

[Finite check](one.py) supplies x at all 563 odd primes through 4096. For larger primes f has a simple root at a square root of $-1$ over the algebraic closure: the first factor vanishes simply and the second has value $-4$. Strip square factors retaining the constant, obtaining a nonconstant squarefree polynomial of degree at most 18. Apply the [R48 multiplicity proof](../../round48/r48-X/character.md) to its twist by a nonsquare, with parameters $a=2000,b=20,D_{\rm mult}=30$. The order intervals are disjoint as $a<(p-1)/2$; there are at most $30(2000+20+20\cdot30)=78600<80000$ constraints, and $30<p$. Thus the number of negative signs of the stripped polynomial is at most
$$ (1999+29p)/30 < p-21 . $$
Even after dropping zero and all at most 18 roots of the original polynomial there is a positive sign. This is a uniform argument, not extrapolation from the scan.

## 3. Assembling the actual word

Choose a prime $\ell>C$ outside S in the combined unit class by primes in fixed progressions (already used in the [R27 analytic input](../../round27/r27-O/report.md)). Since $\ell=1\bmod4$, prescribe $P^2=-1\bmod\ell^2$ by lifting a square root of $-1$. Combine this with the inverse x residues on S. This is one fixed coprime class, so there are infinitely many such primes. Now $H(P^{-1})=0\bmod\ell^2$, clearing the helper entirely. At P the last root alone has order 8 and all other roots have smaller order, giving $\nu_P(A+U)=-16$. At old primes $z'=A+U$ differs from z by a local integer, preserving all negative orders exactly and introducing none. There are no other denominator primes.

At $A+U$ each marked take still has enough mass, and each marked skip had strict positive slack at z; all those skips persist for sufficiently small U. The same reasoning keeps the start in its window. For consecutive extra roots $n,n'$ the ratio $(n')^2/n^3$ tends to infinity except from the second to the third, when it is $11^3\ell^2/C>1$. The remaining sum after n is $(1+o(1))/(n')^2 < (n-1)^{-2}-n^{-2}$ for all five positions with successors. Hence all five are the actual greedy choices and the fifth ends the word.

## 4. Sharpness and what survives the change of grid

Take $z=65/132=1/4+8/33$ with first root 2, and demand $\nu_2(z'-z)\ge3$. The new tail must have order at least three. For any nonempty sum of at most four reciprocal integer squares, let h be the largest 2-order of their roots. Multiply by $2^{2h}$ and reduce modulo 8: the result is the count at h plus four times the count at $h-1$. This is never zero, since the first count is positive and the total at most four. An empty tail fails the new denominator requirement (or include 3 with precision zero). [Example](example.py) verifies both windows exactly with $C=198,\ell=269,P=153168396449$, including the three bits at 2.

For a marked prefix with positive remainder, every finite list of private first-order primes and nonsquare units in R49 is retained at precision two: every old row shifts by the same $z'-z$, tied rows stay tied, and the prime tests still kill the **entire** prescribed deletion groups by the same valuation argument. The forced adjacent inclusions still hold. Thus those rank lower bounds and exact intersections at the marked indices can coexist with an actual five-root terminal suffix. If real closeness to z is desired, first extend the mark until the remaining mass is small (it tends to zero by [R38 §1](../../round38/r38-X/report.md)), enlarging S. This changes the position of the five-root suffix.

**Boundary.** These starts are not on the original grid. With $q'=qP^{16}$, even the last root is $O(\sqrt{q'})$ for fixed data. One cannot transfer the assertion that the marked position was the last root below $q^C$ to the new cutoff $(q')^C$. No nontermination or universal termination follows.
