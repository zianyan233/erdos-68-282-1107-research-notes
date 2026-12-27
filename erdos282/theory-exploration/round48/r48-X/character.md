SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# A short polynomial sign estimate for the cut test

Let p tend to infinity through odd primes. For any squarefree nonconstant $f\in\mathbb F_p[x]$ of degree at most 24, each nonzero quadratic sign occurs at $p/2+O(p^{4/5})$ arguments. The following multiplicity proof is included to make the uniformity in the shifts explicit.

Put $b=\lfloor p^{1/5}\rfloor$, $a=b^3$, $D=2b-1$, $e=(p-1)/2$. Seek a polynomial
$$
 \Psi(x)=\sum_{i<a,\ j<b,\ c=0,1}\lambda_{ijc} x^i x^{pj} f(x)^{ec}
$$
with nonnegative i and j, vanishing to order D whenever $f(x)$ is a nonzero square at a field point. No nontrivial coefficient vector gives the zero polynomial. In fact at a simple root of f over the algebraic closure, the possible orders of a nonzero $\sum_{i,j}\lambda_{ij}x^i x^{pj}$ lie modulo p in $[0,a-1]$, by translating the variable in characteristic p. Multiplication by $f^e$ shifts this interval by e and the two intervals are disjoint. Within each group the monomial exponents are distinct.

For $0\le r<D$ multiply the ordinary r-th derivative by $f^r$. Each term becomes $x^{pj} f^{ec} P_{icr}$, where $P_{ic0}=x^i$ and
$$
 P_{ic,r+1}=f P'_{icr}+(ec-r)f' P_{icr}.
$$
The degree is at most $i+r(\deg f-1)$. At our test points replace $x^{pj}$ by $x^j$ and $f^{ec}$ by one. Impose the resulting polynomial identity for each r, costing at most $D(a+b+24D)$ homogeneous conditions in total. This is strictly less than $2ab$ for sufficiently large b, since $2b-D=1$ and $a=b^3$. The resulting nonzero polynomial has the required multiplicities since $D<p$. Its degree is at most $a-1+p(b-1)+24e$. Dividing by D bounds the positive count by $p/2+O(p^{4/5})$. Multiplying f by a nonsquare gives the other upper bound; at most 24 roots are omitted. Removing zero as an argument changes counts by at most one.

The application uses a product of distinct factors $1+c x^2$ with $c\ne0$ and p odd. Each has simple roots, and distinct c give disjoint roots. Factors with c zero are constant and are not counted in the degree. The proof does not apply if all c vanish.
