SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


# R114-X | Two roots at a time, unit numerator again

**A live sufficient construction, not a claim of existence.** Start at \(1/B\) with \(n=\lceil\sqrt B\rceil\ge5\). Put \(a=n^2-B>0\). Seek positive integers k such that
\[
 a k^2=B+1,\quad m=kn,\quad n^2<a(2m-1).
\]
Then the next ordinary root is exactly m and the next two-step state is
\[
 1/B-1/n^2-1/m^2=1/(Bm^2),\qquad m^2-1=(k^2+1)B.
\]
Indeed \(a m^2-Bn^2=n^2\), strictly between zero and \(a(2m-1)\). Thus an endless iteration of these integer tests would disprove the original assertion with no terminal cutoff. The first step exists for every \(k\ge3\) by taking \(n=k^2-k+1,\ a=(k-1)^2+1\). The next step is not free: the new B is prescribed, and both n and k, when possible, are unique. The exploratory reset.py found no consecutive pair in its sample of 11,492 first steps. This is not a search certificate for any global bound.

**Why not generate these resets by a polynomial return?** Suppose \(B,n_i,k_i\) are nonconstant rational polynomials for a finite cycle of such identities, \(B_0=B,\ B_{i+1}=B_i m_i^2,\ m_i=k_i n_i,\ m_i^2-1=(k_i^2+1)B_i,\ B_r=B(T)\) with polynomial T of degree d greater than one. Then
\[
 B(T)/B=(\prod_i m_i)^2,\qquad B(T)/B=1\ \text{at each zero of B}.
\]
The second relation follows since every \(B_i\) vanishes there. Consequently each periodic zero of B of period l and multiplicity h has \(((T^l)')^h=1\) there, by comparing the first nonvanishing local coefficients.

Let S be the complex roots of B with odd multiplicity. Since B has the degree and leading term of \(n_0^2\), its size is even. By the square identity, the odd-local-degree preimages under T of members of S are exactly S. Thus \((d-1)|S|\le 2(d-1)\): in each fiber the degree sum minus the number of odd-degree points is bounded by twice the sum of the orders of the derivative there.

If \(|S|=2\), conjugate its points to \(\pm2\). The transformed map t satisfies \(t(X)^2-4=(X^2-4)L(X)^2\) for a polynomial L, by the odd-preimage property. At \(X=z+z^{-1}\) the two Laurent polynomials \(t(X)\pm(z-z^{-1})L(X)\) multiply to 4 and interchange under inversion, so \(t(X)=\pm(z^d+z^{-d})\). Its derivative at each endpoint has absolute value \(d^2\) by expansion at \(z=\pm1\). There is a periodic endpoint, contradicting the preceding multiplier condition.

If S is empty, \(B=P^2\) over the rationals. Put \(k=k_0,\ m=m_0\). The polynomial Pell equation \(m^2-(k^2+1)P^2=1\) implies \(m\equiv\pm1\bmod k\), impossible since \(k\mid m\). For detail, write \(Y^2=k^2+1\); a rational polynomial unit \(u+vY\) of norm \(\pm1\) with nonzero v has \(\deg u=\deg k+\deg v\). After choosing signs so the leading terms of u and kv agree, multiply by \(k-Y\). The new Y-coefficient \(kv-u\) has degree strictly below that of v or is zero since \((kv-u)(kv+u)=-v^2\mp1\). Iteration reduces to a rational constant \(\pm1\) of norm one. Working back expresses the original unit as a sign times an integral power of \(k+Y\) (conjugations allowed); norm one forces an even exponent, giving the congruence.

This excludes the proposed cycle mechanism, not an arbitrary integer sequence or even arbitrary unit-numerator resets. The search should not be extended by merely increasing the sample size.

