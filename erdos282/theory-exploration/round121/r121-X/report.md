SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


# R121-X | Quotient resets rather than products

To bypass the preceding four-step obstruction I also tried
\(n_i=k^i(v_{i+r}/v_i)^m\), with positive integers k,m. Here \(v_{i+2}=(v_i+a)v_{i+1}+b\), integer data on a positive growing tail of log ratio \(\phi\), \(b\ne0\), and \(v_j\mid v_{j+r}\) polynomially in earlier variables on that tail. Tests in probe.py included \((a,b,r)=(-1,\pm1,2),(0,-1,3),(-2,3,3),(1,-1,4)\). The quotient repairs the zero on the old periodic orbit; nevertheless the following argument excludes this attempt.

Write \(M_i=(v_i\cdots v_{i+r-1})^m,\ N_i=(v_{i+r}/v_i)^m\), so \(M_{i+1}=N_i M_i\). A rational sum on a late tail would give bounded denominator for
\[
 C_i=k^{2i}M_i^2\sum_{j\ge i}1/n_j^2,\qquad C_{i+1}=k^2(N_i^2 C_i-M_i^2).
\]
The growth ratios with monic leading terms give
\(C_i=(M_i/N_i)^2+1/k^2+o(1)\):
\(M_i/N_{i+1}\to1\) since the log weights satisfy
\(\sum_{j=0}^{r-1}\phi^j=\phi^{r+1}-\phi\), and substitution from an earlier pair gives the same monic leading monomial, as the weight map on that pair is injective. Subsequent terms tend to zero in total. The Laurent elimination in R120-X applies unchanged: use \(1+a/X+b/(XY)\) in the binomial step. Therefore eventually
\(C_i=P(v_{i-L},v_{i-L+1})+1/k^2\)
for a fixed integral polynomial P. If \(k>1\), substitution in the recurrence gives an integer on the right but not on the left.

If \(k=1\), the recurrence becomes a polynomial identity in the early pair by irrationality of the log weight ratio. Evaluate it at any complex fixed pair \((z,z)\), \(z^2+(a-1)z+b=0\). Since \(b\ne0\), this gives \(M_i=z^{rm}\ne0\) and \(N_i=1\), impossible. Thus no rational value can be obtained by these quotient resets. This says nothing about a general trajectory whose roots have no such description.

