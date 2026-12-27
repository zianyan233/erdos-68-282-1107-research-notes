SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R116-O | A lattice descent that loses the ordinary input

**Failed proof strategy.** For a fresh run of $a/b$ take raw heads and denominators $A_i,B_i$, so $A_0=a,B_0=b$, $A_{i+1}=n_i A_i-B_i$, $B_{i+1}=n_i B_i$. Try to contradict infinitely many odd digits by positivity, determinant and integrality of the nested quadratic forms
$$
 Q_s(z)=\sum_{i<s}n_i z_i^2-\frac ba\left(\sum_{i<s}z_i\right)^2.
$$
If the first s steps leave a positive residual, $Q_s$ is positive definite with determinant $A_s/a$. The sublattice with coordinate sum divisible by a is integral and even when a is odd. Every successive squared Gram–Schmidt length is $A_{i+1}/A_i<2$. A contradiction here would have decided the question, but these **intrinsic** lattice data are insufficient even when preserving every level and restricting to runs without fees.

Indeed, for the no-fee case write $T_{i+1}=\sum_{i<j<s}z_j$ and define
$$
 t_i=A_{i+1}z_i-B_i T_{i+1}.
$$
Then
$$
 Q_s(z)=\sum_{i<s}\frac{t_i^2}{A_i A_{i+1}},
 \qquad t_{i+1}\equiv n_i t_i\pmod{A_{i+1}},\quad t_s=0.
$$
For the norm, the orthogonal vectors with coordinates $B_i/n_j$ for $j<i$, then $A_i$ at i and zeros thereafter have inner products $t_i$ with z and squared norms $A_i A_{i+1}$. The congruences follow by subtraction. Conversely all finite integer t satisfying them occur. Each $n_i$ is invertible modulo $A_{i+1}$ by no cancellation, so remove the last nonzero coordinate by subtracting an integral multiple of the corresponding unit basis image, then continue downwards. The sublattice condition is $a\mid t_0$ since $t_0=-b\sum z_j\bmod a$.

Consequently the entire filtered system only needs the heads and the residues of $n_i\bmod A_{i+1}$. An infinite consistent tower with all the indicated properties is
$$
 A_i=3+i,\qquad n_i=1\bmod A_{i+1},\qquad
 Q_s\cong\sum z_i^2+\frac13(\sum z_i)^2.
$$
The model uses the formal value $b=-1,n_i=1$. **Every finite tower** has this very same isometry type on a genuine positive fresh input: choose $b=-1+2(\prod_{i=0}^{s} A_i)^2$. Inductively $B_i+1$ is divisible by $2(\prod_{j=i}^{s} A_j)^2$, since $n_i=1+(B_i+1)/A_i$ and $B_{i+1}=B_i n_i$. These are genuine odd choices with $A_i+1<2A_i$ and the indicated congruences.

In contrast, **no fixed positive** b can realize that entire no-fee climb: a prime in the initial denominator persists and eventually divides a head. The real issue is not the existence of an abstract filtered lattice, but of the specific coherent basis with common inner products $-b/a<0$ for one and the same b, and with odd diagonals after adding $b/a$. We do not infer either a proof or a counterexample from the tower.

[check.py](check.py) independently tests finite positive starts, equality of filtered congruence models, and norm-preserving conversion in both directions.
