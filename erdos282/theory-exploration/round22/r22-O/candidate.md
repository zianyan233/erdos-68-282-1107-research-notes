SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R22-O working candidate | Every sufficiently late cut, allowing precision to depend on it

Pending adversarial review. Continue [R21-O](../../round21/r21-O/report.md) on U. Use any sufficiently late fixed cut $k$ with $X=X_k$, $z=-X-11$, $P$ the phase-four lap, $D_j=P^j(z)-z=X_{k+j}-z>0$ integral, and $U_1=D_1/13^{v_{13}(D_1)}$. Mark $j$ at precision $m$ when $(D_j/13^{v_{13}(D_j)}/U_1)^{12}$ is not 1 modulo $13^m$.

**Candidate:** for some finite $m=m(k)$ every five lags $n,n+30,n+60,n+90,n+120$ have a mark. Then with this $m$ replacing 3 in R21's prime test, the squarefree rough base periods at this very cut have multiples of density one at every fixed roughness threshold. Unlike R21 this does not claim a uniform precision. Must not quietly use this to distinguish captured tails at arbitrarily high precision.

If not, take tuples of five misses at precision tending to infinity. Take a convergent subsequence in the 13-adic integers of the five phase inputs and all intermediate rows. Every input is a unit. With $F=P^{30}$ the five limits obey $y_{j+1}=F(y_j)$, and
$$
 y_j\in\{z\}\cup\{z+U_1 13^a\zeta:a\ge0,\quad\zeta^{12}=1\}.
$$
Indeed if the limit differs from $z$ the order stabilizes, and stripping and taking limits gives the claim. These are algebraic numbers; choose a common complex embedding. At most one member has complex absolute value $<X/2$, since a nonreal twelfth-root ray stays at distance at least $|z|/2$ from zero, and consecutive positive ray lengths have ratio 13. Two consecutive small inputs would therefore repeat the same real rational value. In the normalized phase coordinate $b/a_i$ each row adds a positive multiple of its square, so no nonzero real value is periodic. Zero violates the unit requirement.

Hence among the first two inputs one has absolute value at least $X/2$. Put $D=256^{30}$. Its next three images have absolute values $\gg X^D,\gg X^{D^2},\gg X^{D^3}$ for sufficiently large $X$, by polynomial growth with fixed nonzero leading coefficient. Since $U_1\ll X^{256}$, the second and third images have 13-adic orders relative to $z$ at least $(D^2-256)\log_{13}X-O(1)$ each. Comparing the second image with $z$ over 240 rows loses at most 60 digits: all intermediate rows integral, including on the reflected orbit after its first row, and a row loses at most the order of its denominator. Therefore $v_{13}(F(z)-z)\ge (D^2-256)\log_{13}X-O(1)$. Impossible since $F(z)-z=D_{30}$ is a positive integer $\ll X^D$.

To transfer density: at all $p>W>120$ the five shifts are distinct. In the five independent coordinates insist no two are positive at the same prime; this and missing the finite lists are both decreasing. The no-collision probability per prime is $1-O(1/p^2)$, and the actual joint CRT likelihood ratio on its support is at least $(1-5/p)/(1-1/p)^5$ by the zero pattern and the one-positive patterns. The small-prime avoidances are compatible since 30 is divisible by 2,3,5. Repeat the Dirichlet tail argument with five shifts. Check that the extraction of a marked prime of base period greater than one still holds at increased precision and that the claim is not overinterpreted.
