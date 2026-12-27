SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R39-X | Recovering old factors after the first sparse cell

**Paper argument.** We work on the [original square greedy problem](../../../../math-sprint-20261215/sync-erdos282-square-greedy-notes/docs/THEORY_REPORT.md) in both admissible windows. Choose a reduced numerator uniformly for each integer q tending to infinity. Let J be the first index whose root exceeds $q^{1/3}$. For **every fixed** $k\ge0$ take $m=n_{J+k}$, $P=\prod_{i\le J+k}n_i$ and let $A_*/B$ in lowest terms be the remainder after m. Then with probability tending to one these indices exist and the remainder is positive. In probability
$$
 \boxed{\quad G=qP^2/B=q^{o(1)},\quad P=m^{3+o(1)},\quad
 B=q m^{6+o(1)},\quad A_*=q m^{3+o(1)}.\quad} \tag{1}
$$
Each exponent error denotes convergence within every fixed tolerance. The point of (1) beyond [R38](../../round38/r38-X/report.md) is that even a nonzero remainder might have lost almost its entire denominator by cancellation. Distribution of real offsets alone does not exclude this. We control overlap with the **varying** old roots.

For any finite terminating continuation with lcm L of its later roots, $B\mid L^2$. Thus with $Q_*=\prod_{p\mid q} p^{\lceil v_p(q)/2\rceil}$ we have $Q_*P\mid GL$ (square both sides and use $qP^2=GB$). In fact
$$ \frac{Q_* P}{\gcd(Q_*P,L)}\ \mid\ G. $$
For every fixed C one can choose k so that $m>q^C$ with probability tending to one. Almost all these prefix factors would have to be supplied again **after** that point. This remains compatible with arbitrarily late termination.

## 1. Local non-overlap lemma

Use the hypotheses and notation of [R38, part I](../../round38/r38-X/lifting.md), including $N=Q^{b+o(1)}$, $A>b>0$, nonintegral $A/b$, and $\eta=\exp(-\log Q/\sqrt{\log\log Q})$. In addition suppose the integer arguments a have size $Q^{O(1)}$. Let F be any nonzero integral polynomial, allowed to vary with Q, of bounded degree and coefficients $Q^{O(1)}$ in absolute value. At each step test the current ceiling against the absolute value of F at the original argument **times all previous ceilings in this local run**. For each fixed positive $\epsilon$ and fixed number of steps, all but $O(\eta N)$ initial points pass all tests
$$
 \gcd(\text{current ceiling},\, |F(a)|\textstyle\prod\text{ previous ceilings})\le Q^\epsilon
$$
and avoid termination at those steps. Constants may depend on the fixed exponents, bounds, tolerance and number of steps. Omit the at most degree-many zeros of F.

### Constant factors

First consider the initial ceiling. Split F into its positive content c and a primitive polynomial f. A failed test implies a gcd exceeding $Q^{\epsilon/2}$ with one of those factors. For any $D\mid c$ above this threshold, divisibility of the ceiling requires $\|X(a)/D\|\le1/D$. Write $U=Q^A/D$. If $U<Q^{b/2}$, the phase range has length at most $UQ^{o(1)}$ and the first derivative has fixed sign and size $(U/N)Q^{o(1)}$. The fraction is at most
$$ Q^{o(1)}(1+U)(1/N+1/(UD)), $$
a power saving. Otherwise apply the proof of R38 part I (2) with phase $lX/D$ and scale $|l|U$ between $Q^{b/2}$ and $Q^{A+1}$ for $1\le|l|\le Q$. The differencing estimate and box conversion there give a power saving for this arc as well. The divisor count of any positive integer at most $Q^{O(1)}$ is $Q^{o(1)}$ as in R38 part II §3. This pays for the union over D.

### A parity condition on the progressions

If f has degree $m_0\ge1$, write $d=\lfloor A/b\rfloor$ and choose $\mu$ as in R38 part I §2, additionally $\mu m_0<\epsilon/4$. Set
$$ s=\lfloor(\mu/3)\log_2 Q\rfloor,\quad h=2^s v,\quad
 1\le v\le H'=\lfloor Q^\mu/2^s\rfloor. $$
Use exactly the marking argument there but replace the top coordinate of (3) by $h^d\alpha_d/2\bmod 1$. The mean-square proof still holds: in the polynomial in v, the last nonzero frequency i has leading multiplier $l_i2^{si}$, divided by two only for $i=d$. This is a nonzero integer for large Q. After differencing and squaring, the absolute nonzero multiplier of $\alpha_i$ is at most $i! Q^\zeta (2^s H')^i\le Q$. The diagonal term is now $1/H'$, still power-small. Thus some $\sigma>0$ works; choose $\lambda$ **after** this change, satisfying (4) there. Write $R=Q^\lambda$ and $\ell=\lfloor R\eta^2\rfloor$.

In this top coordinate require membership in $1/2+$ half the original target interval. Equivalently require exactly the old bound on the error $c_d$ and an **odd** rounded coefficient, also when $d=1$ and the error interval is one-sided. Do the same with the outer interval. Inner and outer volumes are each halved. Translation by up to $\ell$ steps in either direction preserves the implication inner to outer: the change of the unrounded top coefficient is bounded by the Taylor error of (5) there, smaller than the outer margin, and lower coefficients still change by integers plus the old small errors. Thus the polynomial P of R38 part I §4 on the translated progression has odd leading coefficient. Its values at integer arguments equal the actual ceilings on the entire progression for the retained bases. Nothing is assumed about its other coefficients.

### Keeping the resultant nonzero

For a primitive degree-r polynomial and modulus $D>1$, any $r+1$ distinct integer roots modulo D (distinct as integers, not necessarily as residue classes) have Vandermonde determinant divisible by D: multiply their evaluation equations by the adjugate and use primitivity. Hence an interval of T consecutive integers contains at most
$$ O_r(1+T D^{-1/\binom{r+1}2}) \tag{2} $$
roots by partition into pieces of diameter strictly less than $D^{1/\binom{r+1}2}$. Exclude target points with $2^{\lceil s/d\rceil}\mid f(a)$; (2) gives a power saving.

Translate a retained marked target a to $w=a-jh$, $1\le j\le\ell$. Then $f(w)\equiv f(a)\pmod {2^s}$, so $d\,v_2(f(w))<s$. On this progression put $U_0(z)=f(w+hz)$ and let P now denote its ceiling polynomial. The determinant of the Sylvester matrix satisfies
$$ \mathcal R=\operatorname{Res}(U_0,P)\equiv\pm f(w)^d P_d^{m_0}\not\equiv0\pmod {2^s}. $$
Indeed the positive powers in $U_0$ disappear modulo $2^s$, and expanding the determinant leaves the displayed diagonal product. It is essential to keep the original matrix dimensions on reduction. All coefficients and hence $|\mathcal R|$ are polynomially bounded in Q. Any gcd of the two values divides this determinant by applying the adjugate to the column of powers starting at 1.

For each divisor D of $|\mathcal R|$ exceeding $Q^{\epsilon/2}$ test $D\mid U_0(j)$. The content of $U_0$ divides $h^{m_0}$ by expanding $h^{m_0}U_0((x-w)/h)$ and using primitivity of f. After stripping this content the primitive part must vanish modulo $D/\gcd(D,\mathrm{content}(U_0))>Q^{\epsilon/4}$. By (2) the fraction is power-small even on this interval of $\ell=Q^{\lambda+o(1)}$ indices. The union over all such D still gives a power saving.

### Pullback and iteration

Discard the endpoints, exceptional bases and first offsets outside $[\eta,1-\eta]$ exactly as in R38 part I §5. If V is the **halved** inner volume, each remaining failing point supplies at least $(1-O(\eta))H'V\ell$ triples. There are at most $(1+O(\eta))NH'V$ candidate outer pairs, even allowing all shifts at exceptional translated bases. For the primitive failure count restrict to pairs with $d\,v_2(f(w))<s$, which is necessary for any of our triples. Each contributes a power-small fraction of its indices by the determinant argument. Division gives the asserted bound. If f is constant only the content test is needed.

For failures at subsequent steps use the **ordinary**, unmodified R38 selection, with no restriction on the first gcd needed for this count. On each outer progression use the next phase Y of (7) there and the new old-factor polynomial
$$ F_1(z)=F(w+hz)P(z). $$
This is nonzero, of bounded degree and polynomial size for each fixed depth. At the integer indices it records exactly the previous factors, with the sign immaterial. Apply induction on the remaining number of steps, then pull back the $O(\eta)$ fraction by the same triple bound. Initial termination is among the discarded offsets. As in R38, uniformity over progressions follows by taking a violating subsequence if necessary; all coefficient and argument bounds are uniform. This proves the lemma. The proof gives no bound uniform in the depth.

## 2. Transfer to the original problem

Fix K large. Use the initial deletion, ordinary suffix, and prefix count $W_K(n)\ll_K n^2/\log n$ of [R38 part II §1](../../round38/r38-X/report.md). On this set [R37 §§1–3](../../round37/r37-X/report.md) applies through the first crossing with constants depending on K. To spell out the extension from its short window:

* There are only $O_K(1)$ possible prefixes before the ordinary suffix. Include them too when deleting residuals below $q^{-4u}$ after roots below $q^u$, where $0<u<\delta<1/24$ is the entrance exponent. Their extra cost is $O_K(q^{1-4u}+1)$. The entrance root is therefore at most $2q^{2u}$ for large q. The finitely many initial roots cost $O_K(1)$ in log product.
* R37 (4) costs $O_K(\delta)+o_K(1)$ in proportion by the same prefix count. In (5) the phase still has the form $(a/q-C_0)^{-1/2}$ on a clipped interval; the fixed prefix changes only the translation and multiplies the divisor source by a bounded factor. Summing the same power savings proves the tests for all ordinary predecessors between $q^u$ and $q^{1/3-\delta}$. The telescoping in R37 §3 therefore gives $\log P_J=3\log n_J+o(\log q)$ and $\log G_J=o(\log q)$ in probability outside the K-deletion, by taking $\delta,u$ and the test tolerance arbitrarily small at fixed K. Here subscripts denote truncation through J.

For the next steps use the retained crossing intervals of R38 part II §§2–3. On each take Q=q, $F=q\prod_{i<J}n_i$ constant and $X(a)=(a/q-C_0)^{-1/2}$. The product bound there or R37 §1 gives polynomial size. Use the lemma for $k+1$ steps directly on **all integers** a before restricting to reduced starts. Each interval in a band $[M,2M)$ costs $O(\eta q/M^2+1)$ failures: shorter intervals are trivial, longer ones satisfy the hypotheses along convergent subsequences of retained exponents. The implicit constant is uniform on the retained compact set by the same subsequence argument. With $O_K(M^2/\log M)$ prefixes per band, summed over retained bands this is $o(\varphi(q))$. The removed fraction has limiting upper bound $O(1/K)+O_K(\xi)$ for deleted exponent length $\xi$, made arbitrarily small in that order.

At each step the previous reduced denominator divides q times the squared product of preceding roots. For a new root n tested against q times their **unsquared** product, the gcd with the reduced denominator is at most the square of the tested gcd. The actual cancellation is at most its fourth power by R37 §3, hence at most $q^{8\epsilon}$ per tested step. Only k extra steps are needed; let $\epsilon$ be arbitrarily small. By R38 joint distribution the finite list of offsets is at least $q^{-\epsilon}$ with probability tending to one for any fixed $\epsilon>0$. Hence $\log n_{i+1}=(3/2)\log n_i+o(\log q)$ in probability there, and the residual after m is $m^{-3+o(1)}$. The product estimate propagates by adding $\log n_{i+1}$, proving all of (1).

[Initial experiment](resultant.py) · [determinant checks](../r39-redteam/audit_x.py) · [grid checks](../r39-redteam/grid.py) · [internal review](../r39-redteam/report.md)
