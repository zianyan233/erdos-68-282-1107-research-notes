SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


# R84-X | A two-ended growth test, without markers or real saddles

**Paper result.** Consider the original square-greedy problem. We give a uniform separation theorem for long rationally described root blocks, including nonperiodic recipes. In particular:

* In [R5-X Theorem B](../../round5/r5-X/report.md) **delete the entire marker assumption**. No output needs a real or rational zero. The exchange functions may even be rational, and need not be regular at zero.
* For higher-order recurrences a second *positive* conjugate below 1 yields a two-ended tropical test, even without birationality. For example the three-state profile with leading recurrence $X_{j+3}\sim X_{j+2}X_{j+1}^2/X_j$ is covered without assuming any real fixed point, and with a precise perturbation class below.

The coefficient bound remains a small power of the individual state, **without** an additional real compactness bound. [R83-X](../../round83/r83-X/report.md) treated instead crossings on compact real sets and includes a different range, for instance Fibonacci growth where the other conjugate is negative.

## 1. Two versions of the separation theorem

Fix integers $D\ge3$, $s\ge1$, and reals $C>0,\ \gamma>1,\ \delta>0$. Use positive integer states $X_0,\ldots,X_{m+k-1}$ with
$$ \gamma\le\log X_{i+1}/\log X_i\le D .$$
In every row $0\le i<m$ put $\mathbf X_i=(X_i,\ldots,X_{i+k-1})$ and
$$ X_{i+k}=R_i(\mathbf X_i),\qquad
 n_{i,l}=Q_{i,l}(\mathbf X_i)\in\mathbb N,\qquad n_{i,l}\ge X_i^\delta $$
with one to D outputs. Functions are ratios of Laurent polynomials with individual exponents in $[-D,D]$, coefficients rational of multiplicative height at most $X_i^\epsilon$. Numerator and denominator are nonzero; the displayed evaluations must exist. Fix one of the following profiles.

**Exchange, k=2.** Use $R_i(x,y)=P_i(y)/x$ with the growth degree at infinity of the rational function $P_i$ equal to an integer $2\le d_i\le D$. This means highest numerator exponent minus highest denominator exponent. The outputs may be arbitrary nonconstant ordinary polynomials. More generally allow the displayed rational outputs if their **growth weight** is positive on every vector $(1,t)$, $1/D\le t\le D$. Growth weight means maximum exponent dot product in the numerator minus the corresponding maximum in the denominator, computed on the actual nonzero supports.

**Higher-order, fixed $k\ge2$.** Fix an integer vector $a=(a_0,\ldots,a_{k-1})$ with irreducible polynomial over the rationals
$$ \chi(z)=z^k-\sum_{j=0}^{k-1}a_j z^j .$$
Assume a positive root $\lambda>1$ strictly larger in modulus than all other roots, and a positive root $0<\mu<1$. Impose
$$ \left|\log X_{i+1}/\log X_i-\lambda\right|\le\epsilon . \tag{1}$$
Use $p=(1,\lambda,\ldots,\lambda^{k-1})$, $q=(1,\mu,\ldots,\mu^{k-1})$. For each of the numerator and denominator of $R_i$ require the **same winning monomial** at p as at q; the difference of their two exponent vectors must be a. Within each polynomial the winner is unique by irreducibility, hence also on every nonzero nonnegative combination of p and q. The output growth weights must be strictly positive on these combinations, with no common winning-monomial requirement for outputs. In particular every nonconstant ordinary polynomial output qualifies.

**Theorem.** There exist $\epsilon>0$, $m_0$, $X_*$ depending only on the fixed data such that for $m\ge m_0,\ X_0\ge X_*$,
$$
 \left|\alpha-\sum_{0\le i<m,l} n_{i,l}^{-2}\right|>X_m^{-\delta}
 \tag{2}
$$
for every real algebraic $\alpha$ of degree at most s and naive height at most $X_0^C$.

The higher-order example has $\chi=z^3-z^2-2z+1$, irreducible by the rational root test; its three roots lie in $(-1.5,-1),(0,0.5),(1.5,2)$ by substitution. It permits, for example, $R_i=(z y^2+b_i)/(x+c_i)$ in variables $(x,y,z)$ whenever the independent numerical hypotheses hold. No existence of an integer trajectory for arbitrary chosen functions is inferred. An example of a **nonbirational** allowed rational function for these weights is $R_i=(z y^2 x+1)/(x^2+1)$.

## 2. The arithmetic extraction in either dimension

Suppose (2) fails, with $m,X_0\to\infty,\epsilon\to0$. Recenter at the middle row of each block. By the diagonal selection of [R5-X §4.1](../../round5/r5-X/report.md) or [R83-X §3](../../round83/r83-X/report.md) obtain a two-sided limiting array of supports, log ratios $\rho_i=\lim\log X_{i+1}/\log X_i$, and an ordered coefficient field K. In detail take subsequences so discrete data stabilize and every fixed rational polynomial expression in finitely many coefficient sequences has eventual constant sign (allowing identically zero). Quotient by eventual zero and take fractions. Every nonzero fixed field element specializes with numerator and denominator bounded by $X_i^{o(1)}$ for any fixed offset i. Thus also its absolute value is bounded below by a reciprocal subpower.

In the exchange case $\rho_{i+1}=d_i-1/\rho_i$ since the leading rational coefficient has subpower size in both directions. All $\rho_i$ are irrational: from a reduced rational $p'/q'>1$ the previous ratio would have strictly smaller positive reduced numerator $q'$, indefinitely. Their closure avoids rationals by the same argument on recentered limits. In the higher-order case $\rho_i=\lambda$ by (1). At cut i use independent variables $\mathbf x=(x_0,\ldots,x_{k-1})$, inverse coordinates $U_j=1/x_j$, weighted by
$$ p_i=(1,\rho_i) \ \text{or}\ p_i=p $$
respectively. In either case exponent weights of bounded integer vectors are uniformly separated, since the weight coordinates admit no rational linear relation, also at limit slopes. Each output has numerical leading growth weight at least $\delta$ by the actual root bound and the subpower coefficient property.

Write $G_i(\mathbf x)=(x_1,\ldots,x_{k-1},R_i(\mathbf x))$, $S_i=\sum_l Q_{i,l}^{-2}$. The formal weighted sum
$$ f_i=S_i+S_{i+1}\circ G_i+S_{i+2}\circ G_{i+1}\circ G_i+\cdots $$
exists and its exponents satisfy $|v|_1\le K_0\,p_i\cdot v$ with positive weight, uniformly in i. Here as before only finitely many terms below each weight bound are allowed. For details let $e_h$ be the growing-variable leading exponent vector of the state at distance h, initialized at the ordinary coordinate vectors. For exchanges $e_{h+2}=d_{i+h}e_{h+1}-e_h$, and $v_h=p_i\cdot e_h$ has ratio $\rho_{i+h}$. The two coordinates are bounded by $O_\gamma(v_h)$: from $h=1$ the second is positive and at least the magnitude of the nonpositive first, by the recurrence. For higher order $e_{h+k}=\sum a_j e_{h+j}$; $v_h=\lambda^h$, and $|e_h|_1=O(\lambda^h)$ by the distinct roots of the irreducible polynomial and strict dominance. Thus every non-leading monomial difference in a row, oriented to give positive inverse-coordinate weight, has norm $O(v_h)$ and weight $\gg v_h$, by bounded supports and the slope separation. Factoring each new state as scalar times leading monomial times a unit, products and geometric inversions of units add such corrections and preserve the cone. The starting exponents from an inverse square have weight at least $2\delta v_h$ and norm $O(v_h)$. This proves the asserted support and convergence, including for ratios of polynomials.

We include the dimension and height details to specify uniformity in k. All actual roots in sufficiently late blocks are at most $X_i^{B}$ for some fixed B: clear negative powers and the bounded number of coefficient denominators, evaluating at the k integers bounded by $X_i^{D^{k-1}}$. At any fixed centered cut the inverse coordinates and numerical remainder after subtracting earlier rows from $\alpha$ have a common algebraic-integer clearer of size at most $X_i^{A+o(1)}$ with
$$ A=\sum_{j=0}^{k-1}D^j+\frac{2DB}{\gamma-1}. $$
Use the product of the k coordinates, earlier squared roots, and the leading coefficient of the minimal polynomial of $\alpha$. The original first state to power C is a subpower at this cut. All conjugate remainders are bounded by $X_i^{o(1)}$ by the polynomial root bound and geometric state growth.

Fix $T>(k+1)sA+1$. There is a nonzero polynomial $H(\mathbf U,Z)$ over K of individual degrees at most E killing all terms through weight $TE$ of $H(\mathbf U,f_i)$: the support cone gives $O((TE)^k)$ equations against $(E+1)^{k+1}$ unknowns for a common sufficiently large fixed E. The coordinate vectors can be included in the cone. If the result has first weight $b>TE$, replace $f_i$ by fixed J rows with $2\delta\gamma^J>b$. The first monomial is unchanged. This finite expression is rational and specializes to absolute size $X_i^{-b+o(1)}$ by dominance of the unique least monomial of numerator and denominator. Replacing the J-row sum by the actual remainder changes H by a smaller fixed power, since the remaining rows cost $O(X_{i+J}^{-2\delta})$, the alleged error uses a receding right endpoint, and the derivative in Z is bounded on the relevant real inputs by $X_i^{o(1)}$. Clearing to power $(k+1)E$ of the common clearer, plus a subpower coefficient denominator, gives a nonzero algebraic integer. Its norm implies $b\le(k+1)EsA$, impossible. Thus all $f_i$ are algebraic with equations of uniformly bounded individual degrees.


## 3. A rational trace even if the map has no rational inverse

Substitution by $G_i$ multiplies the least weights at cut $i+1$ by $\rho_i$ and takes nonzero rational functions to nonzero rational functions: distinct monomials have distinct weights, and the leading state weights are exactly $\rho_i p_{i+1}$. This justifies passage from finite rows to $f_i=S_i+f_{i+1}\circ G_i$. If $P_i$ now denotes the monic minimal polynomial of $f_i$ over $K(\mathbf x)$, substitution and translation give
$$ P_i(Z)\mid (P_{i+1}\circ G_i)(Z-S_i). $$
Consequently the degrees in Z are nondecreasing and bounded by E. On a right half-line they are constant, so the two monic polynomials are identical there. Taking minus the penultimate coefficient divided by this degree gives rational functions $F_i$ satisfying
$$ F_i=S_i+F_{i+1}\circ G_i .\tag{3}$$
Their numerator and denominator degrees in the state variables are uniformly bounded by Gauss's lemma applied to the bounded equations H, then clearing the inverse variables. We will use (3) **only** along finite intervals inside this half-line. In the exchange case the substitutions are birational, but no such claim is made for a general higher-order map.

## 4. A bridge of pole orders

Use a long segment of $2N$ steps inside that half-line, writing the offsets within it as $-N,\ldots,N$. Its midpoint index can move with N. We construct positive weights $b_j$ through both endpoint state vectors $(b_j,\ldots,b_{j+k-1})$ and every intermediate state. The recurrence below uses the local indexing.

**Exchange.** Set $b_0=b_1=1$ and use $b_{j+2}=d_j b_{j+1}-b_j$ in both directions. All weights are at least 1, nondecreasing outwards from the middle, and all adjacent ratios belong to $[1/D,D]$. Consecutive 2's among the $d_j$ have bounded run length: iterating $v\mapsto2-1/v$ on $v>1$ replaces $1/(v-1)$ by $1+1/(v-1)$, whereas all $\rho_i$ are at least $\gamma$. Thus a degree at least 3 regularly resets the outward ratio to at least 2 and both ends grow at least geometrically in N up to constants. Every subsequential limit of the outward ratios far from the middle is irrational. In fact arbitrarily far out the ratio and each fixed number of its predecessors are bounded, bounded away from 1 by the reset property, and obey the same recursion. A subsequence with all predecessors converging gives the impossible backwards numerator descent if the limiting ratio is rational. This argument does not require anything **beyond** the chosen endpoints.

**Higher-order.** Set $b_j=\lambda^j+\mu^j$ for every j of the segment, including the extra k-state coordinates. These obey the leading recurrence and are at least 1. The endpoint vectors divided by their first entries approach q and p respectively, and both first entries tend to infinity. The irreducibility of $\chi$ excludes any bounded nonzero integer relation on either limiting vector.

In particular in both profiles, writing $\mathbf b$ for either endpoint vector, for each fixed $H>0$ one has
$$
 \min_{0<|v|_1\le H,\ v\in\mathbb Z^k}|v\cdot\mathbf b|\longrightarrow\infty. \tag{4}
$$

## 5. The two ends cannot pay for the middle

Take independent positive indeterminates $z_0,\ldots,z_{k-1}$ over the ordered field K (choose any extending order making them positive). At the left end start the state with entries $z_l t^{-b_{-N+l}}$, for a positive infinitesimal t. It suffices to work with finite ratios of sums of real powers of t and use the least exponent as order. Iterate the actual rational maps over this field from left to right.

At every cut the j-th scalar state has order $-b_j$. Its leading coefficient is a nonzero element of K times a Laurent monomial in the z's. The leading exponent vectors of every k consecutive scalar states are independent over the rationals. This follows inductively from the winning monomials in the maps: exchange uses just the leading powers of one variable and the preceding inverse, and higher order uses the specified common winning monomial at the two rays. The exponent transition on the k consecutive coefficient vectors is the corresponding companion matrix, with nonzero determinant ($a_0\ne0$ in higher order). In particular at all ties in an output the different monomials still have different leading z-monomials, so the top weight cannot vanish. The same applies to any nonzero rational numerator or denominator that occurs.

The right side of the telescope of (3),
$$
 F_{-N}(\mathbf x_{-N})-F_N(\mathbf x_N)
     =\sum_{j=-N}^{N-1} S_j(\mathbf x_j), \tag{5}
$$
has strictly positive order **bounded above by an absolute constant for this array**, independently of N. Each summand is a reciprocal square of strictly positive growth weight, by the output hypotheses and §4. There is no cancellation of terms of least order, since the leading coefficients are squares in an ordered field. And the central row has bounded weights and bounded exponents, providing the upper bound. The use of ordered-field signs does not depend on actual positivity along intermediate nonnumeric branches.

Consider instead the two endpoints on the left side. By (4) and the fixed degree bound, each nonzero endpoint rational function has a unique leading monomial in the numerator and in the denominator separately. If their exponent difference is zero, the quotient is a constant in K **plus an error of order tending to infinity**, not merely a quotient with constant leading coefficient. Indeed after subtracting the constant all tied leading monomials cancel in the same endpoint coordinates, and every remaining monomial falls behind by a gap tending to infinity by (4). This reasoning is unaffected by lower-order series corrections in the coordinates themselves. If the exponent difference is nonzero the absolute order tends to infinity on those instances.

There cannot be a cancellation between two endpoint poles. To verify this even with the *moving* center, let $u,v$ be the bounded nonzero integer exponent differences at left and right respectively. Equal leading Laurent monomials in the independent z variables would require
$$ u=M^t v ,$$
where M is the product of the $2N$ companion matrices transporting the leading exponents from left to right, and $M^t$ its transpose. But for the actual forward growth vectors of §2, $M p_{-N}=(\prod_{j=-N}^{N-1}\rho_j)p_N$. Hence
$$ |u\cdot p_{-N}|=\left(\prod_{j=-N}^{N-1}\rho_j\right)|v\cdot p_N| .$$
The left side is bounded; the right side diverges by uniform irrational separation and $\rho_j\ge\gamma$. Thus even if pole orders coincide their leading z-monomials cannot coincide. A pole at just one end is likewise impossible by (5).

It follows that the left side is a constant plus an error of order tending to infinity, including the possibility of zero at one or both ends. The constant must vanish by the positive order on the right. This contradicts its uniformly bounded order, proving (2).

## 6. Consequences and scope

For exchanges take $\gamma=4/3,\ k=2,\ \delta=1/D$ to recover [R5-X Theorem B](../../round5/r5-X/report.md) without markers. There the block ends at $X_m$ rather than $X_{m+1}$ and its last row only uses $X_{m-1},X_m$ without supplying a next exchange. Drop that row before extracting the limiting array: its $O_D(X_{m-1}^{-2/D})$ contribution and the alleged $X_m^{-1/D}$ error are together $o(X_{m-1}^{-1/D})$. One can then apply (2) with $m-1$ rows. The nonzero constant-term hypothesis on the exchange is not needed. The same finite-block application and algebraic separation consequences use the original heights as in [R5-X §5](../../round5/r5-X/report.md); no approximation exponent is computed here.

More generally, for the higher-order profile the result excludes arbitrarily long late greedy blocks with the indicated arithmetical controls, log ratios tending to $\lambda$ and subpower coefficient heights. Indeed the incoming rational remainder has denominator bounded by a fixed power of its first root by backward summation, as in [R83-X §1](../../round83/r83-X/report.md). The first root in the block is at most a fixed power of its first state; drop the last row if needed to bound the true remainder after the shorter block. This applies even when no term of the output has any real zero.

**Boundary.** No representation theorem for general greedy roots has been proved. In particular (2) does not apply merely from knowledge of a limiting log ratio or a tropical recurrence: the *exact* rational state and output functions, with their coefficient-height constraints, are essential. This is not a decision of Erdős #282.

**Checks.** Run python3 -B audit.py here with assertions enabled. This checks the discrete bridge and leading-vector rules independently of the asymptotic and field arguments.

