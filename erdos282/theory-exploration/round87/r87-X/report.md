SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


# R87-X | Finite rigidity: the actual rational remainders, not just limiting traces

**Paper result.** Work with the original square greedy rule once the ordinary choices begin. There is a finite price for arbitrary row changes in one-parameter recipes. Except for a bounded number of final rows, the **numerical remainders themselves** along a low-height rational block lie on rational functions over $\mathbb Q$ satisfying all the subtraction identities identically. No infinite limiting field is needed. A product bound on the state degrees then forces **actual** exact halvings. This still requires an arithmetic description of the roots, so it does not solve Erdős #282.

## 1. Setup and statements

Fix an integer $D\ge2$ and $C>0$. Take positive integers $x_0,\ldots,x_m$ and rational polynomials
$$ x_{i+1}=T_i(x_i),\qquad n_{i,j}=Q_{i,j}(x_i),\qquad
 0\le i<m,\quad 1\le j\le k_i\le D ,$$
where $2\le d_i=\deg T_i\le D$, $1\le\deg Q_{i,j}\le D$, and each coefficient in a row has multiplicative height at most $x_i^\epsilon$. Assume these are actual positive integer roots, in row order, on an ordinary greedy block from a positive rational remainder of height $\le x_0^C$. Thus before each root n the current value R satisfies $n^{-2}\le R<(n-1)^{-2}$, and the subtraction is exactly $n^{-2}$. The very last subtraction may terminate. No subsequent digit or terminal height need be given.

**Theorem.** For sufficiently small fixed $\epsilon>0$ and sufficiently large $x_0$, depending only on $D,C$, there are constants $K,H$ depending only on $D,C$ with the following conclusions. We may assume $m>K$. Write $l=m-K$, $S_i=\sum_{j=1}^{k_i} Q_{i,j}^{-2}$, and let $R_i$ be the true incoming remainder of row i.

1. There are rational functions $F_i\in\mathbb Q(t)$ for $0\le i\le l$ of bounded degree with coefficient heights $x_i^{O_{D,C}(\epsilon)}$ up to fixed factors, such that
$$
 R_i=F_i(x_i),\qquad F_i(t)=S_i(t)+F_{i+1}(T_i(t))\quad(0\le i<l).
 \tag{1}
$$
Also $R_l=F_l(x_l)$. Subtracting any partial row costs gives the same representation within the row, of reduced denominator degree at most H.
2. Put $N=\sum_{i<l}k_i$. At an actual edge from n to the next root $n'$ put $h=\sqrt{n^2-1/R}$ for the pre-n remainder R. Call that edge Dbl if h is rational and
$$ n'=n^2/h-h/2 .$$
This is exactly D of [R20-X](../../round20/r20-X/report.md). Let B count the non-Dbl edges starting at the first N roots (the last one leads into row l). Then
$$
 \boxed{\ \prod_{i<l} d_i\ \le\ H\,2^N
       \left(1-\frac1{2H}\right)^{\max(0,(B-2)/3)}.\ } \tag{2}
$$
The same inequality applies to a contiguous subblock of the retained rows, counting its own N and B.

In particular if $d_i\ge2^{k_i}$ in each row there are only boundedly many exceptional edges. Even a uniform positive lower bound on $\prod_{i<j}d_i/2^{\sum_{i<j}k_i}$ for an infinite description would be impossible on a rational orbit. Every Dbl edge halves a positive even integer, so an infinite eventual run is impossible. The coefficients may vary, without a real compactness rule or common support.

For a fixed rational orbit, the incoming height condition is automatic after increasing C in terms of D. Indeed the incoming denominator is at most $n^{4+o(1)}$ for a late ordinary root n by backward geometric log summation from $n_{\rm next}>n^{3/2}/2$, and $n\le x_0^{D+1}$. Thus on any infinite description with $x_i\to\infty$ and the prescribed low-height controls eventually, a rational seed forces
$$ \prod_{i<j}d_i/2^{\sum_{i<j}k_i}\longrightarrow0 .$$
Here it is enough to fix any sufficiently late starting row and apply (2) to longer and longer blocks with K extra rows. The result does not assert an exponential rate in j; B could grow very slowly.

## 2. Uniform finite height conventions

An expression of fixed size obtained by rational arithmetic from quantities of heights $\le x_i^{O(\epsilon)}$ has height $\le c x_i^{c'\epsilon}$ with constants depending only on its size and the fixed data. The same holds for the coefficients of any bounded number of fixed-degree polynomial operations, determinants, and solutions of consistent linear systems of bounded size obtained by choosing nonsingular minors. All denominators here are nonzero at the uses in question. At fixed degree, a nonzero polynomial of such coefficient heights has no root at $x_i$ for sufficiently small $\epsilon$ and large $x_i$ by the elementary root bound. A nonzero rational function with such data has absolute value at $x_i$ of order $x_i^{a+O(\epsilon)}$ up to fixed factors, where a is its growth degree at infinity. To see this compare each lower term to the leading term, including the lower bound for that coefficient.

We also use the corresponding factor-height assertion for polynomials in t,Z with bounded individual degrees. Clear denominators, take primitive integral factors by Gauss's lemma and substitute $Z=t^{E+1}$ for a bound E on the t-degree of the full polynomial. The coefficients of each factor are read without collisions. Each univariate integral factor has leading coefficient bounded by that of the product and roots bounded by 1 plus the maximum absolute product coefficient, so the assertion follows by expanding the elementary symmetric functions. Fixed factors and finitely many exponents $O_{D,C}(\epsilon)$ will be absorbed by choosing $\epsilon$ sufficiently small after fixing the degree bounds below.

By leading-term dominance, uniformly,
$$ x_i^{3/2}\le x_{i+1}\le x_i^{D+1},\qquad
 x_i^{3/4}\le n_{i,j}\le x_i^{D+1}.$$
So the height of $R_i$ is at most $x_i^{A}$ for $A=C+4D(D+1)+1$: multiply the earlier squared roots and the entrance denominator, using $\sum_{a<i}\log x_a\le 2\log x_i$. The ordinary cell gives $0<R_i\le x_i^{-1}$ for every tested row i if $x_0$ is large. This bound does not need any missing digit after the block.

## 3. Exact annihilators at each numerical point

Choose an integer $E>A+3$, $B_0=(E+1)^2-1$, and a fixed J with $(3/2)^J>B_0+2$. At a cut $i$ with $i+J<m$, let $G_i(t)$ be the sum of the first J row costs from that cut, composing with the actual intervening polynomials. It is rational of bounded degree with coefficients of heights $x_i^{O(\epsilon)}$ up to fixed factors: any state up through $i+J$ is at most $x_i^{(D+1)^J}$. It vanishes at infinity. The difference between $R_i$ and $G_i(x_i)$ equals $R_{i+J}\le x_i^{-(3/2)^J}$.

Choose a nonzero polynomial $H_i(U,Z)$ over $\mathbb Q$ of individual degrees at most E for which
$$ H_i(1/t,G_i(t))=O(t^{-B_0}) \quad \text{at infinity}.$$
Indeed killing the coefficients of orders 0 through $B_0-1$ imposes at most $B_0$ equations on $(E+1)^2$ unknowns. The Laurent coefficients through this fixed order have small height as in §2, by formal division. Choose the solution by minors. At $t=x_i$ the rational expression is either identically zero or has size $\ll x_i^{-B_0+O(\epsilon)}$ by §2. Substituting the actual $R_i$ gives the same bound by the derivative in Z on bounded real inputs. But a nonzero $H_i(1/x_i,R_i)$ has magnitude $\gg x_i^{-(A+1)E-O(\epsilon)}$, by clearing the numerical denominators and the coefficient denominators. Since $B_0>(A+1)E$, the value is exactly zero.

Choose a primitive irreducible factor $P_i(t,Z)$ of $t^E H_i(1/t,Z)$ vanishing at $(x_i,R_i)$. It has small coefficient heights and both degrees at most E. No nonzero polynomial in t alone among these factors can vanish at $x_i$. Thus $e_i=\deg_Z P_i\ge1$, and its Z-leading coefficient is nonzero at the point as well. This is a direct finite construction, rather than a specialization of a limiting equation.

## 4. Adjacent resultants and the end of all higher-degree stretches

Use the actual identities for two successive numerical remainders. The polynomial $P_i(t,Z)$ and the polynomial obtained by clearing denominators of
$$ P_{i+1}\big(T_i(t),Z-S_i(t)\big) $$
have a common root at $t=x_i$, namely $Z=R_i$. Their resultant in Z is a polynomial in t of bounded degree with coefficient heights $\ll x_i^{O(\epsilon)}$. It vanishes at $x_i$ and hence vanishes identically by §2. After monic normalization in Z over $\mathbb Q(t)$, irreducibility gives
$$ \widehat P_i(t,Z)\mid
 \widehat P_{i+1}(T_i(t),Z-S_i(t)). \tag{3}$$
Thus $e_i\le e_{i+1}$ simultaneously at **all** constructed cuts.

On any stretch where $e_i=e$ is constant, (3) is equality. Write $U_i$ for minus the penultimate coefficient divided by e. Then $U_i=S_i+U_{i+1}\circ T_i$, and the centered monic equations obey
$$ \widehat P_i(t,Y+U_i(t))
 =\widehat P_{i+1}(T_i(t),Y+U_{i+1}(T_i(t))). $$
Each centered coefficient as a rational function of t has degree at most $E^2$: a common denominator is the e-th power of the Z-leading coefficient of $P_i$. If this stretch contains more than $\log_2(E^2)$ successive edges, every centered coefficient at its **rightmost** cut is constant. Otherwise composition back to the left would multiply its positive degree by at least 2 per edge. Multiplicativity here also follows by composing a Bézout identity for the reduced numerator and denominator with a polynomial.

At the rightmost point, this constant-coefficient equation has rational root $R_i-U_i(x_i)$. Since its translate is irreducible over $\mathbb Q(t)$ this forces $e=1$. Consequently the nondecreasing list of $e_i$ is 1 except possibly at the last $(E-1)(1+\lceil\log_2(E^2)\rceil)$ constructed cuts. Take
$$ K=J+1+(E-1)(1+\lceil\log_2(E^2)\rceil). $$
At all cuts through $l=m-K$ the monic equation is $Z-F_i(t)$ and (1) follows. In particular neither conjugate sheets nor an exceptional subsequence remain at these numerical points.


## 5. Pricing any failure of exact doubling

Within the retained rows subtract the prescribed partial sums from $F_i$, keeping the same variable t throughout each row. Relabel these rational functions $\mathcal F_a$ by the single digit index $0\le a\le N$, including the incoming function of row l as the final one. For a transition let $Q_a$ be the current polynomial root, $r_a=\deg Q_a$, and $V_a$ be the identity within a row or the polynomial $T_i$ at its last root. Write $v_a=\deg V_a$. We have
$$
 \mathcal F_a=Q_a^{-2}+\mathcal F_{a+1}\circ V_a .
$$
Each rational function has numerator and denominator degrees $\le H=E+2D^2$ and small coefficients after reduction. At the actual point its value lies in the ordinary pre-root cell, hence is of order $x_i^{-2r_a+O(\epsilon)}$ up to fixed factors. Section 2 forces its order at infinity to be exactly $2r_a$, since the order is integral. The same holds at the last cut using the first root in row l.

Let $h_a$ be the reduced denominator degree. Thus $2r_a\le h_a\le H$, and
$$ v_a h_{a+1}\le h_a+2r_a\le2 h_a . \tag{4}$$
Call an edge full if $v_a h_{a+1}=2h_a$. Each nonfull edge introduces the multiplicative factor at most $1-1/(2H)$ by integrality. Multiplying through and canceling the intermediate degrees gives (2) with exponent the number of nonfull edges.

Suppose the three consecutive edges $a,a+1,a+2$ are full. They have $h_j=2r_j$ at all three **input** cuts. Thus each $\mathcal F_j=1/B_j$ there with a polynomial denominator. At $j=a,a+1$ the next term $\mathcal F_{j+1}\circ V_j$ has order $2h_j=4r_j$ at infinity. Therefore
$$ c_j=Q_j^2-B_j $$
is a nonzero constant by the difference formula. It is positive at the actual point since these are strict steps. The third full edge supplies minimal denominator degree at input $a+2$; just two full edges do not by themselves give the second constant.

Writing $c=c_a,c'=c_{a+1}$, the transition now gives
$$
 (Q_{a+1}\circ V_a)^2=Q_a^4/c-Q_a^2+c'.
$$
Leading coefficients force $h=\sqrt c$ rational. Completing the square shows that the difference of the squares of the two nonconstant polynomials $Q_{a+1}\circ V_a$ and $Q_a^2/h-h/2$ is the constant $c'-c/4$. Such a constant must vanish by factoring the difference. Taking the positive sign at the actual point gives
$$ n'=n^2/h-h/2,\qquad h'=h/2. $$
Indeed $h^2=n^2-1/R<n^2$, and $n'>0$. The equation $h^2+2n'h-2n^2=0$ makes the rational h integral, then even by reduction modulo 2. This edge is Dbl in the literal numerical sense, not just in an asymptotic leading term.

Every non-Dbl edge apart from the last two therefore has a nonfull edge within the three starting there. If U is the number of nonfull edges, $B\le3U+2$. This proves the exponent in (2), also on subblocks.

## 6. One root and a quadratic map, and a useful allowance

With one linear polynomial root per row and every $d_i\ge2$, (4) reads $h_{a+1}\le(h_a+2)/2$. Thus after at most $\lceil\log_2 H\rceil+1$ retained rows every later denominator degree is 2. Every subsequent retained map has degree 2 and the first edge of every remaining triple is Dbl. In particular a long exact block with these data has a **single central run** of actual halvings, not just several runs with boundedly many interruptions. This includes $x_i=n_i$ with the succeeding roots given by moving polynomials of degree at least two and subpower coefficient heights.

Finally rational functions instead of polynomials in the scalar state are allowed whenever they have bounded ordinary degrees, the same coefficient control, positive **integral** values, and the stipulated growth degree at infinity. Polynomial division gives a quotient and a proper remainder of bounded coefficient heights as in §2. The proper part has size $\ll x_i^{-1+O(\epsilon)}$ at the state. The integer value minus the polynomial quotient has denominator $\ll x_i^{O(\epsilon)}$, so this difference must vanish. The remainder numerator itself then vanishes identically by the root bound. Only finitely many bounded-degree operations are used so the initial $\epsilon$ can be reduced accordingly.

**Checks and limit.** Run python3 -B audit.py in this directory. Exact finite examples of full edges show why using three, not just two, matters. The argument gives no polynomial law with the required height for arbitrary consecutive roots; high-height interpolation at a single state does not meet the hypotheses.

