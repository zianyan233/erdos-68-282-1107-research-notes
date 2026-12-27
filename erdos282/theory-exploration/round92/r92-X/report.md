SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


# R92-X | An integer linking four ordinary roots and three square remainders

**Unconditional local arithmetic for the original square-greedy problem.** No polynomial parametrization, height conjecture or typicality assumption. A growth hypothesis is needed for the orbit consequence. The argument continues the exact two divisions of [R7-X §5](../../round7/r7-X/report.md) by combining successive divisions *before* estimating the error. This is not a solution of Erdős #282.

## 1. The local statement

Take four consecutive ordinary roots $n,m,z,w$ on a positive rational trajectory. Require only that the **first three** incoming remainders are rational squares,
$$
 R=(a/b)^2,\qquad R'=(a'/b')^2,\qquad R''=(a''/b'')^2
$$
in lowest terms. In particular $R'''=R''-z^{-2}>0$, but it need not be a square. The root w may terminate. Put
$$
 e=n-b/a,\qquad e'=m-b'/a',\qquad e''=z-b''/a'' .
$$
They lie in $(0,1)$. Define
$$ g=(n,b),\qquad H=(an/g-b/g,\ an/g+b/g)\in\{1,2\},\qquad
 u=\gcd\big(\sqrt{(an)^2-b^2}/g,\ g\big) .$$
Primes on these letters mean the same construction one step later; no derivative is taken. In particular $H'$ uses the second square transition.

**Theorem.** Suppose
$$
 a\le n^{0.504},\qquad m\ge n^{1.665},\qquad z\ge m^{1.665},\qquad w\ge z^{1.665}. \tag{1}
$$
Then as $n\to\infty$, for an explicitly specified **positive integer** I,
$$
 \boxed{\quad I=\frac{a^7 n^{15}}{2H^3 (H')^2 g^5 u^2 w^4}
                  +O(n^{-0.04}).\quad} \tag{2}
$$
The constants are absolute. Both intermediate root scales cancel. In particular
$$
 a^7\ge (2-o(1))H^3(H')^2 g^5u^2\, w^4/n^{15} .
$$
No fixed lower bound on $e''$ is assumed. Allowing it to be extremely small makes the nonvanishing argument below necessary.

**Consequence.** Let $\theta_*$ be the unique root in $(1.6662,1.6663)$ of
$$
 4\theta^3=15+7(1/(\theta-1)-1).
$$
On an infinite rational orbit with $n_{\rm next}\ge n^\theta$ eventually for some $\theta>\theta_*$, **only finitely many triples of consecutive rational-square remainders occur**. This applies in particular to eventual growth at least the $5/3$ power, even with no factor gain and without requiring all remainders to be squares. Indeed at a square cut $b^2$ divides the initial ordinary denominator times the product of all earlier squared roots. The backward geometric sum gives $a\le n^{1/(\theta-1)-1+o(1)}$ since $b>a(n-1)$. This implies the first bound of (1), but $w\ge n^{\theta^3}$ makes the main term of (2) tend to zero. The standard restart after a sufficiently late skip in the original windows is justified in [R80-X §1](../../round80/r80-X/report.md).

## 2. The two integer divisions, at both cuts

Write $d=an-b=ae$ and $v=\sqrt{(an)^2-b^2}$. Here v is integral since $R'$ is a rational square with the displayed integral square denominator $(bn)^2$. For $q=n/g,\ \ell=b/g$ we have $(aq,\ell)=1$. Then $g\mid v$, and $v/g$ is coprime to $q\ell$ by the Pythagorean identity. The primitive hypotenuse $aq$ is odd by reduction modulo 4, in particular a is odd. Consequently
$$ a'=v/(gu),\qquad b'=bn/(gu),\qquad u\mid g. $$
The two factors $aq-\ell,aq+\ell$ have product a square and gcd H. Divide each by H to get coprime squares $x^2,y^2$, $0<x<y$. Thus
$$
 d=gHx^2,\quad 2an-d=gHy^2,\quad
 u a'=Hxy,\qquad 4a u b'=gH^2(y^4-x^4). \tag{3}
$$
Also $(x,a)=1$ and $x^2+y^2\equiv0\bmod a$. With $d'=a'm-b'$ put
$$
 K=(4a u d'-gH^2x^4)/y=4aHxm-gH^2y^3,\qquad
 J=(K^2+g^2H^4x^6)/a .
$$
Both are integers: square $Ky\equiv -gH^2x^4\bmod a$ and cancel $x^2$. Moreover $H^2\mid K$ and $2H^3\mid J$: for $H=2$ the second divisibility follows since a is odd and both summands are divisible by 16; for $H=1$ x and y are odd so $K\equiv g\bmod 2$. Repeat at the next cut, using $d''=a''z-b''$ in $K'$. This uses no fourth square.

For positive e set
$$
 t=\frac{e x}{4e'y},\quad S=(4e'/e-x/y)^2.
$$
Then, directly from (3),
$$
 \frac xy=\sqrt{\frac e{2n-e}},\quad
 K=4Hxa e'(1-t),\qquad
 J=H(a^2/g)e^3(1+S).                                      \tag{4}
$$
Use $S'=(4e''/e'-x'/y')^2$ and the corresponding formula for $J'$.

## 3. Eliminate y before rounding

Introduce the integers
$$
 Z=4J'Hg'H'a x-K (g')^2 (H')^4(x')^4,\qquad
 I=\frac{4u^2 Z^2-JJ'g'H(H')^3 K x^3}{4H^4(H')^6}.        \tag{5}
$$
Indeed $H^2(H')^4\mid Z$ by the divisibilities just proved, which also suffice for the other term. Eliminating y from (3), the first definition of K and the definition of $J'$ gives
$$
 Z(x')^2=J'(g/u)H^3 x^5+K(K')^2.
$$
The integer Z is a cancellation between much larger quantities. Substituting (4) into (5) and using $d'=g'H'(x')^2$ gives exactly
$$
 Z=4H(H')^2 a(a')^2 x (e')^3 (t+S'),\qquad
 I=\frac{16a^7(2n-e)^2 e^3(e')^6}{H^3(H')^2g^5u^2}\,B ,
$$
$$
 B=(t+S')^2-t^2(1+S)(1+S')(1-t).                              \tag{6}
$$
For the last substitution use $a'=a\sqrt{e(2n-e)}/(gu)$.

There is a separate arithmetic obstruction to $I=0$. Indeed this would give $x^3\mid4u^2 Z^2$, in particular $x\mid2u Z$. But
$$
 (x,K)\le gH^2,\qquad (x,d')\le u,\qquad
 (x,Z)\le (x,K)(H')^2(x,d')^2 .
$$
The first follows from the second expression for K and $(x,y)=1$; the second from $x\mid u a'$ and $(a',d')=1$; the third uses the second term in the definition of Z, namely $-K(H')^2(d')^2$. Hence
$$ I=0 \quad\Longrightarrow\quad x\le32g^4 .                \tag{7}$$

## 4. Error estimate and the zero exception

For any strict ordinary choice n followed by m, the exact formula
$$ e=n\left(1-(1+n^2R')^{-1/2}\right) $$
gives, under (1),
$$ e=\frac{n^3}{2m^2}(1+O(n^{-1})),\qquad e\ll n^{-0.33}. \tag{8}$$
Apply the same to the next two choices (using the ordinary w cell, including equality). We have $a'\ll m^{0.504}$: indeed $a'=a n(n-e)/(gu(m-e'))$ and $1.665\cdot1.504>2.504$.

Now $e'\ll n^{-0.54945}$, so $a^2(e')^3=o(1)$. From (4) and $J\ge1$ we get $e\gg n^{-0.336}$: use $1\ll a^2(e^3+(e')^3)$, then use the upper bound on a. Consequently $S=o(1)$ and
$$
 g\ll n^{0.018},\quad x^2\gg1/(a e^2)\gg n^{0.156},\quad
 m\ll n^{1.668}.
$$
For the bound on x use $x^2=ae/(gH)$ and $J\ge1$ in (4). This contradicts (7) since $0.078>4\cdot0.018$. The same lower estimate for $e'$ applies at the next cut, $e'\gg m^{-0.336}$, since $a'\ll m^{0.504}$ and $e''\ll m^{-0.54945}$.

Here are explicit margins in (6):
$$
 t\ll n^{-0.434},\quad S\ll n^{-0.426},\quad S'\ll m^{-0.426}\ll n^{-0.709},\qquad
 a^7(2n-e)^2 e^3(e')^6\ll n^{1.242}.
$$
For example $x/y\ll n^{-0.665}$ and $e'/e\ll n^{-0.21345}$, and $1/e'\ll m^{0.336}\ll n^{0.560448}$. Expand B as $2tS'+O((S')^2+t^2(S+S'+t))$. These errors, even multiplied by the last displayed upper bound, are $O(n^{-0.05})$. Also
$$
 S'=16(e''/e')^2+O(m^{-0.878})
$$
by $x'/y'\ll m^{-0.665}$ and $e''/e'\ll m^{-0.21345}$. This costs even less. Substitution yields
$$
 I=\frac{128 a^7 (2n-e)^{3/2}e^{9/2}(e')^3(e'')^2}
           {H^3(H')^2g^5u^2}+O(n^{-0.05}).
$$
By (8), the three offset powers give $2^{-19/2}n^{27/2}/w^4$ times $1+O(n^{-1})$. Combining the factors gives (2); the main term is $O(n^{0.07})$ from (1), so this relative error is harmless. Nonvanishing and the nonnegative main term now imply eventual positivity.

## 5. Test and scope

Run **python3 -B verify.py** here. It finds actual rational-square triples by scanning positive rational inputs and taking ordinary choices independently, then checks the exact identities, divisibilities, the zero condition, and rational exponent budgets. Small examples do not test the asymptotic assertion. The result still permits infinitely many isolated square pairs, arbitrary nonsquare classes and slower growth. In particular it does not establish that the orbit of any rational input actually fails to terminate.

**Relation to the earlier local results.** The uncancelled elimination of y appears already in [R8-X (5)](../../round8/r8-X/report.md). That report excludes four consecutive square states under a weaker growth threshold, and [R9-X §B1](../../round9/r9-X/report.md) excludes three at the exact critical multiplicative regime. The gain here for **three** is the local integer (5), nonvanishing without a fourth square, the quantitative height law (2), and an exponent strictly below $5/3$ allowing approach from below; it does not supersede the four-state threshold.
