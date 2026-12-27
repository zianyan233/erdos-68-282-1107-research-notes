SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R54-X | Two consecutive rounding tests with a fixed power saving

In [§4](report.md) one has $U=Q^{.5\pm .000001}$, $M=Q^{.75\pm .000001}$ for large Q. Throughout $[U,2U]$,
$$ X(u)=n\sqrt{a n^2/u-1},\qquad |X^{(j)}|\asymp_j M U^{-j}\quad(0\le j\le 22) .$$
Indeed $a n^2\asymp Q$ and after rescaling by U this is a constant multiple of $v^{-1/2}$ times a factor tending to one in every fixed derivative norm. We prove that at most $O(UQ^{-10^{-10}})$ integer u either have their first offset outside $[Q^{-.0001},1-Q^{-.0001}]$ or, with a good first offset, have their **next** offset at most $Q^{-.0001}$. This is a quantitative two-step modification of [R38](../../round38/r38-X/lifting.md); one cannot infer the fixed power directly from its subpower discrepancy.

## 1. One slope choice per block

The first bad set costs $O(UQ^{-.0001})$ by the second derivative arc estimate in [§2](report.md). Split the interval into blocks of $\lfloor Q^{.119}\rfloor$ consecutive integers (drop the final short block). Let $\beta=X'$ at the start of each. There is $1\le h\le Q^{.059}$ with $\|h\beta\|\le 2 Q^{-.059}$ by pigeonholing. Discard blocks for which **some** such h has $\|h\beta\|<Q^{-.060}$. Throughout such a block $\|h X'\|<2Q^{-.060}$, since the variation is $O(Q^{.059+.119}M/U^2)=O(Q^{-.071})$. For fixed h this condition holds at
$$ O((1+hM/U)(1+ Q^{-.060}U^2/(hM))) $$
integers, by monotonicity and the lower bound for $|X''|$. Summing over h costs $O(U Q^{-.001})$: in particular the integer endpoint losses are $O(Q^{.118}M/U+Q^{.059})$.

On each remaining block fix just one such h and an integer b nearest to $h\beta$. Split into progressions modulo h, then into pieces of $L=\lfloor Q^{.058}\rfloor$ consecutive progression points. Discarding all incomplete pieces costs a relative $O(Q^{-.002})$. No point is counted with several choices of slope. Let $u_*$ start a piece and $X_*(z)=X(u_*+hz)$, $0\le z\le L-1$. Put
$$ D(z)=\lceil X_*(0)\rceil+bz-X_*(z),\qquad \lambda=|h\beta-b|.$$
Then $|D'|\asymp\lambda\in[Q^{-.060},2Q^{-.059}]$ in the sense that the latter bounds are for $\lambda$, and the total drift is $O(Q^{-.001})$. If any point has good first offset, D stays between $\tfrac12 Q^{-.0001}$ and $1-\tfrac12 Q^{-.0001}$ **on the entire piece**. Indeed at that integer point its value modulo one is the offset; drift is smaller than half the margin, and $D(0)\in[0,1)$. Thus the linear integer polynomial gives the exact ceiling at all integer points there. Pieces with no good point need no second test.

## 2. A large derivative with no cancellation

On this real piece set
$$ Y(z)=X_*(z)^{3/2}D(z)^{-1/2}
 \frac{1+D(z)/X_*(z)}{\sqrt{2+D(z)/X_*(z)}} . $$
This gives the next inverse root at the integer points. With $D_0=D(0)$, for $j=21$ we have
$$
 |Y^{(j)}|\asymp M^{3/2}D_0^{-1/2}(\lambda/D_0)^j .
$$
To verify the lower bound as well as the upper, measure derivatives by the operator $(D_0/\lambda)d/dz$. In this scale $D/D_0=1+o(1)$ in value, its first derivative has modulus $1+o(1)$, and all derivatives of orders $r=2,\ldots,21$ are
$O_r(M(h/U)^r\lambda^{-r}D_0^{r-1})=o(1)$ since $.750001-2(.499999-.059-.060)<0$. Meanwhile $X_*/M$ is bounded above and away from zero, with derivatives of every positive order through 21 tending to zero. In the normalized 21st derivative only the term differentiating the inverse square root of $D/D_0$ via 21 first derivatives survives up to $o(1)$; its coefficient is nonzero.

## 3. Frequency estimate

For $1\le k\le Q^{.0001}$ let $F=k L^{21} M^{3/2} D_0^{-1/2}(\lambda/D_0)^{21}$. The stated bounds give
$$ Q^{1.081}< F < Q^{1.127},\qquad |(kY)^{(21)}|\asymp F/L^{21}. $$
Let $H=\lfloor L F^{-1/21}\rfloor$. The absolute sum of $\exp(2\pi i kY)$ divided by L, denoted E, satisfies
$$
 E^{2^{19}}\ll H^{-1}+F^{1/21}/L+F^{-1/21}.
$$
Indeed iterate the translated Cauchy estimate of [R35 §2](../../round35/r35-X/report.md) 19 times with this H, using Cauchy on each shift average. The remaining normalized sums have second derivative scale $F h_1\cdots h_{19}/L^{21}$ by repeated integration of a continuous derivative of fixed sign. The second derivative estimate and the averages of $h^{1/2}$ and $h^{-1/2}$ give the last two terms (respectively), with absolute constants depending only on the fixed order. This works on the shortened intersection intervals using L as the normalizing length. Since $.058-1.127/21>.004$, this yields $E\ll Q^{-7\cdot10^{-9}}$. Apply the squared geometric sum with length $\lfloor Q^{.0001}/10\rfloor$ on each piece to bound the proportion with $\|Y\|\le Q^{-.0001}$. Including all discarded points gives the asserted weaker exponent $10^{-10}$. This is an asymptotic estimate with no claim of a practical numerical onset.
