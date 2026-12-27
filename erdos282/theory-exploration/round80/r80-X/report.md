SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R80-X | A growing terminal-height exclusion on every denominator grid

**Strongest version: [product-shift refinement](boost.md).** The three moving-height conclusions in this report and its arithmetic appendices hold through $q^{(\log\log q)^{1/4}}$, with the same exception bounds. The body first proves the weaker $1/5$ version independently. The additional exact finite check is `python3 -B boost_test.py`.

**Paper theorem, not a solution of Erdős #282.** Use the distinct-root square greedy rule on the original windows $\mathcal I=[0,\pi^2/6-1)\cup[1,\pi^2/6)$. Write $N(x)$ for the last root of a finite expansion, 0 for the empty word, and $+\infty$ otherwise. As the integer q tends to infinity, even **without** imposing $(a,q)=1$,
$$
 \boxed{\#\{a:a/q\in\mathcal I,\ N(a/q)\le q^{(\log\log q)^{1/5}}\}
 \ll q\exp(-\sqrt{\log q}).} \tag{1}
$$
Also, for each fixed $C>0$ there exists $\eta_C>0$ such that
$$
 \boxed{\#\{a:a/q\in\mathcal I,\ N(a/q)\le q^C\}\ll_C q^{1-\eta_C}.} \tag{2}
$$
There is no primality, square-part, tail type or prefix length condition. In particular this is a quantitative height obstruction for the actual initial inputs, stronger than [R38](../../round38/r38-X/report.md)'s fixed-C little-oh estimate. It does not rule out universal termination at still greater heights.

A separate [inverse argument](inverse.md) develops the [initial proposal](candidate.md) and gives bounds on arbitrary fixed prefixes to the R77 row. The proof of (1) and (2) does **not** require that row, or any other classification of final roots. The change of method is important: begin on a dense band well before the sparse cells, split the original grid into progressions of a chosen length, and **reset** the length relative to the next height by conditioning on the current offset. The uniformity needed to iterate is proved below and in [mean.md](mean.md); it is not obtained by substituting a growing order into R38.

## 1. Transfer to an early ordinary band

Remove root 1 when present; this translates the two grids to the lower grid. Process roots $2,3,\ldots$ in order, taking each iff its inverse square fits the remainder. The remainder stays below the sum of all still available inverse squares: after a skip at j this follows from $j^{-2}<\sum_{i>j}i^{-2}$ for $j\ge2$ by integration. After any skip at or beyond 5, each later choice n is an ordinary ceiling, meaning that its pre-subtraction remainder S obeys
$$ n^{-2}\le S<(n-1)^{-2}.$$
Indeed the first such choice is ordinary, and the remainder after an ordinary $n\ge5$ is below $(n-1)^{-2}-n^{-2}< (n+1)^{-2}$. In particular a later root m following such an n satisfies
$$ m>n^{3/2}/2,\qquad n\le 2^{1/3}m^{2/3}+O(1). \tag{3}$$
The second bound uses the expansion of the exact difference.

Let $W(n)$ count possible taken prefixes ending at n, including the possibility of no skip yet at or beyond 5. Then $W(n)\ll n^2$. In fact before the first ordinary choice after such a skip, the choices from 5 onward are a consecutive run starting at 5; this costs $O(n)$ possibilities including the cases ending before a skip. Otherwise apply (3) to the preceding root, so
$$ W(n)\le Cn+\sum_{5\le j\le2^{1/3}n^{2/3}+O(1)}W(j).$$
The corresponding sum of $j^2$ is $(2/3+o(1))n^2$, closing the induction. Thus at most $O(M^2)$ prefixes can come **just before** an ordinary root of order M following such a skip: there are $O(M)$ initial-run options, or sum $W(j)$ through $O(M^{2/3})$ with the same bound.

Put $Z=\lfloor q^{1/10}\rfloor$. Discard starts taking 5 through Z without a skip, at cost $O(1+q/Z)$ since the residual after Z is below $1/Z$ and there are only eight patterns below 5. Words ending before a choice above Z cost $O(1+Z^3)$ by W. Among the rest, starts whose first root above Z exceeds $q^{1/5}$ cost $O((1+Z^3)(1+q^{3/5}))$: for each earlier prefix S is at most $4q^{-2/5}$ before that root. All these deletions cost $O(q^{9/10})$.

Use dyadic bands $M\le S^{-1/2}<2M$ at this crossing, $q^{1/10}/2\le M\le q^{1/5}$. For a possible prefix sum B, enlarge to the full band $S=a/q-B$ in counting future events. Write
$$
 T=q/M^2,\quad Y=M,\quad D=1,\quad R=Y^{2/3},\quad h_0=\lfloor T/R\rfloor .
$$
Split the a's into classes modulo $h_0$. On each class $a=a_*+h_0 w$, $X(w)=(a/q-B)^{-1/2}$ is admissible in [mean.md §3](mean.md): the real w length is $3T/(4h_0)\asymp R$, the nearest singularity is at distance at least $T/(4h_0)$, and the normalized second derivative is $(3/8)(h_0/q)^2 X^5\gg R^{-1/2}$ with ample margin. Enlarging to this interval introduces at most $O(T)$ test points across the classes. Hence a uniform exceptional proportion E on the progressions costs at most $O(q E\log q)$ across **all** bands, since at most $O(M^2)$ prefixes occur per band. No assumption on the distribution of the actual prefix cells is needed.

## 2. A single transition with uniform costs

Use the admissible class and integer $c_0$ of [mean.md §3](mean.md), increasing that absolute constant as necessary. Put
$$
 u=D+c_0,\quad Y=R^{D+1/2},\quad
 \nu=u^{-16/5},\quad \sigma=u^{-5},\quad H=\lfloor R^{1/(10^5 u^2)}\rfloor.
$$
Assume $\log R\ge u^{100}$. Test survival from $X(a)$ on the integers of its interval I; write $n_I=\#(I\cap\mathbb Z)$. The first offset is $\theta(a)=\lceil X(a)\rceil-X(a)$. Offset zero is a termination. The next coordinate, when positive offset, is
$$
 \mathcal T(X)=X^{3/2}\theta^{-1/2}\frac{1+\theta/X}{\sqrt{2+\theta/X}}. \tag{4}
$$

First discard $\theta<2R^{-\sigma}$, costing $O(n_I R^{-\sigma})$ by (C) of mean.md (a tent majorant as below suffices). Group the remaining points according to dyadic ranges
$$
 M\le X(a)<2M,\qquad \delta\le\theta(a)<2\delta,\qquad R^{-\sigma}\le\delta\le1/2.
$$
There are $O(1+\log R)$ groups, since $M\asymp Y$. Set
$$
 u'=u^7,\quad D'=u'-c_0,\quad Y'=M^{3/2}\delta^{-1/2},
 \quad R'=(Y')^{1/(D'+1/2)},\quad L=\lfloor R'/200\rfloor .
$$
In particular
$$ u^{-7}\le \log R'/\log R\le 3u^{-6},\qquad Y\le Y'\le Y^2. \tag{5}$$
When applying the next stage we assume $\log R'\ge(u')^{100}$; this will be arranged simultaneously for all stages. The last stage only needs to test the first offset.

For $1\le h\le H$ form the centered fractional parts $c_i$ of $h^i X^{(i)}(a)/i!$, $1\le i\le D$. Mark $(a,h)$ if
$$
 -2\delta/R'\le c_1\le-\delta/R',\qquad |c_i|\le\delta (R')^{-2i}\quad(2\le i\le D).
$$
The **outer** mark uses $[-3,-1/2]$ instead of $[-2,-1]$ and doubles the later bounds. Write V for the volume of the original box. By (5), $V\ge R^{-5u^{-4}}$.

### Counting the marks

Outside $O(n_I R^{-\nu/4})$ exceptional a, each a has at least $2^{-D-1} H V$ marked shifts, and the **total** outer marks are at most $C^D n_I H V$ for an absolute C. Both counts apply to the full interval, before any restriction to the chosen group.

Indeed for each nonzero frequency vector $\mathbf l$ with $\max|l_i|\le H$, the mean square over a of the h-average of
$$
 e\left(\sum_{i=1}^D l_i h^i X^{(i)}(a)/i!\right)
$$
is at most $H^{-1}+R^{-\nu}$. Expand the square and use (C) off the diagonal: $l_i(h^i-\tilde h^i)$ give a nonzero integer vector with maximum magnitude at most $2H^{D+1}\le R^{1/(1000u)}$. No bound for a single fixed a is being presumed.

On each side of a box use a triangular tent, height one, supported on the side and linear from center to either endpoint. For width b its integral is $b/2$, the sum of absolute Fourier coefficients is one and the tail beyond H is $O(1/(bH))$ by the squared sinc formula. Such tents minorize the box; twice a tent of twice the width majorizes each side, on the circle. For the product minorant or majorant the mean absolute deviation of its h-average from its integral is at most
$$
 C^D\left((H^{-1}+R^{-\nu})^{1/2}+D/(VH)\right)\le R^{-\nu/3}.
$$
This uses Cauchy and the bound just proved, with the product Fourier tails discarded absolutely. Since $5u^{-4}=o(\nu)$, Markov gives the stated exceptions and the majorant gives the total. The single-coordinate offset deletion above uses the same majorant with (C) directly.


### Moving back and lifting the ceiling

Discard a within $2HL$ of an endpoint, costing $O(n_I R^{-1/2})$. For each remaining target point a with mark h and each $1\le j\le L$, put $w=a-jh$. On the variable z use
$$
 P(z)=\lceil X(a)\rceil+
 \sum_{i=1}^D (h^i\alpha_i(a)-c_i)(z-j)^i,\qquad
 \alpha_i=X^{(i)}/i!,\qquad D_w(z)=P(z)-X(w+hz).
$$
P has integer coefficients. On $|z|\le R'/20$,
$$
 D_w(z)=\theta(a)-\sum_{i=1}^D c_i(z-j)^i+O(R^{-1/3}). \tag{6}
$$
Indeed the Cauchy remainder is bounded by $\exp(O(D))R^{-1/2}(H R')^{D+1}\le R^{-1/3}$. Its Taylor coefficients at zero of orders $i\le D$ are at most $R^{-1/3}(20/R')^i$ in magnitude, and the same argument bounds the derivative on the smaller real segment. The terms of order at least two in the marked sum contribute $O(\delta/(R')^2)$ and their derivatives $O(\delta/(R')^3)$. Thus $D_w$ increases strictly on $[0,j]$ and
$$ 0.9\delta\le D_w(0)\le D_w(j)=\theta(a)<1 .$$
The negative sign selected for $c_1$ avoids losing the points very near offset one.

It follows that $P(0)=\lceil X(w)\rceil$. The coefficients
$$
 h^i\alpha_i(w)-[z^i]P(z)
 =\sum_{l=i}^D {l\choose i} c_l(-j)^{l-i}
   +O(R^{-1/3}(20/R')^i)
$$
are in the outer mark ranges. Indeed terms with $l>i$ are $O(2^D\delta (R')^{-2i-1})$ for $i\ge2$, and $O(2^D\delta(R')^{-3})$ for $i=1$. In particular all are centered, so $(w,h)$ determines P uniquely, independently of the target j. This is necessary for counting back.

### The next admissible phase

Use any resulting $(w,h)$ with its P. For $v=z/R'$ in $|v|\le1/20$, write
$$
 D_w(R'v)/\delta=t+\xi v+O(1/R'),\qquad
 0.9\le t\le2,\quad 1/2\le\xi\le3 .
$$
This follows by expanding at w with the outer mark and using (6)'s remainder estimate there. Also $X(w+hR'v)/X(w)=1+O(R^{-1/2})$ by the original holomorphic bound. Put $X_*(z)=X(w+hz)$ and
$$
 X'(z)=X_*(z)^{3/2}D_w(z)^{-1/2}
       \frac{1+D_w(z)/X_*(z)}{\sqrt{2+D_w(z)/X_*(z)}} .
$$
Here the prime denotes a **new phase**, not differentiation. Take the holomorphic branches positive on the real segment. At the target integer j, $X'(j)$ is exactly (4) since $P(j)=\lceil X(a)\rceil$. We need not claim P is the ceiling at all other integers in the progression.

Uniformly on the stated complex disk,
$$
 X'(R'v)/Y'=B(t+\xi v)^{-1/2}+O((R')^{-1}),\qquad
 B=2^{-1/2}(X(w)/M)^{3/2}\in[0.65,2.1].
$$
Thus on $[1,L]$ it obeys the real bounds and the neighborhood bound for admissibility. At every real $v\in[1/R',L/R']$, the model's Taylor coefficient of order $m=D'+1$ has magnitude
$$
 B\,4^{-m}{2m\choose m}\xi^m(t+\xi v)^{-m-1/2}\ge 100^{-m-1}.
$$
The error coefficient is at most $O(30^m/R')$ by Cauchy, negligible since $\log R'\ge(u')^{100}$. Scaling from v to z yields the required lower bound $1000^{-D'-2}(R')^{-1/2}$. This proves admissibility with the same constants, with no derivative order dependence left implicit in an induction hypothesis.

### The comparison of weights

Let E be a uniform upper bound on the exceptional fraction for termination within the next $r-1$ choices in each new phase. Every remaining target terminating within r choices contributes at least $2^{-D-1} H V L$ triples $(a,h,j)$ in its group. They map injectively to $(w,h,j)$, with outer-marked $(w,h)$ and at most $E L$ admissible exceptional j per resulting pair by the preceding paragraphs. We count only pairs that actually arise; bounding their number by the total outer-mark count is an upper bound. Dividing, and paying for the groups and exceptional sets, gives a bound on the exceptional proportion at this stage:
$$
 E_r\le \exp(O(u))(1+\log R)\,(R^{-\sigma}+E),\quad
 E_1\ll R^{-\sigma}. \tag{7}
$$
For $E_1$ simply use the first-offset deletion. The constants in (7) are absolute. This upper-bound argument needs neither independence of actual offsets nor a lower discrepancy estimate for an iterated system.

## 3. Number of stages and the final count

Take $u_0=1+c_0$, $u_{j+1}=u_j^7$. For a positive integer r with $u_{r-1}\le(\log q)^{1/500}$, test r choices at levels $0,\ldots,r-1$. At every such level (5) and the initial M range give
$$
 \frac{\log q}{20u_j}\le\log R_j\le 2^j\log q .
$$
In particular $\log R_j\ge u_j^{100}$ for all sufficiently large q, uniformly, as required. The logarithm of the product of prefactors in (7) is $O(\sum_{j<r}(u_j+j+\log\log q))$. Since $r=O(1+\log\log\log q)$ this is negligible compared with $\log q/(20u_{r-1}^6)$. The same holds for the band summation and the sum over stages. Including the $O(q^{9/10})$ initial deletions, the number failing to survive the r choices is therefore
$$
 \ll q\exp\!\left(-\frac{\log q}{100u_{r-1}^6}\right). \tag{8}
$$

On survival, (3) gives a further root at least $4(Z/4)^{(3/2)^r}$ (or equivalently use the first root above Z as the first term of the recursion). For fixed C choose r sufficiently large; (8) gives (2). Taking the **largest** allowed r gives
$$
 (3/2)^r\asymp(\log\log q)^{\log(3/2)/\log 7},\qquad
 \log(3/2)/\log 7>1/5
$$
because $(3/2)^5>7$. The further root is then above the threshold in (1), and (8) implies (1).

**Quantifier boundary.** The proof controls a growing number of steps, but the order parameter grows from u to $u^7$ each time. At a fixed q we cannot indefinitely subdivide the same finite sample of integers. No bound here excludes a terminal height larger than the one in (1) for every input. The accompanying checks are finite audits of identities, not proofs of the asymptotic claims.


## 4. Additional unrestricted-tail consequences and audits

* [Denominator retention](overlap.md): outside $O(q(\log q)^{-1/4})$ starts, at all cuts from roots $q^{1/10}$ through the first beyond the height in (1), the actual gross denominator cancellation $qP^2/B$ is at most $\exp(\sqrt{\log q})$. Almost all prefix factors must occur again in **any** finite continuation, in the divisibility sense of that appendix.
* [Joint residues](joint.md): the early-band progression argument also transports the original integer label and the growing list of ceilings modulo any specified $d\le\exp((\log q)^{3/4})$. This gives private prime witnesses for all tested states and for roots above the entrance threshold, forcing at least two late returns per root witness if termination occurs.
* Reproduction, from this directory with assertions enabled: run `python3 -B step.py`, `python3 -B audit.py`, `python3 -B matching.py`, `python3 -B retention.py`, and `python3 -B joint_test.py`. These check the single-step inverse budget, finite moment and marked-polynomial identities, simultaneous matching recovery, integer resultant and cancellation identities, and residue masks. They do not verify the asymptotic theorems or the original conjecture.

