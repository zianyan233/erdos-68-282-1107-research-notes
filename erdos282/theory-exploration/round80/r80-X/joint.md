SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R80-X | Joint residues and private inert primes through a growing power

Use [the main theorem](report.md), $W=\log q$, $Z=\lfloor q^{1/10}\rfloor$, $H_*=q^{(\log\log q)^{1/5}}$. Here “through the cut” includes subtracting the first root **above** $H_*$. A state means a positive remainder, including the initial rational and the value after the cut.

**Claim.** On the two original square-greedy windows, outside $O(qW^{-1/100})$ inputs a/q, the cut is reached alive, and simultaneously:

* For each state through the cut, at least $(\log W)/100$ distinct primes $p\equiv3\bmod4$ in
$$ \exp(W^{0.55})<p\le\exp(W^{0.70}) \tag{1}$$
have order exactly one there, order zero at **every other** such state, and divide neither q nor any taken root through the cut.
* Every taken root greater than Z through the cut also has at least $(\log W)/100$ primes in (1) in that class, each dividing that root exactly once and no other such or earlier root, and not q. At this prime, the states through the cut have order zero before the subtraction and $-2$ afterwards.
* Thus the states together with those higher roots are independent modulo rational two-square norms and modulo every fixed power $d\ge2$, in the precise sense below. In any **finite** continuation, at least two later roots beyond the cut must be divisible by each root witness. They need not be distinct sets of return indices for different primes.

The claim is stronger in height than [R42](../../round42/r42-X/report.md), which uses each fixed power. The primes witnessing the **states** also constrain what can happen arbitrarily far beyond the cut: a state so witnessed cannot be the sum of one or two reciprocal squares. This does not exclude a longer continuation.

## 1. Local joint residue law

Use the initial band progressions and the parameters of [the main proof](report.md), testing r steps with $u_{r-1}\le W^{1/500}$, $u_{i+1}=u_i^7$. For a uniform integer w on one full initial progression, the vector
$$
 (w,n_1,\ldots,n_r)\bmod d,\qquad 1\le d\le \exp(W^{0.75}), \tag{2}
$$
has total variation distance at most $\exp(-W^{0.78})$ from uniform on $(\mathbb Z/d)^{r+1}$. Here $n_1$ is the ceiling at the test coordinate X(w), followed by ordinary iteration and zero padding after termination. The law holds for each specified d, not jointly for all moduli taken at once. It concerns the **full** progression, not an arbitrarily clipped first-crossing sample.

Here are details of the changes to the main proof. Write $\eta=\exp(-W^{0.8})$. Throughout, $\log R\ge W/(20u)$ and $u\le W^{1/500}$. Thus $\eta\gg R^{-\sigma}$, with a power margin in the logarithms. In [mean.md §3](mean.md) allow I to be as short as $\eta^2 R/2$ while retaining the same holomorphic neighborhood. This affects only the incomplete-block cost, now $O(L_0/(\eta^2 R))$ with block length $L_0\le R^{2/3}$, still negligible. The single multiplier $l/d$ for $1\le l\le H$ is allowed, even adding any real linear phase: the relevant Taylor degree $D+1$ is at least two, its top coefficient is unchanged by the linear term, and $1/d\ge R^{-1/(1000u)}$ fits the same coefficient margins. Hence
$$
 \Pr\{w\equiv b\bmod d,\ \lceil X(w)\rceil\equiv a\bmod d\}
 \le d^{-2}+O(\eta). \tag{3}
$$
Indeed use character orthogonality for w and a smoothed majorant for $X(w)/d$ in the circle interval $((a-1)/d,a/d]$. Expand by $\eta$ at the ends and convolve with the uniform interval of radius $\eta$. The nonconstant coefficients are $O(\min(1,1/(\eta l^2)))$ and the tail beyond H is $O(1/(\eta H))$. The zero-frequency cost uses the trivial residue count of w. The same proof without the w test gives $d^{-1}+O(\eta)$; ordinary offsets in any interval have upper probability at most its length plus $O(\eta)$.

For a transition discard $\theta<2\eta$, costing $O(\eta)$, and use dyadic groups as in the main proof. To handle possible group overlap we allow the bands $M\le X<2M$ to have $M=\tau 2^j$ for a common $1\le\tau<2$ at this stage. Keep $\delta$ dyadic as before. Use **only** shifts $h=dv\le H$, and in every coordinate mark $h^i\alpha_i/d$ modulo one in the original interval divided by d. The original inner volume V becomes $V_d=V/d^D\ge R^{-6u^{-4}}$, and the number of shifts $H_1=\lfloor H/d\rfloor\ge H^{4/5}$. All nonconstant coefficients of the ceiling polynomial are divisible by d. Off-diagonal mean squares work exactly as before with integral multipliers $l_i(h^i-\tilde h^i)/d$.

Use comparison length $L=\lfloor\eta^2 R'\rfloor$ and enlarge the inner sides for the outer mark by $\eta$ times their width at both ends. In the counting argument use indicator functions expanded or contracted by $\eta$ times their side length and convolved with the uniform interval of that radius. Their product integrals are $V_d(1+O(D\eta))$ for both inner and outer tests. At side width b the Fourier coefficients are $O(\min(b,1/(\eta b l^2)))$; the resulting loss $\exp(O(D\log(1/\eta)+D))$ in the mean absolute error still leaves an error at most $R^{-\nu/3}$. Indeed $D W^{0.8}\ll W^{0.802}$ while $\nu\log R\gg W^{1-4.2/500}$. Consequently except on $O(n_I R^{-\nu/4})$ points, inner and outer counts are $H_1 V_d(1+O(D\eta))$. At exceptional translated bases even the trivial $H_1$ bound weighted by $1/(H_1 V_d)$ is harmless after summing groups. Removing endpoints as in the main proof costs $o(\eta)$.

All translation errors from [the main proof §2](report.md) are smaller than the new margins, since $(R')^{-1}\ll\eta^3$ and the coefficient translation by integers preserves divisibility by d. More explicitly the terms above degree i shift its marked error by at most $O(2^D/R')$ times the original width, plus the Taylor remainder there. The comparison polynomial at a resulting w is uniquely determined and its nonconstant coefficients are multiples of d. Hence the original integer argument and the first ceiling have exactly the **same residues** at the moved base as at the target. The first ceiling condition is used only at these two points. The new phase is admissible on $[1,L]$ in the shortened convention, by the same analytic disk proof.

There is no constant loss from summing groups. Indeed $X(w)/M\in[1-O(\eta^2),2+O(\eta^2)]$ and $\theta(w)\in[\delta(1-O(\eta^2)),2\delta]$ on resulting pairs. For $\delta$ the excess multiplicity costs $O(\eta(1+\log R))$ in proportion by the single-offset estimate after (3). For M choose $\tau$ so the number of w near the boundaries is $O(n_I\eta^2)$: average over $\log\tau$ uniform on $[0,\log2]$, where each fixed value X(w) is within relative $O(\eta^2)$ of a boundary with probability $O(\eta^2)$. Multiplicities are bounded absolutely. The number of groups is $O(1+\log R)$.

Thus for any specified letter string, the triple comparison of the main proof bounds its probability by the one-letter bound (3) times the supremum of the remaining-string probability on the new intervals, plus $O(\eta W^3)$; for later levels use (3) without the integer-argument test. This upper estimate includes padding since a zero first offset was discarded at full cost. It gives $d^{-r-1}+O(r\eta W^3)$ for every string including w. Summing the positive excesses over all $d^{r+1}$ strings proves (2), since $r=O(1+\log\log W)$. This proof concerns residue data, not equidistribution of the entire real trajectories.


## 2. Applying the law to private witnesses

Take r maximal as above. Use [the main proof](report.md), including its negligible exceptional count (8), to ensure all r steps are strict and include a root above $H_*$. Discard starts taking all of 5 through $\lfloor W^{1/100}\rfloor$, at cost $O(qW^{-1/100})$. On each retained prefix the number of roots before the tests is $O(W^{1/100})$ by (3) of the main proof, and their product has log $O(W)$. On the upper window restore root 1 and the original initial state. The fixed prefix contains all choices before the test roots, with its possible root 1 included.

Fix one full crossing progression. Exclude from (1) primes dividing q, the initial stride $h_0$, the earlier root product, or the numerator of any nonzero difference between distinct fixed prefix sums, including the empty one. The excluded product has log $O(W^2)$ by the preceding bounds, hence contributes $o(1)$ to the reciprocal sum. The remaining primes $\mathcal P$ have
$$
 \sum_{p\in\mathcal P}\frac1p=(0.075+o(1))\log W
$$
by the elementary reciprocal estimate for primes $3\bmod4$ in [R40 §2](../../round40/r40-X/report.md).

Consider the following local models modulo $p^2$, with w and the r new roots uniform and independent. All probabilities below are in this model, prior to invoking (2).

* For a particular state, require all new roots to be p-units and its prefix sum to differ modulo p from every other prefix sum. Fixed-fixed differences are protected by the exclusions. For a difference including some new terms, fixation of all but one of those roots gives at most two forbidden residues for the last root modulo p by the inverse-square formula. These tests therefore pass with probability $1-O(W^{1/100}/p)$. Now the start is an invertible affine function of w modulo $p^2$, so the state has order one with probability $(p-1)/p^2$, giving units at the other states automatically.
* For a particular new root require its order to be one, probability $(p-1)/p^2$, and all other new roots to be p-units. Then all states preceding its subtraction are p-units except for at most $O(W^{1/100})$ excluded residues of w modulo p. All later states have order $-2$ since exactly one reciprocal square so far has that order.

These are events on the residues in (2). A root equal to zero modulo $p^2$ never passes an order-one test. In the second case we need no mod-$p^2$ inversion of that root; the order assertion follows by comparing unequal valuations. For either type the individual witness probabilities are
$$ b_p=p^{-1}+O(W^{1/100}/p^2),\qquad \mu=\sum_{p\in\mathcal P} b_p=(0.075+o(1))\log W .$$

Fix one label and let T count its witnesses on the actual full progression, applying the residue tests even to padded strings as formal symbols. Take an even $k\in[10\log W,10\log W+2]$. For any set of at most k primes, the product of their squares is at most $\exp(W^{0.75})$ for sufficiently large W. Thus (2) and the Chinese remainder theorem give their joint success probability to within $\exp(-W^{0.78})$ of the product of their $b_p$. Even summing over all such sets the error is $O(\exp(-W^{0.77}))$ since $k W^{0.70}=o(W^{0.77})$.

By the even Taylor truncation of $(1-x)^T$ at $x=1/2$,
$$
 \mathbb E\,2^{-T}\le
 \sum_{j=0}^k(-1/2)^j\mathbb E{T\choose j}
 \le \prod_{p\in\mathcal P}(1-b_p/2)
       +\sum_{j>k}\frac{(\mu/2)^j}{j!}+O(\exp(-W^{0.77}))
 \le e^{-\mu/2}+O(W^{-2}).
$$
This is a finite moment comparison, not an independence assumption on the whole prime set. Hence the probability of fewer than $(\log W)/100$ witnesses is at most $W^{-0.029}$ for sufficiently large W, since $0.075/2-(\log 2)/100>0.029$. There are $O(W^{1/100})$ labels. Sum the exception over all crossing progressions using the $O(M^2/\log M)$ prefix estimate of [overlap.md §1](overlap.md) and $O(q/M^2)$ points per prefix in each band. The sum of $1/\log M$ over these bands is bounded. The initial run deletion dominates the result. We proved the witness conditions for the **whole tested block** and all preceding states; truncating just after the first root above $H_*$ gives the stated conclusion.

## 3. What is and is not forced

For any integer-exponent product of these states and the roots above Z, if the product is a rational $d$-th power for some $d\ge2$, the state witnesses first force all their exponents to be multiples of d. The root witnesses then force each remaining exponent to be a multiple of d too. For a rational sum of two squares the orders at primes $3\bmod4$ are even (minus one is a nonsquare modulo p); the same argument forces all exponents even. Conversely any such even product is itself a square.

In a finite termination, a root witness p divides its root once and no other root through the tested cut. Scale the full sum by the square of the greatest p-power attained by any root. If only one or two roots attain that maximum, a sum of one or two nonzero unit squares vanishes modulo p, impossible. Thus there must be at least two later returns, even if the later maximum is raised. This counts primes, not separate pairs of return indices. There is no contradiction yet with an unrestricted later suffix.

