SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R23-O | Private primes on moving rectangles of cuts and periods

This is conditional on an ordinary infinite no-cancellation periodic word as in [R22-O §1](../../round22/r22-O/report.md), in particular any of the five low words. It is **not** an exclusion of those words. We use a quantitative theorem on orbits to remove the sparse exceptional lags in the [working candidate](candidate.md) at fixed cuts. We also distinguish prime-power first return, prime first return, and the actual entry row.

## 1. Definitions and results

Number the rows from zero on the periodic suffix. Write $l$ for the word length, $d=2^l$, $f_i(x)=x(x+a_{i+1})/a_i$, $P_i=f_{i+l-1}\circ\cdots\circ f_i$. Fix a finite set $S$ containing 2 and all prime divisors of the heads. Put
$$
 z_i=-b_i-a_{i+1},\quad D_{i,n}=P_i^n(z_i)-z_i=b_{i+ln}-z_i,\quad
 H_{i,n}=\prod_{\substack{q\notin S,\ e\ge1\\
              \text{least lap return of }z_i\bmod q^e=n}} q .
$$
Each exponent level contributes a separate copy of $q$. A prime return requires the condition at level **one**. A return to $z_i$ at level $e$ puts the actual successor on that cycle. It gives first entry there at that level only if $q^e\nmid b_i-z_i$, as the cycle predecessor is unique. Let $c>0$ be the constant of §2.

1. At each fixed cut, **for every sufficiently large lag** in the asymptotic sense, $\log H_{i,n}\sim c2^i d^n$. At all sufficiently large **prime** lags $p$, all levels in $H_{i,p}$ come from primes of exact base period $p$ and give first entry on the actual next row already modulo the prime.
2. Fix $0<\eta<1$. There are $I,N_0,C$ independent of the starting cut and the width of a rectangle such that in **any** $W$ consecutive cuts starting at $a\ge I$ and $N\le n<2N$, $N\ge N_0$, at least $W(N-C)$ slots $(i,n)$ each have a divisor of $H_{i,n}$ with log size $\ge(1-\eta)c2^i d^n$. The divisors can be selected **pairwise coprime across the entire rectangle**. Their contributing levels give first entry at row $i+1$ at those levels. Thus at least $W(N-C)$ distinct exterior primes are necessary, not just as many prime powers. Their **base** periods need not be $n$.
3. At any sufficiently large prime lag $p$, in **every** block of $lp$ cuts starting at $a\ge I$, all but $O(p/\log p)$ cuts admit such mutually coprime divisors supported on primes with **exact base period $p$**. No averaging in the prime lag. First entry at row $i+1$ is asserted at the selected exponent levels, not necessarily modulo the prime for moving cuts. More generally in a block of $W$ rows the number of exceptions is $O(1+W/p+p/\log p)$.
4. At a fixed cut, for composite $n$ the main potential obstruction to prime-level mass is a very large **first** jump in period. If at least a fixed fraction $\delta>0$ of $c2^i d^n$ in $\log H_{i,n}$ comes from primes with smaller base period, then for large $n$ some such prime has
$$ v_q(D_{i,n})\gg_{\delta,i}d^{n-n/P^-(n)}, $$
where $P^-$ is least prime factor. Its first period greater than its base period is $n$.

## 2. Real growth and vertical estimates

The normalized real coordinates $b_i/a_i$ increase without bound, since their successive increments are positive fixed-period coefficients times their squares. Thus $\log b_{j+1}=2\log b_j+O(1)$ and $\log b_j=c2^j+O(1)$ by summing the tail after division by $2^j$; $c>0$ by starting after the error is smaller than the initial log. Uniformly in $i,n\ge1$, and also for $i=0$,
$$\log D_{i,n}=c2^i d^n+O(1).$$
Write $U_{i,n}$ for $D_{i,n}$ stripped of $S$. Outside $S$ each row is integral; the periods at successive returning levels form a divisibility chain, and $U_{i,n}=\prod_{j\mid n} H_{i,j}$. The cost of proper divisors is at most
$$ \sum_{\substack{j\mid n\\j<n}}\log D_{i,j}\ll 2^i d^{n/P^-(n)} $$
by summing all smaller indices as a geometric series.

For each fixed $\epsilon>0$ the number of lags at **each** cut with
$$ \log(D_{i,n}/U_{i,n})\ge\epsilon c2^i d^n \tag{1} $$
is bounded independently of $i$. Apply [Hsia–Silverman, Theorem 11(b), eq. (19)](https://msp.org/pjm/2011/249-2/pjm-v249-n2-p04-p.pdf#page=15) over $\mathbb Q$ to $\varphi=P_i$, with the starting point and target **both** $z_i$, omitting lag zero. It is wandering because it joins the strictly growing real orbit after one row. A wandering point is not exceptional: a finite full backward orbit would contain a repeated vertex on an infinite backward path, making the target periodic. The canonical height is exactly $c2^i$ by the integer iterates and the limiting definition. At a finite prime of $S$ the logarithmic chordal proximity is $v_q(D_{i,n})\log q$, since both inputs are integers. Including infinity, if desired, only increases the sum. The map takes only $l$ possible forms, and the theorem's height ratio is $1+h(P_i)/(c2^i)$, uniformly bounded. We use the **count**, not a uniform maximum bad index. This proves (1) has boundedly many occurrences per cut. Sending $\epsilon$ down after fixing the cut proves the asymptotic for $H$. The prime-lag refinement at a fixed cut follows as in [R19-O §2](../../round19/r19-O/report.md): period-one primes divide the fixed $D_{i,1}$ and any first higher period must divide $p$, leaving only finitely many possible primes $p$; primes dividing $b_i-z_i$ are also a fixed finite set.

## 3. Separating slots without charging all occurrences of a prime

For each phase $j$ take the rational critical point $t_j=-a_{j+1}/2$ of the first row and form
$$ M_n=\prod_{j=0}^{l-1}|\operatorname{num}(P_j^n(t_j)-t_j)| . $$
None vanish: a nonzero real point cannot be periodic by strict increase of normalized real coordinates until a possible zero. The rational numerator and denominator heights obey a quadratic recursion per row, giving $\log M_n=O(d^n)$ uniformly in the cut. Define $T_{i,n}=H_{i,n}/\gcd(H_{i,n},M_n)$.

At a retained prime $q$ let $e=v_q(D_{i,n})$. The highest level has period $n$ because at least one level does and all returning levels up to $e$ have periods dividing $n$. In particular $e>v_q(M_n)$. The retained copies can be taken from the highest levels, all strictly above $v_q(M_n)$. We must have $b_i\ne z_i\bmod q^e$: otherwise both agree with $t_i$ there, forcing $q^e\mid M_n$. Thus $q^e$ witnesses actual first entry after one row, though some earlier levels may not.

Suppose now that $q$ survives at $(i,n)$ and $(j,m)$ with $i<j$ in the rectangle. Modulo $q$ the actual orbit after the first entry or earlier has a fixed phase-marked period $lr$; hence the reflected points have the same base lap period $r$. At $j$, $b_j$ is already periodic so $b_j=z_j=t_j\bmod q$ by uniqueness of periodic predecessor. The cycle therefore contains a critical point. At either reflected point the $r$-lap derivative is zero modulo $q$. For such a return map $F$, the difference $F(y)-y$ at the point has some positive finite order $u$, and each further consecutive difference gains at least one digit by Taylor expansion on the same residue disk. Hence $v_q(F^a(y)-y)=u$ for every $a>0$. All finite higher periods equal $r$; it follows $n=m=r$. At precision $h=\min(v_q(D_{i,n}),v_q(D_{j,n}))$, the actual $b_j$ and reflected $z_j$ are now **both periodic modulo $q^h$**. Again $b_j=z_j=t_j$ at this precision, forcing $h\le v_q(M_n)$, impossible. At a single cut two levels with different periods cannot both have those periods in $[N,2N)$, by projection. This proves the coprimality.

Choose $I$ so the critical cost is at most $\eta c2^i d^n/3$ for $i\ge I$. Take $N_0$ large for the proper-divisor cost and bounded errors, and $\epsilon=\eta/3$ in (1). This proves claim 2. Increasing $I$ does not allow one to assert that every retained prime is noncritical at level one.

## 4. A horizontal estimate and the old primes at prime lag

Fix $n$. Two cuts $i<j$ satisfy for $p\in S$
$$
 \min(v_p(D_{i,n}),v_p(D_{j,n}))
 \le v_p(2b_j+a_{j+1})+\sum_{h=i}^{j-1}v_p(a_h). \tag{2}
$$
Indeed at $i$ compare $b_{i+ln}$ with $z_i$, whose trajectory from the next row is the actual trajectory. Propagate through $j-i$ secants and subtract the test at $j$. The right side times $\log p$ is $O(2^j)$ by real growth. Two cuts with the **same** prime of $S$ contributing at least $\epsilon c 2^i d^n/|S|$ and $\epsilon c 2^j d^n/|S|$ must therefore be spaced by $j-i\ge ln-O_\epsilon(1)$. Thus only $O(1+W/n)$ horizontal exceptions to (1) occur on any width $W$. This uses no height theorem.

At prime lag $p$, an exterior prime $q$ paying exact period $p$ at some higher level but not at level one has base period one. If $\lambda=P_i'(z_i)\bmod q$, Taylor expansion at the fixed residue, to one digit beyond the order of $D_{i,1}$, implies
$$ 1+\lambda+\cdots+\lambda^{p-1}=0\bmod q . $$
Thus $q=p$ or $q\equiv1\bmod p$ and always $\lambda\ne0$. All these primes combined, across **every** row, number $O(p/\log p)$. Indeed in any phase the fixed polynomial $P_j(x)-x$ and the polynomial $\sum_{a=0}^{p-1} P_j'(x)^a$ have no common complex root. At zero the multiplier is 1. At any other fixed point all intermediate values are nonreal, since real points stay real and a nonzero real cycle is impossible. At each step
$$ |f_i'(x)|>|{\rm Im}\, f_i(x)|/|{\rm Im}\,x| $$
by expanding the imaginary part, so the multiplier has modulus greater than one. This is the argument of [R14-O §3](../../round14/r14-closeout/revised_O.md). Clearing denominators supported in $S$, the nonzero integer resultant has log size $O(p)$: by its root product formula the first polynomial has fixed degree and fixed roots, the second has degree $O(p)$ and at each fixed root its value after clearing is at most exponential in $p$. Each such $q$ divides the resultant by the common residue root, and $q\ge p$. Sum over the fixed phases. By §3 each such prime can remove at most one retained slot at this lag. Discard the entire affected slots, not just a single level. This yields claim 3; it does not bound the multiplicities at the discarded slots.

## 5. The first-lift obstruction for composite lags

At a base period $r$, set $F=P_i^r$, $x=z_i$, $u=v_q(F(x)-x)>0$. All exterior primes are odd since $2\in S$. Telescoping the first-order Taylor recursion modulo $q^{u+1}$ shows that the return at the next level is absent for zero multiplier, is at step $q$ for multiplier 1 and otherwise is at step $t$ equal to its multiplicative order. Thus the first higher period is $rt$ in the returning cases. Its valuation can jump. For $G=F^t$ the multiplier is now 1 modulo $q$ and the displacement has order at least two. Whenever $v_q(G(x)-x)=w\ge2$ and $G'(x)\equiv1\bmod q$, the new displacement for $G^q$ has order exactly $w+1$: Taylor modulo $q^{w+2}$ kills quadratic errors, and $\sum_{j<q} G'(x)^j\equiv q\bmod q^2$ for odd $q$. The argument also holds for 3, including any unusual valuation at the **first** jump. Thus after the first higher period every new level contributes one copy at a distinct period multiplied by $q$. For each lag, all such later levels together cost at most $\sum_{q\mid n}\log q\le\log n$. This proves the asserted concentration by dividing the remaining log mass by $\sum_{j\mid n,j<n}\log D_{i,j}$, which bounds the sum of log primes of smaller base period contributing at $n$.

There is a second multiplicity alternative at the moving prime-lag slots of §4. If primes for which the actual input was already periodic modulo the prime account for at least a fixed positive fraction of $c2^i d^p$, then at least one such prime has $v_q(D_{i,p})\gg 2^i$: all of them satisfy $b_i=z_i=t_i\bmod q$ and hence divide $M_p$, of log size $O(d^p)$. This is not an upper bound on the valuations.

**Unclosed.** At a composite lag a large multiplier-order jump is not excluded. At a moving cut the prime may already see a critical cycle at level one even though the higher level witnesses first entry. These supply conditions do not distinguish every ordinary orbit from a nonordinary reconstruction and are not a contradiction.
