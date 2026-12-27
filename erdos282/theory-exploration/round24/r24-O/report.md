SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R24-O | Odd valuations at genuine first-entry primes in two ranges

Assume one of the five no-cancellation eight-row words survives indefinitely, with the notation of [R23-O §§1–2](../../round23/r23-O/report.md). Thus the positive integral orbit follows $f_i(X)=X(X+a_{i+1})/a_i$, $P=P_i=f_{i+7}\circ\cdots\circ f_i$, $d=256$, $\log b_i=c2^i+O(1)$ with $c>0$. Put $z=z_i=-b_i-a_{i+1}$ and $D_{i,n}=P^n(z)-z=b_{i+8n}-z$ for $n\ge1$. Fix a finite $S$ containing 2 and all head primes.

Let $W_{i,n}$ be the product, once each, of primes $q\notin S$ for which
* $v_q(D_{i,n})$ is odd;
* the least return time of $z$ under $P$ modulo **q** is $n$;
* $q\nmid b_i-z$.

All these products are pairwise coprime over the whole array. Indeed, mark the phase modulo eight. The successor is on the cycle of the reflected input, of exact marked length $8n$. The actual input is a different predecessor, hence off that cycle. The actual orbit first enters at row $i+1$; this row and the length are unique. No assertion of valuation one is made.

## Bounds

With positive constants depending at most on the orbit, words and $S$, for all sufficiently late $i$,
$$
\begin{aligned}
 \log W_{i,n}&\ge c_1 n-C_1 2^i d^{n/P^-(n)} &&(n\ge2),\\
 \log W_{i,n}&\ge c_2 i/d^{4n}-C_2 d^n &&(n\ge1).
\end{aligned}
$$
Here $P^-$ is the least prime factor. The first gives $\gg n$ for prime $n$ and $2^i\le c_3 n$ with $c_3$ sufficiently small; it is vacuous for large composite $n$. The second gives $\gg i/d^{4n}$ simultaneously for **all** $n$ with $i\ge C_3 d^{5n}$. Hence the first $\lfloor(\log_d i)/5-O(1)\rfloor$ lags at a very late row require distinct odd-valuation witnesses. This is qualitative: constants can be enormous.

## Hyperelliptic input

For integral $F$ with simple roots, degree $D\ge3$, and integral $F(x)=u y^2\ne0$ with $|x|\ge2$, we use
$$
\log\log |x|\le C D^4\log(4D)+50D^4\log\max(1,\|F\|_\infty,|u|).
$$
This follows from [Bérczes–Evertse–Győry, Theorem 2.2, (2.6)](https://publi.math.unideb.hu/paper/1797/download/10_5486_PMD_2013_5748.pdf#page=4) over the rationals with only the infinite place, field discriminant and finite-place product 1. The norm here is the maximum absolute coefficient; take $u$ the signed squarefree part of the value. We need the displayed dependence on degree, not just an estimate for each fixed polynomial.

For the first bound take $F(T)$ to be $P(T)-z$ cleared by a fixed positive denominator supported on $S$, at $x=b_{i+8(n-1)}$. The finitely many phase polynomials have finitely many critical values so $z\to-\infty$ ensures separability. Log coefficient size is $O(1+2^i)$ and $\log\log x=(i+8(n-1))\log 2+O(1)$. Remove $S$, divisors of $b_i-z$, and primes of proper return by removing the product of $D_{i,j}$ over proper divisors $j$ of $n$. Its log is $O(2^i d^{n/P^-(n)})$ by the geometric series. This proves the first inequality.

## Separating exact periods before specializing

In normalized coordinates $X/a_i$ each row is $t\mapsto t+(a_i/a_{i+1})t^2$. Real nonzero periodic points are impossible by monotonic increase along any such orbit. Zero has multiplier one and a nonzero quadratic term in $P$, say $\lambda$ in the original coordinate. In $P^n$ that coefficient is $n\lambda$. Nonreal periodic points stay nonreal along every row; $|f'_j(t)|>|\Im f_j(t)|/|\Im t|$ by the explicit quadratic. Multiplication shows that each such cycle has multiplier modulus greater than one, also under repeated laps. Hence
$$
 P^n(T)-T=L_n T^2\prod_{j\mid n} E_j(T)
$$
where $E_j$ is the monic rational polynomial of nonzero points of exact period $j$ (divide inductively), all roots simple. In particular $d^n-2-\sum_{j\le n/2}d^j\le\deg E_n\le d^n$, so degree is at least three.

Clear the iterates by starting with $A=T,B=1$ and updating $A,B$ to $A(A+a_{j+1}B),a_j B^2$. The numerator remains monic and denominator supported on $S$. The log of the maximum of the coefficient one-norm and denominator is $O(d^n)$ after $8n$ rows by the doubling recursion. Thus $L_n$ is an $S$-unit, and all $E_j$ have integer coefficients by monic factorization of $A-BT$. Every periodic root lies inside $|T|\le4\max a_j$ by escape. Expansion gives $\log\|E_n\|_\infty=O(d^n)$.

Apply the hyperelliptic bound to $E_n(z)$, nonzero since $z<0$. Its squarefree part has log size at least $c_2 i/d^{4n}-O(d^n)$. We justify retaining this bound after removing bad reductions.

1. Remove $S$ and primes where $z\equiv0$ and $E_n(z)\equiv0$. The latter divide the numerator of $n\lambda$ by the factorization at zero after dividing out $T^2$, costing $O(1+\log n)$.
2. For a proper divisor $m$ of $n$ put $k=n/m$, $F=P^m$ and $G=\sum_{r=0}^{k-1}(F')^r$. If $E_n(z)\equiv0$ at a prime with $F(z)=z$ modulo that prime, then $G(z)\equiv0$. Indeed $(F^k-T)/(F-T)$ contains $E_n$ over the ring with $S$ inverted. At a fixed residue the quotient evaluates to $G$: telescope the successive increments $F^{r+1}-F^r$ and divide each by $F-T$ using the product of $r$ polynomial divided differences. This holds even when $F'(z)=1$.
3. The resultant of $F-T$ and $G$, cleared separately over $S$, is nonzero: at zero the sum is $k$ and elsewhere the multiplier has modulus greater than one. Write $F=A/B$ as above. The first cleared polynomial is monic of degree $d^m$, the second $B^{k-1}G$ has degree $O(kd^m)$ and log one-norm $O(kd^m)$ by differentiating and multiplying. Evaluating the second at the bounded roots of the first gives log absolute resultant at most $O(kd^{2m})$. Every prime in step 2 divides this integer. Summing costs $O(d^n)$: separate $m=n/2$ and bound the rest by $O(n^2d^{2n/3})$.
4. Remove primes where $z=b_i$ modulo the prime. Such a residue equals $-a_{i+1}/2$, so the prime divides the numerator of $P^n(-a_{i+1}/2)+a_{i+1}/2$. This is nonzero by the real-cycle argument and has log size $O(d^n)$ by the same recursion with a fixed rational input.

At every remaining prime of $E_n(z)$ the base period is $n$ and no other factor or $z$ vanishes. Its valuation is exactly that in $D_{i,n}$. This proves the second bound.

**Boundary.** Neither estimate controls the intermediate band in general. Odd-valuation supply is not a shortage argument; no periodic word is excluded, and there is no claim for the unrestricted high branch.
