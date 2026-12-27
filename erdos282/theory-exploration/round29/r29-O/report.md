SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R29-O | The actual seed cost of a constant ascent in a centered progression

[R28](../../round28/r28-O/report.md) forces long equal jumps on suitable climbs. Can the internal arithmetic of those jumps itself rule them out? Fix integers $A>v>0$ with $v$ odd and $(A,v)=1$, and put $a_i=A+iv$. We study the **original odd greedy algorithm** started at $A/b$, not a relaxed orbit with integrality at returns alone.

Call $q$ forcing at residue $r$ for length $L$ if every sufficiently large integer $b\equiv r\bmod q$ is odd, coprime to $A$, and actually executes the first $L$ steps with reduced numerators $a_0,\ldots,a_L$ and no cancellations. We include the final numerator in the coprimality tests. Centered means $r=-v$. Let $q_*(L)$ be the smallest centered forcing modulus.

**Result.** For these fixed $A,v$,
$$
 \log q_*(L)=(C_v+o(1))L,\qquad
 C_v=\frac v{\varphi(v)}
 \sum_{\substack{1\le k\le v\\(k,v)=1}}
 \left(\frac1k+\frac1{k+v}\right).
$$
In particular $C_1=3/2,\ C_3=117/40$. A constructive progression gives actual initial denominators of log size at most $(C_v+o(1))L$. This is a sharp rate for **entire progressions centered at the fixed denominator** $-v$, not a lower bound for one starting value. Arbitrary forcing progressions have a different necessary condition in §3.

## 1. Construction at each prime

Write $c_p=\#\{0\le j\le L:p\mid a_j\}$, $e_p=\max_{0\le j\le L} v_p(a_j)$. For all primes with $c_p>0$ use exponent
$$ f_p=2e_p,\qquad\text{except } f_p=1\text{ if }p\ne2,\ c_p=e_p=1. $$
Set $q=\prod p^{f_p}$ and take any $b\equiv-v\bmod q$, $b>4A$. Along the prescribed path use
$$ n_i=1+(b_i+v)/a_i,\qquad b_{i+1}=b_i n_i,\qquad b_0=b . $$
These rational maps satisfy
$$
 X_i=(a_i-v)(b_i+v),\qquad X_{i+1}=X_i+(b_i+v)^2.
$$
At a prime with exponent $2e=2e_p$, both $X_0$ and $X_1$ are divisible by $p^{2e}$. Inductively, for $i\ge1$, $a_i-v=a_{i-1}$ costs at most $e$ digits, so $b_i+v$ has order at least $e$ and $X_{i+1}$ still has order at least $2e$. At a head divisible by $p$, $a_i-v$ is a unit, so the order of $b_i+v$ there is at least $2e$. Thus all divisions are integral locally, all these $b_i$ are units (since $p\nmid v$), and $n_i$ is odd at 2, even when $a_i$ is even. At a singleton odd prime, $b_i\equiv-v$ propagates through all rows *before* the sole divisible head by the rational map. At the hit the division, if needed, is integral, and there is no later denominator constraint at that prime. This does not require the residue to remain a unit after the hit.

Consequently $b_i$ is integral and coprime to $a_i$ for every $i$, so $a_i/b_i-1/n_i=a_{i+1}/b_{i+1}$ is already reduced. The next odd choice is exactly $n_i$ because $0<a_i+v<2a_i$. It is fresh: $b_i/a_i>4$ persists by the update, and $b_i/a_{i+1}>2$ gives $b_{i+1}/a_{i+1}>2 n_i$. Thus the construction includes the greedy inequalities, distinctness and all intervening coprimalities. One may take the first member above $4A$.

## 2. Necessary exponents and asymptotic cost

Every forcing modulus at any residue must contain each odd prime dividing the product of the heads. Otherwise choose arbitrarily large members divisible by that prime by CRT. In a no-cancellation path their denominator stays divisible, impossible at the first such head.

Fix a repeated odd prime $p$, and let $j$ be its first hit. On the rows before $j$ all divisions are by units. Let $F$ be the composition up to $b_j$, with $F$ the identity when $j=0$. It has $p$-integral coefficients. Since $j<L$, we need $F(b)\equiv-v\bmod p$. If $p$ occurs in $q$ only to the first power and $F'(r)$ is a unit, the $p$ lifts of $r$ modulo $p^2$ give every lift of $-v$ as $F(b)$. One can then arrange $F(b)\equiv-v-a_j\bmod p^2$. When $v_p(a_j)=1$, this makes $p\mid n_j$, impossible at the next hit. If $v_p(a_j)>1$ instead, choose $F(b)\equiv-v+p\bmod p^2$ to violate integrality immediately. Every lift used is compatible with the progression by CRT. Thus either $p^2\mid q$ or $F'(r)\equiv0$.

At the centered residue $-v$ the denominator is fixed and the derivative telescopes:
$$ F'(-v)=\prod_{i<j}(a_i-v)/a_i=(A-v)/(a_j-v). $$
This includes the empty product. Hence outside the fixed primes dividing $2(A-v)$ the modulus must contain $p^{\min(c_p,2)}$. Compared with §1 the excess logarithmic cost is at most $O_{A,v}(\sqrt L\log L)$: only primes through $\sqrt{A+vL}$ and fixed exceptions need extra powers. This finite comparison does not use any prime distribution.

For $p>A$ not dividing $v$, the first two positive multiples in the progression have multipliers $k$ and $k+v$, with $1\le k\le v$ and $kp\equiv A\bmod v$. Each unit $k$ specifies exactly one reduced class of primes. Sum $\log p$ in these classes through $(A+Lv)/k$ and $(A+Lv)/(k+v)$, respectively. The [prime number theorem in fixed arithmetic progressions, Theorem 5.10](https://kskedlaya.org/ant/chapter-5.html) gives the asserted rate. The first sum alone gives a lower rate for arbitrary progressions.

## 3. Any improvement away from the center has a long critical history

For each repeated odd prime saved at exponent one, §2 forces a critical row $i<j$ with $2b_i+a_{i+1}\equiv0\bmod p$. Write $s=j-i$. Since $j\le p-1$, all denominators $1,\ldots,s$ are units. Scale by $v^{-1}$ modulo $p$: the input there is $(s-1)/2$ and must reach $-1$. Hence $p$ divides the numerator of the fixed rational number
$$ C(s)=1+F_1\circ F_2\circ\cdots\circ F_s((s-1)/2),\qquad
 F_t(z)=z(t-1-z)/t . $$
This is **never zero**: $C(1)=1$, and for $s>1$ the first image $(s-1)^2/(4s)$ has a denominator prime dividing $s$, whose negative valuation persists under every remaining row since the quadratic term dominates at that prime. Logarithmic numerator and denominator sizes obey $H_{\rm new}\le 2H_{\rm old}+O(\log(2s))$ directly by clearing the square of the denominator. All primes witnessed at distance at most $K$ therefore have total log mass $O(2^K\log(2K))$.

In particular if a sequence of forcing progressions saves a fixed $\eta L$ in log modulus below $C_v L$, then for every fixed $0<\epsilon<1$, at least $(\eta-o(1))L$ of log prime mass must be saved at repeated primes for which **every** critical witness of this kind is farther than $\lfloor(1-\epsilon)\log_2 L\rfloor$ from first hit. The short witnesses cannot pay a linear saving. This does not exclude long ones.

[Construction and direct greedy checks](cylinder.py) · [independent lift and critical-value checks](../r29-redteam/audit_o.py). Long finite blocks from different seeds are not a single infinite path. This quantifies a limitation of attacking the high branch through a plateau alone; it leaves restrictions from its incoming and outgoing trajectory available.
