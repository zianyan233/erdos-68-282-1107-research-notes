SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R16-O — A fixed-cut test using unbounded prime periods

**Paper argument plus finite certificate.** This is about the specific eight-head branch, not a proof of Odd Greedy. The new variable is the period at one fixed integer, not a list of primes inserted by changing the seed.

## 1. Statement

Use the positive integer reconstruction for $O=(8,11,16,13,16,11,8,13)$ with legal 2 and 11 coordinates, as in [R14-O §§2–3](../../round14/r14-closeout/revised_O.md). Thus $a_i=O_{i\bmod8}$, $F_i(x)=x(x+a_{i+1})/a_i$, $b_{i+1}=F_i(b_i)$, $X_k=b_{8k+4}$. U denotes an ordinary continuing 13-unit tail; P denotes capture at 13, which is not ordinary. For a fixed cut $k$ and a **prime** $p\equiv1\pmod{13^5}$, put
$$
 D_n=X_k+X_{k+n}+11,\qquad
 B_{k,p}=\frac{D_p/13^{v_{13}(D_p)}}{D_1/13^{v_{13}(D_1)}} .
$$

* For each fixed sufficiently late $k$, for all sufficiently large such $p$, $B_{k,p}$ is a positive integer. **Every** prime $q$ in it lies outside $2,11,13$ and first enters the phase-marked cycle at row $8k+5$, of exact row period $8p$. One may delete any fixed finite set by increasing the threshold. The threshold can depend on $k$.
* P: at every sufficiently late fixed cut, $B_{k,p}\equiv1\pmod{13^5}$ for all sufficiently large primes in the progression.
* U: **there are infinitely many fixed cuts $k$, each with infinitely many such prime periods** at which $B_{k,p}^{12}\not\equiv1\pmod{13^5}$. Thus each such cut supplies infinitely many distinct $q$ with $q^{12f}\not\equiv1\pmod{13^5}$, $q^f\parallel B_{k,p}$. These are first entry primes, not necessarily primes avoiding every critical point along the subsequent cycle.

In particular the last property is a separator. It uses the whole quotient with no freely chosen cofactor. Unlike R15-O, this does not give a generator modulo 169. It trades precision for the reversed quantifiers (fixed cut, unbounded prime periods).

## 2. Removing all the inherited factors

Let $P_4$ be the eight-row return polynomial at phase four, $z=-X_k-11$. The first quadratic identifies $z$ and $X_k$, so $D_n=P_4^n(z)-z$ for $n\ge1$. Away from 2, 11, 13 the map is integral. If $q\mid D_1$, write $\lambda=P_4'(z)\bmod q$. The polynomial Taylor expansion, iterated modulo $q^{2v_q(D_1)}$, gives
$$
 D_p/D_1\equiv 1+\lambda+\cdots+\lambda^{p-1}\pmod q.
$$
Indeed all displacements are multiples of $D_1$ locally, and the quadratic remainder divided by $D_1$ vanishes modulo $q$. This sum is nonzero for all primes $p>q$: check separately $\lambda=0,1$, and otherwise its order divides $q-1$. Only finitely many $q$ divide the fixed $D_1$. At 2 and 11 all $D_n$ are units since $X$ is odd and eventually 9 modulo 11. This proves integrality with *exact* cancellation. Every remaining prime gives least lap period $p$ for $z$, since that period divides $p$ but is not one. In particular $q\ge p$ by counting field elements. For $p>2X_k+11$ we have $z\ne X_k\bmod q$. They cannot both be periodic predecessors of the same state. Hence $X_k$ is not periodic and its successor is; earlier cycle entry is impossible. Including the phase gives exactly $8p$. This argument uses no good-reduction exceptional set growing with $p$.

On P the normalized variable $y=b/(13a)$ is eventually in $13\mathbb Z_{13}$ by R14-O §2.1. Each row sends $y$ to $y+c y^2$, $c=13a/a'$ integral at 13. On that disk the secant is 1 modulo 13. For the lap return $G$, if $G(y)-y$ is divisible by $13^h$ with $h\ge1$, all 13 successive increments agree modulo $13^{h+1}$ by the secant identity. Thus $G^{13}(y)-y$ gains at least one digit, and this repeats for the iterated lap. Therefore $p-1$ divisible by $13^5$ gives $X_{k+p}\equiv X_{k+1}\bmod13^5$. Both displacements are units at 13, giving the claim.

## 3. Cross-lag alignment on U

A bit at a four-row block denotes respectively $6,9$ at phase four and $4,11$ at phase zero modulo 13. Six successive bits specify a unique residue modulo $13^6$ by the unit secants losing one digit per block (R14-O §2.2). We compare two streams $X_k$ and $Y_k=X_{k+p}$, advancing both one lap. The reference is **not** the second stream: it is $X_{k+1}$.

One edge uses eight bits $u$ of the first stream, six $v$ of the second. Source $(u[:6],v[:4])$, target $(u[2:],v[2:])$. Compute residues $x,t,y$ from $u[:6],u[2:],v$. Compare the twelfth powers of the stripped units of $x+t+11$ and $x+y+11$, to precision
$$
 \max(0,\min(5,6-h_1,6-h_2)),
$$
where the orders are truncated at six. Zero precision is a wildcard, including on a deep flip. Thus $B_{k,p}^{12}=1$ modulo $13^5$ always passes, also when evaluated as a 13-unit rational.

[Exhaustive test](probe.py) and [independent backwards enumeration](../r16-redteam/audit_o.py): delete edges with no incoming edge at the source or no outgoing edge at the target, simultaneously. Counts **1460 → 290 → 256**, stable. The final set consists exactly of $v=u[2:]$ edges. An edge with two path edges on each side survives two deletions. Hence five consecutive trivial tests centered at $k$ imply
$$
                          X_{k+p}\equiv X_{k+1}\pmod{13^6}.          \tag{1}
$$
Four projected digits in this same six-digit relaxation leave 298 edges; failure of that certificate is not a minimality theorem.

## 4. Why fixed cuts must see infinitely many prime periods

Use [Banks–Freiberg–Turnage-Butterbaugh, *Consecutive primes in tuples*](https://arxiv.org/abs/1311.7003), the bounded-gap strings in a prescribed reduced progression, with $a=1,D=13^5$ and length two. Infinitely many pairs of primes in this progression have bounded gap. By pigeonholing, a **single** positive $d$ occurs infinitely often, pairs $(p,p+d)$. We require neither a specified gap nor the twin prime conjecture.

On U there are arbitrarily late $k$ with $X_{k+1}\not\equiv X_{k+d+1}\bmod13^6$. Otherwise the six-bit blocks eventually repeat at lag $d$, so the entire suffix of bits repeats. The simple disks then give equality to every precision for two fixed positive integers at distinct laps, impossible by real growth ($b/a$ increases). For each such $k$ take the five cuts centered at $k$ for lag $p+d$ and the five centered at $k+d$ for lag $p$. They are fixed **before** letting the primes grow. If all ten tests passed as trivial, (1) would identify both reference residues with $X_{k+p+d}$, a contradiction. Thus one of at most ten fixed cuts has infinitely many nontrivial prime-period products. Taking $k$ arbitrarily late proves the statement.

**Gap remaining.** No upper bound prevents one integer polynomial orbit from supplying these prime-period factors. The bounded-gap input is an existence theorem, not an effective search for a particular pair. No constraint on the other low words or on high heads is inferred.
