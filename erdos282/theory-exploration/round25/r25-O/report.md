SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R25-O | A local character producing whole towers of exact prime-power periods

This is conditional on an ordinary surviving periodic word as in [R24-O](../../round24/r24-O/report.md). The new **additional local condition** can be tested modulo one prime. We do not know that it is compulsory. In contrast with R24's early estimate for prime lags, the vertical argument here also reaches arbitrarily large **composite prime powers** at a fixed cut, with an extra character constraint on the witnessing primes. The horizontal estimate gives a moving-window tradeoff when the test has mixed signs.

## 1. Test and conclusions

Keep $d=256$ and a fixed phase of a period-eight word; advance by laps in this phase. At cut $i$ in rows use $b=b_i,\ z=-b-a_{i+1}$, $P=P_i$ and $D_j=P^j(z)-z=b_{i+8j}-z$ for $j\ge1$. Let $S$ be a finite set containing 2 and the head primes. Choose an odd prime $p\notin S$ at which all of $S$ are squares. Let $\chi$ be the quadratic character modulo $p$.

At a local cycle of $P$ modulo $p$ of length $r>1$, write $b$ also for the local state. For $k\ge1$ put $n=p^k$ and
$$
 \sigma_k(b)=\chi\left(\frac{P^{n}(b)-z}{P^{n/p}(b)-z}\right).
$$
The length satisfies $r<p$ since zero is fixed. Neither difference vanishes: $P(z)=P(b)$, so a periodic $z$ would have to equal $b$ on its cycle, and $r$ divides no power of $p$. Thus these signs are defined and periodic in $k$ with period dividing the order of $p$ modulo $r$.

Call a slot $(i,n)$ marked when [R24's $W_{i,n}$](../../round24/r24-O/report.md) contains a prime $q$ with $\chi(q)=-1$. This includes odd valuation in $D_n$, least lap period $n$ **modulo the prime**, and genuine first entry at row $i+1$. Witnesses for distinct slots are distinct.

* **Vertical.** At any one such cut, every negative sign marks its slot except possibly for exponents $k$ with $p^k<2b_i+a_{i+1}$. More sharply the sum of $k$ over **all missed negative signs** is at most $\log_p(2b_i+a_{i+1})$. Thus one negative sign gives a full arithmetic progression of exponents after finitely many terms. This is simultaneous on any fixed finite menu of cuts.
* **Horizontal.** Fix $k$, and suppose the actual orbit in this phase has reached a local cycle with $M_+$ positive and $M_-$ negative signs. Put $M=\min(M_+,M_-)$, and let $J$ count the changes between signs of $b$ and $P^n(b)$ over the cycle, including wraparound. In any $W$ consecutive cuts of this phase on that cycle, the number of marked slots is at least
$$
 \frac12\left(J\left\lfloor\frac{(W-n)_+}{r}\right\rfloor-O(d^n/n)\right). \tag{1}
$$
Furthermore after a possibly orbit-dependent onset at this fixed lag, every such window has at least $n M \lfloor W/(nr)\rfloor$ marks. In particular mixed signs give lower density at least $M/r$. The error in (1) is uniform in the starting cut, not an effective last exception. For short windows the estimate may be vacuous.

## 2. What can pay a negative sign?

The positive rational quotient $U=D_n/D_{n/p}$ is integral at all primes outside $S$ by polynomial divisibility; it is a $p$-unit in the test. At a prime $q\notin S\cup\{p\}$ dividing $U$ with shorter base period, that period divides $n/p$. Set $F=P^{n/p}$. The polynomial quotient $(F^p-T)/(F-T)$ evaluated at a fixed residue $z$ equals
$\sum_{j=0}^{p-1} F'(z)^j$ modulo $q$, by telescoping polynomial divided differences, even at multiplier one. Its vanishing requires a multiplier of order exactly $p$ since $q\ne p$, hence $q\equiv1\bmod p$. Such a factor has positive character. Factors at $S$ are invisible even at negative rational orders.

Every remaining contributing prime has exact base period $n$, and its valuation in $U$ is that in $D_n$. If not a genuine first entry it divides $b-z=2b+a_{i+1}$, since the two predecessors have the same successor. Call this a critical contribution. Its residue field contains at least $n$ cycle points, so $q\ge n+1$ (zero is a separate fixed point). For a missed negative sign there must be such a prime of negative character and odd valuation. At fixed $i$ it can pay only one $k$ by uniqueness of its period. Taking their product proves the vertical assertion.

## 3. Changes in the critical contribution

Let $\mu_i$ be the product of characters, with valuation multiplicities, of all critical contributions of exact period $n$ in $U$. If $\sigma_k(b_i)\ne\mu_i$, the slot is marked. We bound the total number of changes $\mu_i\ne\mu_{i+8n}$ along all progressions of this phase combined.

Write $t=-a_{i+1}/2$, $\Delta=P^n(t)-t$. This is nonzero by strict real increase in normalized coordinates away from zero, and $\log|\operatorname{num}\Delta|=O(d^n)$ by the quadratic rational recurrence. Every relevant $q$ divides this numerator and $t$ has period exactly $n$ modulo $q$. The actual orbit in this phase can hit $t\bmod q$ only in **one** progression of cut indices modulo $n$ laps and then forever along that progression. Before entry its critical contribution is absent.

At a hit write $\delta=b_i-t$, $\delta'=b_{i+8n}-t$. Then
$$
 \delta'=\Delta+\delta^2 L(\delta),\qquad D_n=\delta'+\delta,
$$
with $L$ integral at $q$ since the derivative at $t$ vanishes. For $\alpha=v_q(\Delta)>0$ the order of $\delta'$ is at least $\min(\alpha,2v_q(\delta))$. Once the order of $\delta$ reaches $\alpha$, the next deviation is congruent to $\Delta$ modulo $q^{\alpha+1}$ and stays so. From that next cut the order of $D_n$ is exactly $\alpha$, since $q$ is odd. This allows an extra transition at equality and also the initial entry. Each $q$ costs at most $3+\lceil\log_2\alpha\rceil$ changes.

Their total is $O(d^n/n)$. Indeed there are at most $d^{n/2}$ primes up to $d^{n/2}$ and each costs $O(n+1)$, while for larger primes $\sum\alpha\ll d^n/n$ by the numerator bound. If two test signs separated by $n$ laps differ, at least one endpoint is marked unless a critical change occurs. Each marked slot covers at most two such comparisons. This proves (1). After all changes, the mask is constant on each progression. Since $(r,n)=1$, each $r$ consecutive terms there have $M_+$ and $M_-$ signs of the two types, proving the last assertion.

## 4. An explicit local trigger

First word $(8,11,16,13,16,11,8,13)$, phase 1 numbered from zero, $S=\{2,11,13\}$, $p=521$. The lap has $15\to39\to62\to15$. For $k=1$ the three quotient residues are $500,152,371$ with signs $+,-,-$. Since $521\equiv-1\bmod3$, the next quotient is the reciprocal at the same state and the signs hold for **all** $k$. Consequently at any actual cut reducing to 39 or 62 on this cycle, all but finitely many $521^k$ require private nonsquare-character primes of odd valuation. For every fixed $k$ the horizontal late proportion is at least $1/3$ on this cycle.

[Scan](probe.py): 247 mixed out of 1,216 phase cycles in the stated finite scan at $k=1$, **including fixed cycles in the denominator**. Cycles in different phases are not independent. The [audit](../r25-redteam/audit_o.py) recomputes the example and tests critical stabilization separately. This does not show that a surviving ordinary integer seed reaches a mixed cycle; zero is a genuine blind spot. Even when the test fires the result forces supply, not an impossibility of supply. No claim about the high branch.
