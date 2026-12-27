SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R41-X | Fixed-power refinement and the cost of one guessed return

Use the setting and notation of [the main report](report.md).

### Menus of subpower size

For each fixed positive integer d and $\epsilon>0$, there is $c=c(d,\epsilon)>0$ such that any rule predicting at most $q^c$ classes at each p as in (2) **misses at least d distinct selected primes** except on at most $\epsilon\varphi(q)$ starts for all sufficiently large q. Thus for $q^{o(1)}$ classes and fixed d the exceptional count is $o(\varphi(q))$. The primes in this assertion can be taken $>q^c$. The number of misses need not be comparable to $K_q$ under this larger menu size.

Here is a proof ensuring the primes are in the main list, even though the list length varies with q. Use the last b positions for b a sufficiently large **fixed** integer. At any such position $i\in[r-b+1,r]$, the lower growth bound and $\rho^r u>1/(20\rho)$ give $\log T\ge\beta_b\log q$ for some constant $\beta_b>0$ independent of q: indeed $(3/(2\rho))^r$ stays bounded below. Choose $c>0$ sufficiently small compared to $\beta_b$. For each dyadic band use only primes $q^c<p\le T^{1/10}$ of the required type. The expected count with $p\Vert n$ among uniform integers of the band is
$$ \mu_T=\tfrac12\log\left(\frac{\log T}{10 c\log q}\right)+O(1) $$
with an absolute error, by [R40 §2](../../round40/r40-X/report.md). The lower bound on this expression can be made an arbitrarily large constant W by choosing c small, after fixing b. The centered variance is at most $O(\mu_T+1)$ by the same calculation as (3). Hence the fraction with **no** such prime is $O(1/W)$. The fraction with even one such prime giving a predicted residue is $o(1)$ by summing over p: each guessed class costs at most $2(1+T/p^3)$ integer arguments, and
$$ q^c\sum_{q^c<p\le T^{1/10}}(1+T/p^3)\ll q^c T^{1/10}+T q^{-c}=o(T). $$
This is uniform for each parent separately.

For clarity, for each parent j in the eligible range sum the widths of failing children over dyadic bands $T\ge\max(q^{\beta_b},j^{3/2}/4)$ as in §3 of the main report. This costs $O(1/W+o(1))\Delta_j$. At these positions the parent is at least $q^{\gamma_b}$ for another fixed $\gamma_b>0$, using the growth bound one level earlier. The parent sum is therefore $O_b(1)$ and the endpoint errors are negligible. Take $b\ge d$, W sufficiently large, and apply nonrepetition from the main report. The result follows even with at least one miss at **every** one of those b positions. A menu may include values computed from prescribed entire rational tails: discard undefined or nonunit nonsquare residues. It must not depend on the actual numerator beyond the allowed prefix, band and p.

### Predicting one rather than both members of a pair

Suppose a selected p has exactly two p-divisible roots after the cut. Then their orders are both one: a higher maximum would need three later occurrences. Write them $pu,pv$; the earlier root was $pa$. If one guesses **just one** of $u,v$ modulo p, say a unit t, the allowed earlier class satisfies
$$ a^{-2}+t^{-2}+y^2=0\bmod p \qquad (y\ne0). $$
The fraction of $\mathcal Q_p$ satisfying this condition is exactly $(p+1)/(2(p-1))$. Indeed $x^2+y^2=-t^{-2}$ has $p+1$ ordered solutions and none with a zero coordinate. To see the count, with the quadratic character extended by zero, $\sum_x\chi(x^2-c)=-1$ for $c\ne0$ by counting $(x-y)(x+y)=c$ in $p-1$ ways. Use $\chi(-1)=-1$; divide the solution count by four for distinct $x^2$ and lift each such value p ways. By (2), at most $(1/2+o(1))K_q$ selected primes can have **exactly two** late hits with at least one matching the prescribed guess, outside a vanishing fraction of starts. The guess may be different for every prime and depend on preceding digits as before.

### Why local tests alone cannot exclude shared returns

For any finite list of distinct such primes and specified units a at them, solve $x^2+y^2=-a^{-2}$ separately modulo each p and lift modulo $p^2$ by correcting x using the unit $2x$. Put M equal to their product. For a common pair $U=M u,V=M v$ prescribe $u\equiv (M/p)^{-1}x^{-1},\ v\equiv(M/p)^{-1}y^{-1}\pmod {p^2}$. CRT permits simultaneous choices with U arbitrarily large and V arbitrarily large after U. This fits every local condition, even with a large greedy gap between U and V. It does not impose the actual starting fraction or the intervening word. Thus local solvability and the prediction bound are compatible.

[Decode checks](decode.py) · [simultaneous checks](../r41-redteam/returns.py)
