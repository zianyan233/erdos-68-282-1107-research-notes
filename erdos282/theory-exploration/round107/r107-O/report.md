SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R107-O | One translation that would decide the original odd greedy question

**Not a solution.** The purpose of this reduction is to isolate a single carry operation whose proof would give termination for **all** legal inputs, not just any prescribed list of heads. The carry remains unproved.

On $D=[0,1/3)$ intersected with the rationals of odd reduced denominator, let $f(t)$ be one for an infinite fresh run and zero otherwise, including zero. This suffices: any infinite distinct-choice run eventually makes a fresh choice with reciprocal threshold above three. Otherwise eventually no unused odd label would be skipped, contrary to divergence. Once fresh with digit $m\ge5$, the residual is below $2/[m(m-2)]<1/m$, so deletion of old labels never affects a future step. For odd $m\ge5$ the **automatic** translations are
$$
 f(u+1/m)=f(u)\qquad 0\le u<2/[m(m-2)].
$$
The equality includes $u=0$. A global period on D means agreement whenever both arguments belong to D. In particular $1/5$ is a global period.

**Target.** It would suffice to establish the following one-sided implication for the actual odd greedy algorithm:
$$
 0\le u<1/7,\qquad u\ \text{terminates}
        \quad\Longrightarrow\quad u+2/35\ \text{terminates}.             \tag{1}
$$
The symmetric form, $f(u)=f(u+2/35)$, need only hold on $0\le u<4/35$. An alternative is the global period $1/7$. Each would solve the original problem, and conversely each follows from a positive solution.

**Proof.** Quotient the known period $1/5$ by moving every argument into $[0,1/5)$. For a fixed $0\le v<1/35$ consider the seven points $v+j/35$, $0\le j\le6$. Automatic $1/7$ gives the arrows $5\to0,6\to1$, both reversible. Assumption (1) gives $j\to j+2$ for $0\le j\le4$ as implications of termination. These form a directed cycle through all seven, so all values of f agree. In the symmetric version remove the arrow $4\to6$ and use the other six edges as undirected: the graph is connected. A global period $1/7$ gives the same links by using $1/5-1/7=2/35$ whenever the right endpoint after adding $1/5$ lies in D (in particular $0\le u<4/35$). This proves that $1/35$ is a global period.

Suppose $1/L$ is a global period and $1/L\le2/[m(m-2)]$ for the next odd m. Reduce u modulo $1/L$ to $v\in[0,1/L)$. If $u,u+1/m\in D$, then so are $v,v+1/m$; the automatic translation at v gives the global period $1/m$. To combine the periods, work on $[0,1/L)$. Each representative can be translated upward by $1/m$ inside D (here $m\ge9,L\ge35$), then reduced modulo $1/L$. The resulting finite-order rotation generates all shifts by $1/\operatorname{lcm}(L,m)$ modulo $1/L$, giving that global period.

Start at $m=9,L=35$ since $1/35<2/63$. After each step L is the lcm of the odd numbers from 5 through m. For the next step $m+2$, it contains $m(m-2)$, at least $m(m+2)/2$. Therefore induction supplies a global period $1/q$ for every odd $q>1$ (a divisor of an included L). Every $a/q\in D$ agrees with zero. This would exclude even the last isolated ordinary integer.

## The still missing carry

The transformation (1) compares two terminating-status questions. It is **not** justified by merely listing the finite expansion
$$
 2/35=1/19+1/223+1/37075+1/1099607425.
$$
Prepending these digits works only for a sufficiently tiny input. Already the leading digit 19 changes when the added input reaches $1/17-2/35$. Carries in later digits may interact with arbitrarily long finite expansions of u.

[check.py](check.py) verifies the finite graph, the period induction inequalities for a range of odd m and the explicit transfer for sufficiently tiny u. These computations do not prove (1).
