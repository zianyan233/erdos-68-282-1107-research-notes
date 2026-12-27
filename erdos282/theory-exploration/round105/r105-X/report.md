SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


# R105-X | Decision record for two exact constructions

No resolution. Run python3 -B verify.py here. These are failed routes to a rational infinite orbit, not counts of terminating inputs.

**Changing formal degrees.** In formal.py the seed $1/\sqrt R=t^6/(8(1+2/t^2))$ gives polynomial ceiling candidates of degrees 6, 9 and 14 on the zero residue class (take t sufficiently divisible to clear all nonconstant coefficients encountered). The next required leading coefficient squared is $1024/4159308889$, not a rational square. This does not control the actual later ceilings at any fixed integer t.

**Markov construction.** Use the cubic $z^2+x^2+y^2=zxy$, consecutive coordinates $(z,x,y)=(v_{-1},v_0,v_1)$ and $v_{j+2}=v_j v_{j+1}-v_{j-1}$. Positive integer trajectories such as those from $(3,3,3)$ have log growth ratio $\varphi$ on the increasing tail. For example $z/(xy)-x/(y v_2)=y/(x v_2)$ telescopes, but $x v_2/y=x^2-1-v_{-2}/y$ is not integral on that tail.

I tried a rational telescope of positive multiples of $\prod_{h\in S}v_{i+h}^{-2}$, periodically prescribed coefficients and supports, normalized by $\min S=0$. Assume only for this test $\max S\le3$. To be usable, the terms would have to be reciprocal squares and greedy. Pole cancellation already defeats this attempt.

At $X=v_0=0$ put $v_1=t$ indeterminate and choose $v_{-1}=it+Xt/2+O(X^2)$ where i here denotes the imaginary unit. The shifted pole curves are distinct: every other coordinate at $X=0$ is a nonzero polynomial, by propagation with degrees $1,1,2,3,5,\ldots$ in each direction. The cubic is irreducible (its discriminant as a quadratic in z is nonsquare); a fixed rational function has poles on only finitely many of those curves. Hence telescoping across sufficiently many periods in both directions forces cancellation of both polar coefficients at every translated index. All calculations below use the terms containing that index.

* Singleton supports are excluded by the constant in the $X^{-2}$ coefficient. For pairs 01,02 let their weights starting at j be $a_j,b_j$ (zero if omitted). In powers $X^{-2}t^{-2}, X^{-1}t^{-2}$ respectively the equations are
$$a_j-a_{j-1}-b_j+b_{j-2}=0,\qquad -a_{j-1}+b_j+2b_{j-2}=0.$$
No other support contributes to these powers. The characteristic polynomial for b is $(u-1)(u^2-u+1)$. A nonzero nonnegative solution is a constant plus a first harmonic on a regular hexagon, zero on at most two adjacent vertices; hence a is positive everywhere. This forces at least $5/3$ terms per index. But a greedy list permits at most $\log\varphi/\log(3/2)$ terms per index by multiplying consecutive log ratios through whole periods. In particular the tempting constant solution $a:b=3:1$ is unusable.
* Support 0123 gives positive endpoint contributions to $X^{-2}t^{-8}$ and no other support contributes. Eliminate it. Let E,F,G be total weights per period on 03,013,023 respectively. Summing over one period of translated indices, the $X^{-2}t^{-6}$ coefficient gives $-2F+2G=0$. The $X^{-1}t^{-6}$ coefficient divided by $-2i$ gives $2E+2F-G=0$. Thus all three vanish. The only remaining support 012 has strictly negative contributions to $X^{-2}t^{-4}$.

The failure is for this rational-telescope model alone. No claim that a rational value of an arbitrary series must have such a telescope.
