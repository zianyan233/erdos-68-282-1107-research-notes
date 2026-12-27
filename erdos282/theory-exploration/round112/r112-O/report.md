SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R112-O | Stop the common integral algebraic orbit construction

**Failed route to a counterexample.** We tried to pick one algebraic orbit with bounded archimedean coordinates as a reference, use its different local embeddings to retain legal choices, then use [returning balls](../../round103/r103-O/report.md) to get an ordinary positive seed. If its *digits* are algebraic integers, this route fails in every degree and does not require periodicity. This does **not** rule out an isolated positive integer orbit or references with nonintegral digits.

Take any infinite locally legal word of the original problem: reduced heads $x_i>1$, odd fees $g_i$, raw gaps $r_i=g_i x_{i+1}<2x_i$, $\delta_i=r_i/x_i$ in lowest terms. Suppose there is an auxiliary orbit
$$
 q_i=c_i-\delta_i,\qquad q_{i+1}=q_i+q_i^2/\delta_i
$$
with algebraic-integer digits $c_i$ and uniformly bounded $q_i$ at each complex embedding. This corresponds to the auxiliary denominator $x_i q_i$ and the exact row equations. Zero q would persist and give a nonintegral rational digit. The degree $[\mathbb Q(c_i):\mathbb Q]$ eventually stabilizes since $c_{i+1}=c_i^2/\delta_i-c_i+\delta_{i+1}$.

At each embedding $|q_i|<4$: if it reaches four, the next magnitude is strictly larger by the reverse triangle inequality and $\delta_i<2$, and thereafter growth is geometric. Also $|q_i c_i|=\delta_i |q_{i+1}|<8$ implies $|c_i|<4$.

* **Degree at least three.** Choose two conjugate images $u,v$ of $c_i$ with $u^2\ne v^2$ and corresponding $u',v'$ at the next step. Then
  $$
  x_i(u^2-v^2)=r_i[(u+u')-(v+v')].
  $$
  Thus the nonzero bracket divided by $x_i$ is an algebraic integer, by coprimality. Its conjugates have magnitude strictly below $16/x_i$. The norm forces $x_i<16$ at every such row, impossible on an infinite tail by the finite test below.
* **Degree one or real quadratic.** At a real embedding q increases to zero (otherwise its increments stay away from zero). Two different real quadratic images would therefore have difference tending to zero, impossible since the difference of the two conjugates of a nonrational quadratic integer has magnitude at least one. In degree one eventually $c_i=1$: it is integral between $-1$ and 2 for large i and cannot be zero. The negative integers $x_i q_i=x_i-r_i$ then evolve by division by $g_i$, so eventually fees are one and $r_i=x_i+h$ for a fixed positive integer h. Such a climb cannot be the word of any **ordinary** start: its ordinary denominator persists and eventually includes a prime not dividing h. Indeed if all choices on this tail used only primes of h, any one such prime could be used at most once: on a later use it would divide both the denominator and the choice and would force a fee. This cannot supply infinitely many choices. A prime not dividing h in the denominator eventually divides a head, impossible.
* **Imaginary quadratic.** At a row with nonzero trace write the digits $(t+s\sqrt{-d})/2,(a+b\sqrt{-d})/2$, d squarefree positive, $s>0$ by conjugation. The finite bounds above give $0<t^2+d s^2<64$, divisible by four, and the same with a,b. Necessarily
  $$
    1/\delta_i=(s+b)/(ts),\qquad
    \delta_{i+1}=(t+a)/2-(t^2-ds^2)/(4\delta_i).
  $$
  The [finite test](check.py) gives only the head pairs (2,3), (3,2), (3,4), (4,5), (5,8). At consecutive trace-zero rows one has $c_{i+1}=-c_i$ and $\delta_i\delta_{i+1}=-c_i^2$. Therefore inside a run of trace-zero rows, $\delta_{i+2}=\delta_i$ whenever all three traces vanish. After a nonzero trace the first two heads of any such run are at most 8 and 15 respectively by the rise bound, and these bounds propagate by the two-step relation. Infinitely many nonzero traces again give an impossible tail below 16.

The only remaining shadow is an eventual purely imaginary two-cycle of digits and ratios, hence a two-cycle of heads and fees (denominators recover the reduced heads). The product of the two fees is odd and below four. At a prime p dividing the odd head neither fee can involve p: the departing fee is coprime to the head, and a single factor three in the arriving fee at $p=3$ is impossible since $v_3(g)=\min(v_3(r),2v_3(B))$ would have to equal one with $9\mid r$. The ordinary/local test denominators B must remain p-units. Both derivatives have unit numerators there: $2B+r=B\bmod p$ at departure and $2B\bmod p$ on arrival. Each lap thus loses positive precision at p. A returning ball is impossible; this does not test an individual integer.

## Finite checks

[check.py](check.py), with assertions enabled, starts from all rows below 16 and all denominator residues, independently modulo 64,81,25,49,11,13. For each possible local digit d, use $B=xd-r$, $B'=Bd/g$, retaining oddness at two and requiring that each reduced head be coprime to its denominator. If $p^e$ is the p-part of g at modulus m, d modulo $mp^e$ suffices to retain all possible images. Consecutive rows additionally require $-xg r_{i+1}$ to be a square modulo $2x_{i+1}$ of the parity of x: the two row equations give $x n_i^2+g r_{i+1}=g x_{i+1}(n_i+n_{i+1})$. Testing the wrong parity at odd middle heads would falsely discard the +1 climb. With that corrected, the successive projected state counts are
~~~
100 185 277 413 443 423 355 303 251 185 160 135 93 63 16 3 0.
~~~
The same script enumerates the 19 surviving imaginary quadratic nonpure tuples by the displayed formulas, using $x_i=\operatorname{den}(\delta_i)$ and $g_i=\operatorname{num}(\delta_i)/x_{i+1}$.
