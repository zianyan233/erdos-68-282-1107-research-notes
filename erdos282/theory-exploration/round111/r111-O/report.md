SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R111-O | Rejected attempt to produce a common ordinary CRT seed

A periodic head word would give an ordinary positive counterexample if it had compatible forward-invariant local balls at every active prime, as in [R103](../../round103/r103-O/report.md). The following test for such balls uses at most one exact critical-center trajectory per phase and prime. The symmetric family below did not yield such a word. This is not a test for isolated ordinary trajectories.

## Necessary center test for a periodic ball construction

For a fee-one cyclic word $x\to y$ and an odd prime p of the word, consider a periodic local trajectory of **units** with nonpositive total loss in the period. Write $q_i=v_p(x_i)$, $w_i=v_p(2B_i+y_i)$, and $P_j=\sum_{i<j}(w_i-q_i)$. Truncate any infinite w at a finite common bound preserving the assumed inequality $P_{\rm period}\ge0$. At a critical index $w_i>0$, $p\nmid x_i y_i$. There is a critical index i minimizing $P_i-w_i$ over the period: a noncritical row cannot increase P so proceeding to the next critical row improves any noncritical minimum (if wrap is required, subtract the period increment).

Start phase i **at the exact rational center** $-y_i/2$. Its differences from the given trajectory at all later rows j have order at least
$$h_j=w_i+P_j-P_i\ge w_j.$$
Indeed these are positive integers: a zero would persist or decrease until the next positive w, contradicting the inequality there. In particular $h_j>q_j$ when $q_j>0$ since then $w_j=0$. The secant identity gives the induction for $B\mapsto B(B+y_j)/x_j$. All later tests pass. Thus one can directly try each of the finitely many rational centers without first enumerating p-adic units. Failure does not exclude an expanding trajectory at this prime.

## Trial family

Try eight heads $(a,b,c,d,e,d,c,b)$ with a,c,e odd. For an odd $p\mid b$ not dividing e or d, write $P=p^{v_p(b)}$. Each short $b,a,b$ gap has no possible critical row. Thus some long regular leg $c,d,e,d,c$ must gain at least $2v_p(b)$ digits to meet the periodic budget. Replace one of its critical inputs by the exact critical center: at least one choice approximates the arriving b-coordinate $R$ modulo $P^2$. To see this, keep the largest guaranteed precision k among such replacements up to each row. At a gain w the new precision is at least $\max(2w,k+\min(k,w))\ge k+w$, by either replacing here or propagating. The last c-row is not critical; if U is its input then $R=U(U+b)/c$. The next two divisions must obey
$$R(R+a)\equiv\pm b U \pmod{P^2}.$$
Indeed the next denominator $R(R+a)/b$ must square to $-ac\equiv R c\equiv U^2\bmod P$. This supplies a short list of possible apex residues, with an analogous restriction on the other side. Further gates test the intervening critical-center residues.

[mirror.cpp](mirror.cpp) is a **candidate generator**, not asserted exhaustive. [hunt.py](hunt.py) tests the resulting words at all odd head primes with exact modular arithmetic for three laps after each possible center. Reproduction (assertions enabled):
~~~
TMPDIR="$PWD" c++ -O3 -std=c++17 mirror.cpp -o mirror
./mirror 600 | python3 -B hunt.py
~~~
Of 855 candidate words none passed all the necessary odd-center tests (at least two missing primes in each). No claims about unrestricted periods, arbitrary precision, or individual integer seeds follow. Raising this ceiling is not the next task.
