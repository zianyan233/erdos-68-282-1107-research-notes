SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R73-X | One bounded transition controls an arbitrary length

Use an ordinary square word of r roots, starting with $\log n_0\ge10^{16}$. Let $M_{i+1}=\mathrm{lcm}(M_i,n_i)$ be the actual history, with $V_i=M_i^2 R_i$ integral for the positive remainder just before root i. A strict root is followed by a positive remainder, and a terminal root has reciprocal square exactly equal to the remainder. Require r at least four. For each pair of consecutive strict roots starting at i, require
$$
 V_i,V_{i+1},V_{i+2}\le n_i^\eta,\qquad \eta=10^{-14}. \tag{L}
$$
Include the extra lift after the word when its last root is strict. An edge compares the classes of the two strict remainders, not the final zero.

**Theorem (paper).** A terminal word has a changing edge. For a nonterminal prefix assume it has one. The first such edge starts at 0 or 1. At that edge alone impose $V_i,V_{i+1},V_{i+2}\le B$, $B\ge2$; all other lifts are subject only to (L). Then:

1. There are $O(2^r B^3\log^2(2B))$ possible root directions (divide the tuple by its common gcd), summed across **all heights** and seeds. An absolute constant, not intended to be small, absorbs the first few levels.
2. For all lengths combined there are $O(B^3\log^2(2B))$ possible numbers $n_0^2 R_0$. Thus for reduced entry fractions $a/q=R_0$ with $q\le Q$ the number of actual entries is $O(\sqrt Q\, B^3\log^2(2B))$. For a specified q it is $O_\epsilon(q^\epsilon B^3\log^2(2B))$. This counts the input to the stated ordinary block; no bound on prefixes reaching it is assumed.
3. The factor two comes from an elementary local statement: past a fixed depth the next strict step has at most **two** possible reduced pairs across all still compatible original scales. Near any split the smaller log numerator of the two new pairs is forced near half the log history (§3). This statement does not use the subspace theorem.

## 1. Finding the first change

For a strict cut put $x=M/\sqrt V$, $u=(n+x)/(n-x)$, $s/t=M/n$ in lowest terms. The lift update is $U=t^2V-s^2$ and $M'=Mt$. Under (L) each strict lift is nonsquare by [R71 §2](../../round71/r71-X/report.md). On a match the positive square roots of the u's have power ratio in $\{2,1,3/2,4/3\}$ by [R72 §2](../../round72/r72-X/report.md).

Two consecutive matches cannot be followed by a change, **including** a change to a terminal square class. Indeed in R72 §3 the last gap is irrational whenever $Z/U$ is nonsquare; this is the only use there of the terminal square. The argument uses just the two power rows. For clarity, the final row must be $3/2$ with irrational $\sqrt{z'+2}$, in the notation of that table. The first rows 2 and $4/3$ make this radical rational. With first row 1 or $3/2$ the last parameter $C'$ differs from $C/2$ by a nonzero amount below $2/\sqrt n$ by the formulas there. With moving cutoffs the two denominators are at most $2n^{3\eta}$ since $m\le n^2\sqrt V$, still impossible. Applying this to the last two matches before the first change proves the claim, since a terminal word without a strict change would end in two matches and a change to the terminal class.

## 2. Counting the starts and the early levels

Call the first change index h. Its two reduced pairs, including the initial lift there, have $O(B^3\log^2(2B))$ possibilities by R71 (1), relying on its quantitative cover and unit-equation argument. They fix $u_h,u_{h+1}$. If $h=1$, there are at most four possibilities for $u_0$ by the matching lemma. This already proves the claimed bound on initial ratios:
$$
 n_0^2R_0=((u_0+1)/(u_0-1))^2 .
$$
For a fraction of denominator at most Q, $n_0<1+\sqrt Q$. For fixed q write the ratio as $a n_0^2/q$; then $q$ times the ratio is a fixed integer below $4q$ and $n_0^2$ divides it. The elementary divisor bound gives assertion 2.

In continuing the shape, $s_i,t_i,V_i$ determine $V_{i+1}$ and $u_i$; a choice of $u_{i+1}$ then determines the reduced pair at $i+1$ by $s_{i+1}/t_{i+1}=\sqrt{V_{i+1}}(u_{i+1}-1)/(u_{i+1}+1)$. There are at most an absolute number of choices: four for matches; for changes use the fixed-X axis bound from R71 §4 with the variable-Z multiplier in R72 §4. The terminal option is forced if available, because a square lift cannot have a strict step in (L) and a nonsquare lift cannot have equality. It suffices to know all the strict u's and the terminal flag to recover a direction. Put $a_i^*=x_i^2/n_i^2=((u_i-1)/(u_i+1))^2$ at strict cuts and 1 at the terminal cut. Subtraction gives
$$ (n_{i+1}/n_i)^2=\frac{a_i^*}{(1-a_i^*)a_{i+1}^*}. $$
Thus we have not charged separately for a free entry scale at each step.

## 3. At most two choices after depth 16

Fix a continued shape from h up to just before a cut $i\ge h+16$. Its next history is $M_i=g_h W$ where $g_h=(M_h,n_h)$ and $W=s_h\prod_{j=h}^{i-1}t_j$ is fixed. Put $L=\log W$. At every realization
$$
 \log g_h\le(1+\eta)\log n_h,\qquad
 \log M_i\ge\log n_i\ge 1.49^{16}\log n_h,
 \qquad \log g_h\le .003L
$$
by the ceiling and the growth bound. Write $V=V_i$. For a prospective strict pair $S,T$ at i put $Z=T^2 V-S^2$ and $w=(T\sqrt V+S)^2/Z$. Then
$$
 S\mid g_h W,\quad Z\le\exp(2\eta L),\qquad
 .499L\le\log S\le1.003L,\qquad |\tfrac12\log w-\log S|<10^{-6}L .
$$
Indeed $n_i>M_i/\sqrt V$ on a strict cut, $V\le n_i^\eta$ by the preceding edge, $S>(n_i-1)/\sqrt{2n_i}$ by the strict gap, and $T\sqrt V=\sqrt{S^2+Z}$. This proof only uses $Z\le n_i^\eta$; that bound is supplied by the preceding edge even for a last strict cut. V is nonsquare.

Suppose three different reduced pairs occur. Sort their normalized log S values $x\le y\le z$. Their w values are distinct since they determine $S/T$. For two values $w_a,w_b$ and positive integers $l,m\le2$ with $w_a^l\ne w_b^m$ the cleared difference is divisible by $(S_a,S_b)$ because $S_a\mid Z_a(w_a-1)$ and likewise for b. Conjugation in the **same** quadratic field inverts both w's. Thus for $d_{ab}=\log(S_a,S_b)/L$ and normalized log values $x_a,x_b$,
$$
 d_{ab}\le |l x_a-m x_b|+.0001 .
$$
The LCM of all three S's has log at most $1.009 L$ (it divides W times the three entry multipliers). Any pair therefore satisfies $x_a+x_b-1.009\le d_{ab}\le |x_a-x_b|+.0001$, so $x,y\le .505$. The three-way union lower bound gives
$$
 1.009\ge x+y+z-d_{12}-d_{13}-d_{23}\ge3x+y-z-.0003 ,
$$
forcing $z>.986$. Hence $d_{13},d_{23}>.475$. But $|2x-z|,|2y-z|\le .024$. Applying the 2:1 difference estimate would contradict each overlap unless $w_1^2=w_3=w_2^2$. This contradicts distinctness. A pair alone already has smaller normalized log S between .499 and .505.

The bounded number of initial choices in §2 and this binary bound prove assertion 1. In a terminating word with a prescribed direction, multiplying all roots scales each strict ceiling gap by the same factor, so only finitely many multipliers can work. This does not give a polynomial bound on that number in B.

**Boundary.** The local powers in (L) are still essential in this proof. There is no absolute upper bound assumed on later lifts, but the argument does not treat arbitrary trajectories or an initial uncontrolled prefix. The theorem does not prove termination or produce an infinite expansion.
