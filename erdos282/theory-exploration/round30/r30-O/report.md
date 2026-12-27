SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R30-O | A bad-prime alternative for the first bounded word

Suppose the original odd greedy trajectory survives on the repeated word
$$ A=(8,11,16,13,16,11,8,13),\qquad
 b_{i+1}=b_i(b_i+A_{i+1})/A_i. $$
Indices on $A$ are cyclic. This is the no-cancellation suffix of [the upstream bounded reduction](../../../../math-sprint-20261215/sync-erdos282-odd-greedy-notes/docs/THEORY_REPORT_R2.md). All denominators are positive, eventually strictly increasing, and are units at $S=\{2,11,13\}$, since an acquired prime persists and each of these primes divides a later head.

For each row $i$ let $P_i$ be the one-lap polynomial beginning there and $z_i=-b_i-A_{i+1}$. Define
$$ D_i(n)=b_{i+8n}-z_i=P_i^n(z_i)-z_i,\qquad n\ge1. $$
The equality holds by reflection at the first row. Call a prime $q\notin S$ private at $i$ if it divides some $D_i(n)$ but not $2b_i+A_{i+1}$. As in [R24](../../round24/r24-O/report.md), the actual marked orbit first enters its cycle modulo $q$ on row $i+1$: the reflected input is periodic and the actual one is a different predecessor. Thus these primes are disjoint across all cuts.

**Theorem.** At least one of the following holds:
* At infinitely many phase-6 cuts there are infinitely many private primes $q\not\equiv1\bmod11$ at each cut.
* At infinitely many phase-0 cuts there are infinitely many private primes $q\not\equiv1\bmod13$ at each cut.
* The same conclusion as the second at phase 4.

There is no extra assumption that the orbit visits a specified good-prime cycle as in [R25](../../round25/r25-O/report.md). The price is that the lags are not prescribed and the witnesses need not have odd valuation. Infinitely many primes force unbounded least periods at each indicated cut. This is a necessity theorem, **not** an exclusion of the word.

## 1. From finite prime support to a reflection law

Suppose all three alternatives fail. At every sufficiently late cut of each indicated phase the set of primes outside $S$ dividing some $D_i(n)$ and different from 1 modulo the indicated $p$ is finite, since nonprivate primes belong to the fixed integer $2b_i+A_{i+1}$.

Use a sublattice of cuts in one phase, with spacing $s$ laps. We always arrange that $D_i(st)$ is a unit at $S\setminus\{p\}$ for $t\ge1$. Its angular component
$$ C_i(t)=D_i(st)/p^{v_p(D_i(st))}\pmod p $$
is a product of contributions $q^{v_q(D_i(st))}$ from that finite set. Two properties follow.

1. **Local repetition.** At every fixed positive $t$, $C_i(t+uL)=C_i(t)$ for all $u\ge0$ for some $L$. Indeed membership in $q^a\mid D_i(st)$ is either empty or exactly divisibility of $t$ by the least period of $z_i$ under $P_i^s$ modulo $q^a$. Test through one level beyond each actual order.
2. **Full reflection.** If $C_i(t)$ is constant for all multiples of some $L$, then $C_i$ is periodic from $t=1$ and depends only on finitely many divisibility tests. In particular $C_i(t)=C_i(K-t)$ for $0<t<K$ and any sufficiently divisible $K$.

Here is the proof of 2, since local repetition alone does not imply periodicity. For each contributing $q$ with bounded orders include all occurring periods in $L$. For one with unbounded orders include a return modulo $q^2$. Its return derivative must be a unit: otherwise the displacement of that return has the same finite positive order under all its positive iterates by Taylor expansion, contradicting unbounded orders on multiples (take common multiples with deeper periods). Multiply $L$ further so all such return derivatives are 1 modulo their respective primes. For $F=P_i^{sL}$ and $z=z_i$, if $v_q(F(z)-z)=a\ge2$ then
$$ v_q(F^m(z)-z)=a+v_q(m). $$
For $q\nmid m$ this follows by summing increments modulo $q^{a+1}$. For $m=q$ their sum is $(F(z)-z)\sum_{j=0}^{q-1}F'(z)^j$ modulo $q^{a+2}$ since $2a\ge a+2$. The sum of powers is $q$ modulo $q^2$ for odd $q$, so iteration proves the formula. Comparing $t=L$ with $t=Lq$ changes just this one prime's contribution by $q\not\equiv1\bmod p$. This contradicts constancy. All orders are therefore bounded, proving 2.

**Probe principle.** Suppose the symbol at a sufficiently late target cut is determined by the vector of angular components from finitely many earlier fixed cuts on the same sublattice, evaluated at the corresponding positive lags. Then each later symbol repeats at all positive multiples of some spacing from itself, by 1. Provided the self-pair sum $2b_i+A_{i+1}$ is a unit at $p$, this makes the angular component from that later cut constant on these multiples. By 2 it is fully periodic and reflected. If a determining set of probes can be chosen arbitrarily late, choose a second set after the first: the resulting symbol sequence is eventually periodic. This argument never evaluates an actual orbit at negative lags.

## 2. Local alphabet and collision rule

The [residue menus](badsigns.py) allow independent nonzero outputs at a division by $p$ before imposing further tests. Trimming predecessors and successors is necessary sufficiently far from the initial cut. In particular $b_6=1\bmod13$, $b_4=9\bmod11$ (subscripts denote phases here). Thus phase 6 at 11 and phase 4 at 13 satisfy the unit condition for §1 on all laps; $D$ is odd at each of phases 0,4,6.

Consider the four-row maps $F$ from phase 6 to 2 and back at 11, or from 0 to 4 and back at 13. The final row alone divides by $p$. The following are allowed input residues and scaled derivatives $pF'$ there:
$$
\begin{array}{c|c|l}
p&\text{phase}&x:pF'(x)\\\hline
11&6&1:10,\ 3:3,\ 6:8,\ 8:1\\
11&2&4:5,\ 5:6\\
13&0&4:12,\ 11:1\\
13&4&6:2,\ 9:11
\end{array}
$$
The extra singular residue 10 at phase 6 gives 7 at phase 2 for all eleven lifts modulo 121, hence is impossible. [Computation](collapse.py) and [independent digit lifts](../r30-redteam/audit_o.py) verify the table.

Two actual inputs in the same residue have output difference of order exactly one less than their input difference, with angular component multiplied by the displayed slope, by the integral secant for $pF$. For distinct residues summing to $-A_{i+1}$, reflect the first input, leaving the output unchanged. The starting difference is now the sum $D$, not the original input difference. If the first differing output symbol is $t$ half-laps later, $v_p(D)=t$ and its angular component is that differing residue difference divided by the product of the $t$ scaled slopes, starting at the **reflected** residue. Indefinite agreement would force $D=0$, impossible.

## 3. The 11-adic track forces a spacing of two at phase 0

Center the phase-6 letters as $x=b_i+1\bmod11$, represented by $\pm2,\pm4$. A sum from letters $x,y$ has residue $x+y$. If the recurrent alphabet has at least three letters, any two candidate target letters are distinguished by a probe not opposite to either. For two nonopposite letters either can probe; all self-pairs are nonzero. Thus in those cases §1 gives eventual periodicity of the letters and full reflection at every late anchor. If the alphabet consists of just one letter or two opposite letters, the absolute letter is already constant.

In the periodic case let $x,y$ be two letters and $z,w$ their respective successors one lap later. The following set contains the angular component:
* $\{x+y\}$ if nonzero;
* all nonzero residues if $x+y=0$ and $z=w$;
* otherwise $\{\pm 1/e,\ \pm(z-w)/(5e)\}$, with $e=10$ for $|x|=2$ and $3$ for $|x|=4$.

Indeed the intervening phase-2 letters differ by $\pm1$ or coincide, in which case the second scaled slope is $\pm5$. For every center and every lag whose two neighbors and their successors are present, the left and right sets must intersect. Use full reflection with $K$ also a multiple of the symbol period so the left set applies to the **future** lag $K-t$. The actual negative-lag angular component is not assumed to be observed.

Both scripts above verify that among $4^{10}$ ten-letter windows only 140 satisfy these necessary intersection tests. Their first nine absolute letters have just four patterns, all of period dividing two. The second implementation traverses every window, using exact lifts for the two half-laps. Thus $|x|$ is eventually 2-periodic. The following phase-0 residue modulo 11 is 2 for $|x|=2$ and 9 for $|x|=4$ by two direct steps. This is the required spacing, not an assertion that the full 11-adic orbit is periodic.

## 4. The two 13-adic tracks

At phase 0 take one parity of laps at a time. The phase-0 sum is now a unit at 11 because both residues there agree and are nonzero. The phase-0 letters modulo 13 are $4,11$ with self-sums $6,7$; at phase 4 the letters $6,9$ have self-sums $10,3$. For an opposite pair, §2 gives the following necessary half-lap distances for the angular component to equal **either** self-sum:
$$
\begin{array}{c|c}
\text{start}&\text{possible among }1,\ldots,12\\\hline
0&11,12\\
4&1,12
\end{array}
$$
For example at phase 0 take the first slope up to sign to be 1, then alternate 2 and 1; divide the absolute residue differences 3 and 7 alternately by the successive products, allowing both signs. At phase 4 start with 2 and difference 7. Both scripts check these short lists.

On a given parity of phase 0, if the binary sequence were not eventually periodic, arbitrarily late two probes could be selected with the same letter and different **next letters on this parity** (otherwise the successor is eventually deterministic). A target equal to their common letter gives two equal self-sums; a different target cannot give both, since it would have to agree with both probes four half-laps later. This is a determining pair, so §1 contradicts nonperiodicity.

On each parity we can now use full reflection, since the letters repeat periodically. Write the resulting periodic tail as $w_i$ in sublattice indices. If $w_{i-t}\ne w_{i+t}$, exactly one neighbor differs from $w_i$. At the corresponding future lag its mixed value must equal the self-sum obtained on the other side. Thus the first **two** subsequent letters of that neighbor must agree with those after $i$ (four and eight half-laps). For the left neighbor use $K-t$ with $K$ also a multiple of the tail period.

This forces period dividing two on that parity. In a nonconstant periodic sequence a run of length at least two forces the following run to have length at least three, by lag one at the last letter. Hence if any repeats occur, all runs have length at least three. A run of length at least four violates lag two at its penultimate letter: its left neighbor matches while the right one differs and is followed by the wrong letter. If all lengths are three, lag two at the last letter fails on the second subsequent comparison. Only alternation or constancy remains.

Phase 0 thus has period dividing four laps. At phase 4 restrict to any one class of laps modulo four. The very next phase-0 letters always agree, removing the distance-one collision. A nonperiodic binary sequence on that class again supplies two arbitrarily late probes with equal letter and different successors eight half-laps later. The collision table forbids both self-sums for an opposite target. By §1 this sequence too is eventually periodic. Both 13-adic letter tracks now have a common eventual period. Two distinct sufficiently late inputs separated by this period stay in the same residues forever, losing one digit of agreement per half-lap by §2. Their difference would be divisible by every power of 13, contradicting strict increase. This proves the alternative.

**Boundary.** The theorem requires the hypothesized ordinary survivor, not an extra good-prime trigger. It forces prime supply but provides no impossibility of that supply. It does not exclude the first word, let alone the other four words or the unbounded branch.
