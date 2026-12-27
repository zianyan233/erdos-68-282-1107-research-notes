<!-- SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude -->
<!-- Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved. -->

# R2-T · Which primes must survive in a reciprocal-square error?

**[PROVED — PAPER]** There is a fixed rational target, \(4/25\), and a family of arbitrarily large systems of prime-square cancellation conditions with the following property. Every proper subsystem of the internal conditions has actual integer realizations, even keeping the target conditions and requiring the sum to match the target modulo any one modulus prime to 5 fixed before choosing the system. The full system has none. More precisely, one can classify the possible vectors of reduced error-denominator exponents in the negative-sign model below. At least one exponent must be **two**, not just positive. Every such vector occurs.

**[OPEN]** Neither variant of Erdős #282 is settled here. The exact realization part concerns arithmetic words, **not** prescribed greedy cylinders. The necessary sign identity does apply to genuine greedy words. Its boundary term, not a hypothetical universal sign bias, is the point of this study.

## 1. Working backwards from a hypothetical proof

**[PROVED — PAPER]** A terminating square word with roots \(k_i\) at a cut of value \(x\) must have \(x-\sum k_i^{-2}=0\). Across a cut the target changes by the *exact* prefix sum. Thus a disproof by excluding finite completions must exclude words at that same boundary, not merely for most boundaries of comparable size. Conversely, the existence of terminal words in every neighborhood of a proposed infinite orbit does not identify a terminal word at its center. The quantifiers “for each precision there is a seed” and “there is one seed at all precisions” cannot be exchanged by density.

**[PROVED — PAPER]** Here is a minimal requirement in an observational sense, not a claim that every imaginable proof must use heights or reciprocity. If two data sets have the same projection, no predicate of that projection separates them. In particular an argument that accepts a system whenever each proper subcollection has a witness cannot distinguish the inconsistent systems of §5 from joint feasibility. The missing capability is to insist on a *common witness for the interactions*, including the boundary. A proof by a completely different descent could bypass this observation model.

**[PROOF CANDIDATE]** My design is to eliminate unknown unit residues only **after** pairing their two appearances by reciprocity. The result is a sign with an exact denominator cost. Test the design in both directions: prove the cost, then attempt to realize every possible pattern of unpaid costs. This is deliberately weaker than storing the whole orbit and stronger than storing separate solvability flags.

## 2. Definition: a boundary and its loss vector

The following are definitions. They require neither greediness nor equality of the sum to the target.

* Choose \(x\in\mathbb Q\), a finite list of positive integer roots \(k_i\), and write \(E=x-\sum_i k_i^{-2}\). Use \(\operatorname{den}(0)=1\). A row is a distinct prime \(p\equiv1\bmod4\), a height \(h_p\ge1\), and a set \(I_p\) of one or two sites. Require \(v_p(k_i)=h_p\) on those sites and zero elsewhere. Choose any subset of eligible rows.
* Call singletons pins and doubletons pairs. Write \(d_i\) for the product of pin powers at \(i\), \(G_i\) for the product of pair powers there, \(c_i=k_i/(d_iG_i)\), \(B=\prod_i d_i\), \(a=B^2x\). Require \(a\) integral at every selected prime and a nonzero square modulo each pin. Other primes, repeated lower tiers, and the rest of the seed stay in \(c_i,a\); they are not silently set to one.
* Write \(\chi_p\) for the Legendre symbol on units, and \(\eta_p(a)=a^{(p-1)/4}\bmod p\in\{1,-1\}\) at pins, using the signed representative. Set \(t_p=\eta_p(a)\) at pins and \(t_p=\chi_p(2)\) at pairs. Define
\[
 \ell_p=v_p(\operatorname{den} E),\qquad
 C=\prod_p\left[t_p\,\chi_p\!\left(\prod_{i\in I_p}c_i\right)\right]^{h_p}.
 \tag{1}
\]
Call \(\ell\) the loss vector and \(C\) the boundary sign. A full loss means \(\ell_p=2h_p\). All products over no entries equal one.

**[PROVED — PAPER]** These data can be used on any subcollection by recomputing its boundary. In particular an omitted factor moves into a cofactor, and removing pins changes \(a\). The objects compose across time by concatenating incidence columns for the *same* primes, adding their site counts, and subtracting the actual prefix from \(x\) when passing to a suffix. A row that acquires a third site or a lower tier cannot be kept under the old rule. The single bit alone is not a closed state. No bound independent of the number of primes is claimed.

## 3. The reciprocity identity

**[PROVED — PAPER] Theorem 1.** Put \(U_{pi}=k_i/p^{h_p}\) on \(I_p\). Define
\[
 s_p=t_p\,\chi_p\!\left(\prod_{i\in I_p}U_{pi}\right)
 \begin{cases}
 \chi_p(B/p^{h_p})&\text{pin},\\
 1&\text{pair}.
 \end{cases}
\]
Then \(\prod_p s_p^{h_p}=C\). Each \(s_p=-1\) forces full loss at \(p\). Thus \(C=-1\) forces a full loss at an odd-height row. For disjoint **prime** sets with negative recomputed signs, the corresponding lower bounds on the denominator multiply, even when their time intervals overlap.

**[PROVED — PAPER] Proof.** Every summand and the target have pole order at most \(2h_p\). If the loss is smaller, multiply the error by \(p^{2h_p}\) and reduce modulo \(p\). For a pair \(i,j\) one gets \(U_{pi}^{-2}+U_{pj}^{-2}=0\). Their ratio squares to \(-1\); its character is \((-1)^{(p-1)/4}=\chi_p(2)\) by the supplementary law. Ratio and product have the same character. For a pin one gets \(a=(B/p^{h_p})^2/U_{pi}^2\bmod p\). Taking the character of a square root gives exactly \(s_p=1\); either square root works since \(\chi_p(-1)=1\).

**[PROVED — PAPER]** Expand each \(U_{pi}\). For distinct rows \(p,q\) their cross factors in the weighted product are
\[
 \big[\chi_p(q)\chi_q(p)\big]^{h_ph_q |I_p\cap I_q|}=1
\]
by quadratic reciprocity. The extra pin factors from \(B/p^{h_p}\) cancel in the same way over all unordered pin pairs, irrespective of their sites. Only (1) remains. For disjoint prime sets each negative sign supplies a distinct prime power dividing the same reduced denominator. This proves the assertions. \(\square\)

**[PROVED — PAPER]** In particular, if the pairwise prime-disjoint negative sets are \(J_b\), then
\[
 \operatorname{den} E\ \ge\ \prod_b\min_{p\in J_b,\ h_p\ {\rm odd}}p^{2h_p}.
\]
This is a statement about *which prime powers survive*, not just a real magnitude bound. Full loss need not imply \(s_p=-1\): the character only tests a necessary condition.

### Transport through a time cut

**[PROVED — PAPER] Cut theorem.** Number the sites \(1,\ldots,m\). At cut \(t\), use \(x_t=x-\sum_{i\le t}k_i^{-2}\) and only sites \(i>t\). Keep every formerly selected row with a surviving site, turning a pair with one site left into a pin. Recompute (1) with the new boundary and call the result \(C_t\), with \(C_m=1\). The hypotheses persist, and with the **original** row signs
\[
 C_t=\prod_{\max I_p>t}s_p^{h_p},\qquad
 C_{t-1}C_t=\prod_{\max I_p=t}s_p^{h_p}. \tag{T}
\]
Hence \(j\) changes of sign force at least \(j\) distinct full-loss primes, one ending at each changing site. If at most one odd-height row ends per site, the sign sequence recovers every odd-height row sign. These assertions concern arbitrary words, not just those passing the tests.

**[PROVED — PAPER] Proof.** Locally the pin sign simplifies to
\(s_p=\eta_p(p^{2h_p}x)\chi_p(U_{pi})\):
the two copies of \(\chi_p(B/p^{h_p})\) cancel. For an intact pin the deleted terms are integral at its prime, so the normalized residue is unchanged. An intact pair still has integral target there. If site \(i\) of a pair disappears and \(j\) survives, then
\(p^{2h_p}x_t\equiv-U_{pi}^{-2}\pmod p\).
This is a nonzero square and its quartic sign is \(\chi_p(2)\chi_p(U_{pi})\). Multiplication by \(\chi_p(U_{pj})\) restores exactly the old pair sign. Thus all surviving row signs persist; apply Theorem 1 to the suffix. The error itself is unchanged. Distinct last-site groups are disjoint, proving the count and the recovery assertion. \(\square\)

**[PROVED — PAPER]** For example, counting *negative cuts* instead of *changes* can overcount arbitrarily: take \(x=1\), just one selected pair 5 at the first and last sites, both roots 5, and any number of intervening roots prime to 5. Its sign is negative until the final deletion, although only one selected prime is available. Formula (T) gives a reason, independent of growth estimates, why merely repeating a character test at every cut cannot create new independent constraints. A time-sensitive improvement would need new rows or higher residue information, not a second copy of the old bit.

## 4. Exact inverse theorem in a clean model

**[PROVED — PAPER] Model conventions.** Take a connected simple graph on the time sites with at least one edge. Fix \(B=\prod_i d_i\), the \(d_i\) pairwise coprime products of powers of split primes (here “split” means \(1\bmod4\)). Fix \(x=A/B^2\), \(A\) an integer prime to \(B\) and square modulo each pin. Assign each edge \(e\) a class \(\rho_e\in\{1,5\}\bmod8\). Its label is a variable distinct prime \(p_e\equiv\rho_e\bmod8\), not dividing \(B\). Use
\[
 k_i=d_i\prod_{e\ni i}p_e .
\]
Require complete pin cancellation, i.e. \(\ell_p=0\) for \(p\mid B\). The sign is fixed before choosing the labels:
\[
 C_0=\prod_{p^h\parallel B}\eta_p(A)^h
       \prod_e(-1)^{(\rho_e-1)/4}.
\]
Only the labels and hence the roots vary, not \(x\). Here the denominator of the error divides \(B^2\prod_e p_e^2\) by direct clearing.

**[PROVED — PAPER] Theorem 2 (falsifiable core proposition).** If \(C_0=-1\), the exact set of edge loss vectors is
\[
 \boxed{\ \{0,1,2\}^{E(G)}\setminus\{0,1\}^{E(G)}\ } . \tag{2}
\]
Every vector on the right occurs with labels above any given bound. One may simultaneously prescribe one reduced residue class per label modulo a common \(L\) coprime to \(B\), compatible with its class modulo 8, avoiding prime factors of \(L\). The existence direction for vectors containing a 2 holds for either sign. A fixed admissible graph, seed and labels of negative sign with all pins cleared and squarefree error denominator would refute necessity. A proved impossible vector containing 2 under these hypotheses would refute sufficiency.

**[PROVED — PAPER] Proof of necessity.** All pins are cleared and every edge has height one. Apply Theorem 1. No extraneous prime can occur in the denominator.

**[PROVED — PAPER] Proof of sufficiency.** Designate one edge with requested loss 2 as the last edge. In the line graph (edges adjacent when they share a site), order the edges so every nonlast edge has a later neighbor. Decreasing tree distance from the designated edge in a spanning tree works. For each site choose its last incident edge. Construct primes in this order. The invariants are: close a pin when its site's last edge is chosen; close each earlier edge when its last neighbor is chosen. Nothing chosen later changes a closed row modulo the required power.

**[PROVED — PAPER]** At a pin \(p^h\parallel d_i\) the equation is
\[
 A G_i^2\equiv (B/d_i)^2\pmod {p^{2h}}.
\]
All other terms disappear after multiplication by \(B^2\). A unit square root of \(A\) lifts by the simple-root lifting lemma (the derivative is a unit). Thus this condition specifies an available unit residue for the current label after dividing by earlier factors.

**[PROVED — PAPER]** For an earlier edge of prime \(q\) with endpoints \(i,j\), the loss is \(2-\min(2,v_q(U_{qi}^2+U_{qj}^2))\). Indeed, after multiplication by \(q^2\) all other terms vanish modulo \(q^2\), and the two units can be cleared. Its last neighbor enters *just one* cofactor to the first power, since the graph is simple. The test becomes \(u^2 z^2+v^2\) modulo \(q^2\) for units \(u,v\) and new label \(z\). For loss 0 choose a lifted root using \(q\equiv1\bmod4\); for loss 1 add \(q\) to that root, which changes the value by a nonzero multiple of \(q\bmod q^2\); for loss 2 avoid both roots modulo \(q\), possible even at 5.

**[PROVED — PAPER]** Those prescriptions use mutually distinct prime-power moduli. Combine with the auxiliary class and the class modulo 8 by CRT. Dirichlet's theorem gives arbitrarily large primes there; exclude the finite set of reserved or already used primes. At the last edge its two own cofactors are already fixed. Take its label larger than their positive sum of squares, forcing loss 2. This also works for a single edge. This constructs actual integers and proves (2). \(\square\)

**[PROVED — PAPER] What a sign-only test can do.** With the pins enforced exactly, every possible array of edge signs \(s_e\) of product \(C_0\) is attainable if no auxiliary classes are imposed. First prescribe residues of all labels modulo \(B^2\) satisfying the pins, prime by prime using one incident variable per pin. The pin contributions to the edge signs are then fixed by reciprocity. Each adjacent pair of edges has one common adjustable symbol \(\chi_{p_e}(p_f)=\chi_{p_f}(p_e)\); flipping it flips exactly those two signs. On a connected line graph these flips generate all even changes: pair the desired flips and use paths, whose interior flips cancel. Realize the specified symbols inductively, prescribing a residue or nonresidue modulo each previous prime as well as the fixed boundary classes, by CRT and Dirichlet. The single-edge case has no flips. This proves completeness only for the projected signs, not for zero loss.

## 5. What the countermodel separates

**[PROVED — PAPER] Unbounded minimal failure.** Keep \(x=4/25\), put \(d_1=5\), all other \(d_i=1\), and take a path on \(m\ge3\) sites with all edge classes 1. Since \(\eta_5(4)=-1\), joint cancellation is impossible. For *any* edge omitted, set its loss to 2 and all others to 0. Theorem 2 gives complete cancellation everywhere else, including at 5, and \(\operatorname{den} E=p_{\rm omitted}^2\) exactly. Any smaller subcollection also has a witness. These are not independently chosen residues at different places within a witness.

**[PROVED — PAPER]** Even fix any auxiliary modulus \(L\) prime to 5 in advance. Choose arbitrarily large \(m\) with \(m-1\equiv3/25\bmod L\) and require every label \(1\bmod L\). Then the sum is \(1/25+(m-1)\equiv x\bmod L\). This covers any finite list of auxiliary moduli away from 5 by taking their lcm. It does **not** give a common profinite point for all moduli or a word approximating \(x\) in the real metric. In fact for fixed \(m\) taking every label large drives the sum to zero. The path endpoints need not even be in greedy order.

**[PROVED — PAPER] Comparison with the archived square polynomial-probe obstruction.** In the pair-overlap construction of [the archived note](../../../../math-sprint-20261215/sync-erdos282-square-greedy-notes/updates/2026-12-22/squareclass-gap-and-probe-obstructions/polynomial-probe-obstruction.md), an internal cancellation has the same two-cofactor equation used above. The weighted graph retains sizes and directional degrees but not the symbol of the *same two labels in opposite directions*. Holding a graph and its real edge weights fixed, prescribing classes 1 versus 5 for one edge changes (1) without changing a directional degree or weight. Even the prime labels can separately have the same positive logarithmic scales in either class by the prime number theorem in progressions for fixed modulus 8. This last statement is about sizes only, not simultaneous cancellation. The path example proves a gap even after strengthening independent local tests to simultaneous realizability of every proper internal subsystem. It does **not** assert that this path is the archive's specific feasible greedy height profile or that all polynomial methods fail.

**[PROVED — PAPER] Why connectedness matters.** On two disjoint edges take roots \(5p,p,q,q\), both variable primes \(1\bmod8\), and target \(4/25\). The total sign is negative, yet \((0,2)\) is impossible with the pin cleared: deleting the second edge from the list leaves both the pin and the first edge losses unchanged, and that first component alone has negative sign. A full loss elsewhere cannot pay for it.

**[EXACT COMPUTATION] Sharpness and failed converses.**

* For \(x=4/25\), roots \(5p,pq,q\), both primes \(5\bmod8\), the five vectors \((0,2),(1,2),(2,0),(2,1),(2,2)\) occur respectively at \((13,157),(13,677),(18013,13),(72613,13),(13,509)\). The pin is cleared in all five. The verifier also realizes all nine patterns \((l,2,r)\) on a longer path.
* For \(4/25\) and roots \(65,13\) both row signs are positive but the error denominator is 13. In fact, in the one-edge model \(5p,p\), exact internal cancellation would require \(p^2\mid26\), impossible for every prime. Positive sign is not a lifting theorem.
* The genuine greedy expansion \(2/41^2=1/29^2+1/1189^2\) has boundary signs \(\eta_{41}(2)=\chi_{29}(2)=-1\), whose product is positive. With the same pair but no selected pin, \(41\) must remain as a cofactor. Dropping it would falsely exclude this expansion. Replacing the numerator 2 by 10 flips the pin sign while keeping a quadratic residue at 41 and the same numerator modulo 8.
* At the three roots \(7,14,21\), the sum has no 7 in its reduced denominator, despite \(-1\) not being square modulo 7. The two-site rule does not extend by discarding a third site.

## 6. Moving seeds: an escaping factor carries the missing sign

**[PROVED — PAPER]** The authorized odd archive's [Shadows.lean](../../../../math-sprint-20261215/sync-erdos282-odd-greedy-notes/updates/2026-12-19/creative-D-shadows/proofs/Shadows.lean), especially Shift and odd_shadow, motivates the following test: make a smaller terminal seed \(y\) with a shared prefix, a multiplier \(u\equiv1\bmod M\), and \(u^2(x-y)=Mj\) with \((j,u)=1\). If \((u,\operatorname{den} x)=1\), clearing fractions shows \(\operatorname{den} y=\operatorname{den} x\cdot u^2\): modulo any prime of \(u\) only the shift numerator survives, and at any prime of the old denominator only the old numerator survives. The same applies to positive prefix remainders with denominators coprime to \(u\). This argument is elementary, not a new formal verification of that file.

**[PROVED — PAPER]** For odd greedy take \(x=2/5=1/3+1/15\) and \(y=1/3+1/(15u^2)\), \(u=1+30M\) for \(M\ge1\). The first digit is 3 and the next is the exact remaining denominator in both cases. The shift is \((u^2-1)/15\) after multiplying by \(u^2\); dividing by \(M\) gives \(2(u+1)\), coprime to odd \(u\). Thus the height test separates the seeds for any fixed cap eventually. This alone is just denominator accounting.

**[PROVED — PAPER]** There is an additional test on the square side. Replace a terminal tail \(1/D^2\) by roots \(Dp,pq,qu\), with \(D=13\), distinct split primes \(p,q\) prime to \(D\), and \(u\) prime to \(Dpq\). Suppose
\[
 p^2\equiv1\bmod D^2,\quad q^2\equiv-D^2\bmod p^2,\quad
 u^2\equiv-p^2\bmod q^2.
\]
These clear the pin and both pair rows of the *difference*. Only \(u\) remains, with full denominator \(u^2\) since its primes occur only at the last site. Theorem 1 forces
\[
 \chi_q(u)=\chi_p(2)\chi_q(2).
\]
When the right side is negative, replacing the escaping factor by 1 or by a square is impossible, regardless of the sizes of the labels. A free cofactor can pay exactly the sign that a closed model lacks.

**[EXACT COMPUTATION]** The script takes \(x=1/9+1/169\), keeps the first root 3, and uses the replacement above with \(p=677,\ q=136696793\), and
\[
 u=741565489029844529+56q^2j,\qquad j=0,1,3.
\]
In each case the displayed roots are exactly greedy and terminal, \(0<y<x\), \(u\equiv1\bmod 7\), \(u^2(x-y)\) is an integer divisible by 7 and coprime to \(u\), and \(\operatorname{den}y=1521u^2\). The escaping character is \(-1\). Taking \(j=2\) instead shares a factor 3 with the old denominator and breaks the multiplication formula. These examples share one digit, not an asserted infinite sequence of growing prefixes.

**[PROVED — PAPER] Limitation.** The weighted identity on its own accepts the corrected shadows. It is the *combination* of a fixed boundary and the return cost that distinguishes them. A relation on selected rows with all other cofactors freely adjustable would repeat the localization error. The proper-subsystem theorem gives a reason not to pursue that relaxation.

## 7. Return to the greedy rule

**[PROVED — PAPER] Real cut check.** At a square step with root \(k\ge4\) and predecessor \(k-1\) still unused, a positive outgoing error satisfies
\[
 0<E< (k-1)^{-2}-k^{-2}<k^{-2}.
\]
The upper bound uses least admissibility; the last inequality is \(2k-1<(k-1)^2\). Thus \(\operatorname{den} E>k^2\). In the clean model with cleared pins, a single leaking edge cannot suffice if \(k\) is the largest root: its prime divides a root of size at most \(k\). More generally a loss supported entirely on the last site's incident edges forces \(E=0\) for a nonnegative greedy error, since its denominator divides \(k^2\). A negative sign then rules out that configuration completely. This explains why the exact single-hole constructions cannot simply be declared greedy. Without the unused-predecessor condition the argument is invalid.

**[EXACT COMPUTATION] A fixed cut with two different obligations.** From \(2/289\) the first four roots are \(13,32,194,2856\), and the remaining boundary is
\[
 r=12143/207523155280896,\qquad
 13^2r\equiv12\bmod13,\qquad17^2r\equiv6\bmod17.
\]
The first residue has quartic sign \(-1\); the second is a nonsquare. Separately the verifier follows \(1/2\) for ten positive steps, checking the real cut inequality wherever applicable.

**[PROVED — PAPER] Corollary for that fixed cut.** Every finite square completion needs at least two further roots divisible by 17. With none the pole is absent; with one, its exponent must be one to give pole order two, but its unit part would have to satisfy \(6u^2=1\bmod17\). At 13 at least one occurrence is necessary. If there is just one, it has exponent one. Select this pin and any clean split pair rows away from the denominator of \(r\) in its incidence component, taking cofactors as in §2. Then
\[
 \prod_{\rm pairs}\chi_p(2)^{h_p}
 \ \prod_{\rm all\ selected\ rows}
       \chi_p\!\left(\prod_{i\in I_p}c_i\right)^{h_p}=-1. \tag{3}
\]
Indeed \(B=13\), and all losses in a completion vanish. In particular there must be an odd-height pair \(5\bmod8\) or a negative cofactor character at an odd-height row. This restriction allows arbitrary other primes and arbitrary length; it does not force the single-occurrence branch.

**[CONDITIONAL] A possible disproof route, stated as separate estimates.** For this seed it would suffice to establish for every finite greedy completion of the displayed cut both (i) at most one further multiple of 13, and (ii) in its 13-component, selecting all eligible pairs away from the denominator, no odd-height clean pair \(5\bmod8\) and no negative odd-height cofactor character. Then (3) contradicts termination. These are stronger than needed. There is no evidence here that both estimates hold; in particular arbitrary cofactors offer many ways to violate (ii). They are not axioms of the theory.

**[OPEN] More useful intermediate problems.**

1. Derive effective restrictions on returns of a specified prime power after an observed cut, including raises to higher tiers. Even the number of further 13-multiples in the example is not controlled by this work. A second 13-multiple defeats the simple pin route.
2. For several cuts at once, keep one incidence table and the same cofactor residues wherever the same root reappears. Bound how many negative boundary requirements one non-clean prime can satisfy. A bound merely counting rows separately would double-count shared factors. There is no such bound proved here.
3. Replace a two-site row by a justified constraint on all top units and lower tiers when needed. The triple example disproves naive pairing. Handle the prime 2 and nonsplit primes rather than assuming the split model exhausts the orbit.
4. Compare the resulting *necessary* support of defects with what a suffix can actually absorb under real greedy spacing. The real cut gives a lower bound, not the missing competing upper bound. In particular unrestricted CRT constructions have no simultaneous size control. No passage from finite survival to infinity is supplied.

**[OPEN] Verdict.** Retain the inverse theorem as a theory of one arithmetic obstruction. Reject the sign as a standalone termination criterion, and reject a roadmap that merely postulates nonvanishing of some loss for every candidate terminal word. For a small real error, that would hide the original difficulty in a new name. No transfer to the odd conjecture beyond the shadow comparison is claimed.

## 8. Provenance and reproducibility

**[PROVED — PAPER] Comparison with established mathematics.** Quadratic reciprocity, the supplementary law for 2, simple-root lifting, CRT, Dirichlet's theorem and the fixed-modulus prime number theorem are classical inputs, not contributions here. D. S. Dummit, E. P. Dummit and H. Kisilevsky, [*Characterizations of quadratic, cubic, and quartic residue matrices*](https://arxiv.org/abs/1512.06480), study realizable symbol matrices; the symmetric split-prime freedom in §4 is an instance of that theory, not a new reciprocity theorem. The even-flip argument is ordinary graph incidence over \(\mathbb F_2\). G. Martin and Y. Shi, [*An algorithm for Egyptian fraction representations with restricted denominators*](https://personal.math.ubc.ca/~gerg/papers/downloads/AEFRRD.pdf), treat an input multiset of allowable denominators. Here it is the prime labels themselves that are constructed, with prescribed **reduced error exponents** and a fixed rational boundary.

**[PROVED — PAPER]** The conclusion is also narrower than an integral local-global obstruction in the sense of Colliot-Thélène and Xu, [*Brauer–Manin obstruction for integral points of homogeneous spaces and representation by integral quadratic forms*](https://arxiv.org/abs/0712.1957). No adelic point on a fixed scheme or Brauer class is constructed. The witnesses vary with the omitted equation. Nor is this an Arakelov slope or subspace theorem argument: it detects a finite sign without asserting any height gain from asymptotic degrees. The proposed contribution is the pin/cofactor identity tied to full denominator loss, its sharp inverse spectrum, and the common-boundary tests above. Priority for this combination is not established.

**[EXACT COMPUTATION]** From the workspace root, with assertions enabled:

    python3 -B theory-exploration/round2/r2-T/verify_r2_t.py

**[EXACT COMPUTATION]** The run exited 0. It checks 2,688 packet instances (1,344 negative) with sign transport at every interior cut, all 1,094 nonempty labelled simple graphs on 2 through 5 vertices for the sign-flip span, the two- and three-edge constructions, failures of stronger claims, exact greedy words, and both shadow tests. Integer trial division is used only for the prime labels tested; the large escaping factors need not be prime. No external packages, network, numerical approximation or Lean execution are involved.

