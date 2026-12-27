SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R80-O | Two forced departures in residual rows

Assume the two-rise menu in [§4](report.md), also valid under assertion 3 of [the addendum](extension.md). These conclusions are local necessary conditions, not an exclusion of either row.

**A positive peak with $h=42$ loses at least 13 on the very next step.** In fact the mod-5 substitution of §4, *with the preceding rise*, gives $(P,Q,B)=(4,3,4)$ modulo 5. At $C=B+3$ and $D=B+6$ we have $b_C=3bPQ$, $Cx=b_C+D$ and $b_D=b_C x$, with x the choice at C. Thus $(D,b_D)=(0,3)$ modulo 5. Also $s=1807$ and $B\equiv2\bmod3$, so the R76 table forces $B\equiv2,6\bmod8$, hence $4\mid D$. For the next jump j with unit cancellation, $j\equiv2\bmod5$ from the subtraction at D, and $j\equiv3\bmod8$ by the doubled congruence at D following a rise of 3. Hence $j\equiv-13\bmod40$ and $j\le3$ gives $j\le-13$. With nonunit cancellation the new height is below $2D/3$ anyway. Consequently a third rise in the positive peak branch requires $h\ge50$.

**At $h=-19$ a forced future lane change cannot be isolated.** No preceding rise is required here. Put $T=M+7z$ as in §4. Since $7|f|=1197$, $d=1029$, $C<A$, we have
$$
 T/H < (1-1197/C)A/(3B)+O(1/P)\le1/3-56/B+O(1/P).
$$
There is an actual first reach of $T+500$ before or at the input of the loss, by (1) in the main report (or (B) with $B\epsilon_k<1$ in the addendum). The gap $T,T+7$ therefore has an actual last-entry word as in §2. Its offsets strictly inside the gap can only be $1,3,4,6$, starting at 1 and ending at 6. In order to reach 6 one must first reach 3, and the first such arrival must be $4\to3$ since signed jumps are odd and rises at most three.

At each of the four joint residue pairs remaining for $h=-19$ in the main report, the height $N=T+4$ before this $-1$ satisfies $N\equiv6\bmod8$. An actual word with 57 jumps of $+3$ immediately before that unit fall and 34 jumps of $+3$ immediately after is impossible. Indeed all these steps would have cancellation one, and all denominators and choices are odd. Work modulo 512. Given a state x and output y, the step with odd choice u and odd denominators b, $b'$ requires
$$
 xu=b+y,\qquad b'=bu .
$$
[Forward enumeration](lane_window.py) tries all $N\equiv6\bmod8$ and all initial odd b, admitting every lift through each division. No residue survives at $(57,34)$; four or two survive after reducing the left or right length by one, respectively. [Reverse enumeration](lane_probe.py) independently starts with all final odd denominators and solves $(2b+y)^2\equiv y^2+4xb'\bmod2048$, obtaining the same rejection. This script also checks the mod-5 peak projection. The extra nearby deviation need not itself be downward.
