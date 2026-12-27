SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R38-O | A second descent after the first loss

Use the original odd greedy fresh reduced suffix and the hypotheses of [R35](../../round35/r35-O/report.md): infinite survival, unbounded numerators, eventual rises at most three and $\limsup_{a_i\to\infty}g_i^{3/2}/a_i\le91/20$. Write t for the selected first loss there, $P$ for the lost prime and $H=P^3$. Then $a_t\asymp H$, $g_t=P^2$, and the old estimate $g_t a_{t+1}<2a_t$ gives $a_{t+1}<2P$.

**Claim.** For these same losses,
$$
 \min\{a_j:j\ge t+1,\ \max_{t+1\le i\le j}a_i\le100P\}
 \le P^{1/3+o(1)}=a_t^{1/9+o(1)} .
$$
At most $O(\log P)$ tracked loss steps are needed for each fixed positive exponent tolerance. This is a statement about a **later visit**, not a single-step bound or a bound on elapsed time. There is no assumption on the rate of CRT saturation. The limsup hypothesis has not been removed.

## 1. Keep the last cofactor too

The cofactors $u_2,\ldots,u_l$ in R35 are pairwise coprime odd numbers greater than three, prime to 3. They all occur in the evolving denominator before t, with no intervening cancellation. Put $U=u_l$. Then
$$
 P^{1/3}<U\le25P^{2/3}<P,\qquad u_i\le P^{1/3}\quad (2\le i<l)
$$
for large P, by $u_{i+1}<25u_i^2$. Thus all these factors remain after $g_t=P^2$. For a fixed positive J keep $u_l,\ldots,u_{l-J}$, which exist for large P, and write M for their product. Running the recursion backwards,
$$ \log M\ge (2-2^{-J})\log U-O(J). $$
Indeed $\log u_{l-j}\ge 2^{-j}\log U-\log25$. Each prime power in M is at most U. All tracked powers with base exceeding $P^{1/3}$ together divide U. More than one such base is allowed.

## 2. Stop while the large prime may still remain

Maintain for each prime in M a tracked exponent equal to the minimum of its initial exponent in M and every actual denominator exponent seen since $t+1$. It never increases. Let W be the product of the currently tracked powers. Stop at the first time
$$ W\le U^2/P^{1/3}. \tag{1}$$
Before this event at least two primes remain, since each individual tracked power is at most $U<U^2/P^{1/3}$. The next tracked decrease must occur in finite time: otherwise two such primes would persist forever and their shifted CRT barrier from [R35 §2](../../round35/r35-O/report.md) would contradict unboundedness. The number of decreases is at most $\log M/\log 5=O_J(\log P)$.

Starting at height Y immediately after the preceding decrease (initially $Y=a_{t+1}$), choose a prime p that pays at the next decrease, and s the smallest other tracked prime at the start. Until that decrease the two primes persist. **All** heights through its input are below $Y+3ps$ by the shifted barrier, including when there were untracked losses in the meantime. This also holds if p is identified retrospectively.

Suppose the tracked exponent of p drops from h to $h'<h$. Its actual old exponent $e\ge h$ must equal the order of the choice at p for a loss to be possible. Its order in g is $2e-h'\ge 2(h-h')+h'\ge h+1$ by the [valuation law](../../../../math-sprint-20261215/sync-erdos282-odd-greedy-notes/docs/THEORY_REPORT.md). With $f=2/g\le2/25$, the new height is below
$$ fY+3fps\le fY+6s/p^h . \tag{2}$$
If $s\le P^{1/3}$, the added term is at most $6P^{1/3}$. Otherwise all tracked powers except that of p divide U jointly, so $W=p^h R>U^2/P^{1/3}$ with $R\le U$. Thus $s/p^h\le U^2/W<P^{1/3}$. This is why we stop at (1) and why using the paying prime in the shifted bound matters.

By geometric summation every height just after a decrease is at most
$$ 2P\prod f+7P^{1/3}, $$
with the product over all tracked decreases so far. Before a payment, $ps\le25P$ if one base exceeds $P^{1/3}$ and the other does not; if both exceed $P^{1/3}$ then they divide U and $ps\le U$. These bounds and the shifted estimate keep all intermediate heights below $100P$ for large P.

## 3. Total payment

At each decrease the product of the squared ratios of tracked powers divides g. If any decreased exponent stays positive, the extra factor of at least five pays for the numerator 2 in f. Otherwise charge the factor 2 to one newly erased prime. No erased prime is tracked again. Therefore at stopping,
$$
 \prod f\le2^{\omega(M)}(W/M)^2
 \le P^{o_J(1)}\big(P^{-1/3}U^{2^{-J}} e^{O(J)}\big)^2 .
$$
Here $2^{\omega(M)}=P^{o_J(1)}$ for fixed J because M is polynomial in P and the product of k distinct primes is at least $k!$. The estimate includes the empty product if (1) already held initially. This proves an upper bound $P^{1/3+(4/3)2^{-J}+o_J(1)}$ for the stated minimum. Taking J arbitrarily large after fixing the desired tolerance proves the claim.

[Valuation checks](payment.py) · [scheduling model](threshold.py) · [audit](../r38-redteam/audit_o.py). The initial scheduling model uses a one-large-prime subcase only; the proof and audit also allow several such bases. Even an infinite succession of these descents could be interspersed with long climbs. The result does not exclude such recovery.
