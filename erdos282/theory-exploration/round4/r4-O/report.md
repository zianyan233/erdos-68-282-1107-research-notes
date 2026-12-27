<!-- SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude -->
<!-- Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved. -->

# R4-O · Forced returns of sums on all old clocks

[PROVED — PAPER] **Result.** On a fixed bounded-head infinite trajectory, every sufficiently long block has two different unordered pairs of choices with the same sum **simultaneously modulo every past denominator cube**. In fact a block of length $t$ has only $O_A(t)$ joint pair sums. For arbitrary cardinality $r$, (5) gives $O_A((r+1)(rt+1))$ joint sums, hence $O_A(t^3)$ for the middle layer $r=\lfloor t/2\rfloor$ and $O_{A,r}(t)$ for fixed $r$. On unrestricted trajectories, avoiding equal-cardinality subset returns costs explicit head, gap and erasure factors; in particular a block with no such return on its starting cube needs peak head at least $(1/18-o(1))t$. In the R3-O (5) window we can identify exactly which sums coincide on a specified quotient of the joint clock.

[PROVED — PAPER] **Separation, not just a failed row check.** Fix **one** R3-O Theorem 3 model, with any fixed switching time. At density one of its later turn starts, even the subset sums of the next $m$ first-of-turn content choices are all distinct modulo the starting denominator **itself**, for every fixed $m$ (and a slowly growing $m$ below). Even relations with coefficients in $[-2,2]$ disappear. Thus its bounded heads, fees, valuation transport and local equations do not imply the additive compression above.

[OPEN] These are returns of sums, **not** a forbidden return of two individual choices. No forced budget overrun, exclusion of either high regime, or solution of #282 follows.

## 1. The joint clock with erasures

[PROVED — PAPER] Use the fresh suffix of R3-O §1: $a_i/b_i$ is reduced, $b_i$ odd, $x_i=b_i/a_i>3$, and $n_i$ the least odd integer at least $x_i$. An infinite distinct-choice path reaches this situation: a positive limiting remainder or eventual perpetual blocking would entail a divergent consecutive odd tail; after a fresh $n_i\ge5$ the next threshold exceeds $n_i(n_i-2)/2>n_i$. Only **positive-to-positive** rows occur below. Set
$$
 d_i=a_i n_i-b_i=g_i a_{i+1},\quad
 g_i=\gcd(d_i,b_i n_i)=\gcd(d_i,b_i^2),\quad
 b_{i+1}=b_i n_i/g_i,\qquad
 s_i=d_i/a_i\in(0,2),\quad c_i=1/s_i.
$$
The second gcd follows by multiplying by $a_i$, a unit modulo $d_i$. Thus $n_i=s_i+x_i$ and $x_{i+1}=x_i+c_i x_i^2$. A terminal head 1 subtracts $1/b_i$ exactly, with no positive-row fee or clock increment.

[PROVED — PAPER] Fix $h\le k$ and a block $I=[k,k+t)$ of $t\ge2$ choices. Write $I^-=[k,k+t-1)$, omitting just the last increment. Define
$$
 M=\operatorname{lcm}_{h\le u\le k} b_u,\quad B=b_k,\quad R=M/B,\quad
 G=\prod_{h\le i<k}g_i,\quad F=\operatorname{lcm}_{i\in I^-}g_i,
 \qquad j=\gcd(B,F),\quad D=B/j,\quad J=Rj=M/D.
$$
A joint observation is one residue modulo $M^3$, not a product of independent clocks. The exact loss estimates are
$$
 R^2\mid G,\qquad J\mid\operatorname{lcm}_{h\le i<k+t-1}g_i,
 \qquad G a_k < 2^{k-h}a_h\quad(h<k). \tag{1}
$$

[PROVED — PAPER] For each prime separately, start at its **maximum** old order in $M$, not necessarily at $h$. Unequal orders in $b_i,n_i$ leave the larger order after subtraction. A drop $e\to e'$ needs a tie and charges $2e-e'\ge2(e-e')$ in $g_i$. Sum drops to $k$ to get $R^2\mid G$. If the maximum was lost, its first drop paid at least that entire maximum in one fee; otherwise the exponent in $J$ comes just from $j$. This proves the lcm statement. Multiply $g_i a_{i+1}<2a_i$ for the last bound. Different primes can have different peak cuts.

[PROVED — PAPER] Put
$$
 H=\operatorname{lcm}_{i\in I}a_i,\quad L=\operatorname{lcm}_{i\in I^-}d_i,\quad
 U_i=H s_i,\qquad V_i=L\sum_{k\le q<i}c_q,\qquad W=V_{k+t-1}.
$$
The two integer coordinates are a phase and a strictly increasing clock. For any multiset $P$ of slots let $n(P),U(P),V(P)$ denote their sums with multiplicities.

[PROVED — PAPER] **Theorem 1 (joint decoding).** For multisets of the same positive size $r$ $P,Q$ in $I$,
$$
 (U(P),V(P))=(U(Q),V(Q))\quad\Longrightarrow\quad
 n(P)\equiv n(Q)\pmod {D^3}. \tag{2}
$$
The converse holds if
$$
 D^2>2rH,\qquad D>j^2 rW. \tag{3}
$$
Consequently each signature gives at most $J^3$ full joint residues, even without (3); under (3) different signatures cannot merge even on the quotient. No coprimality of $J,D$ is required.

[PROVED — PAPER] **Proof.** For $p\mid D$ write $e=v_p(B)$ and $f=v_p(F)<e$. If the current denominator has order $e$, the gcd with its square gives $v_p(d_i)=v_p(g_i)\le f$ on $I^-$. Thus $a_i$ is a unit, $v_p(n_i)=v_p(d_i)$, and the next denominator still has order $e$. Induct through the last cut. Then $v_p(x_i-x_k)\ge2e-f$ by summation, and each $c_i(x_i^2-x_k^2)$ has order at least $3e-2f$. Hence, as a rational congruence at these primes,
$$
 n_i\equiv s_i+x_k+x_k^2 V_i/L\pmod {D^3}. \tag{4}
$$
This uses $3e-2f\ge3(e-f)$, not inversion of a fee. Even $x_k^2 V_i/L$ has order at least $2e-f\ge2(e-f)$. Subtract the two sums to prove (2). Conversely a coincidence first gives $D^2\mid\Delta U$; $|\Delta U|<2rH$ makes it zero. Multiplying the remaining congruence by $a_k^2 L$ gives $D^3\mid B^2\Delta V$, so $D\mid j^2\Delta V$. Now $|\Delta V|\le rW$ proves the claim. The reduction from $M^3$ to $D^3$ has fibers of size $J^3$.

[PROVED — PAPER] **Connection to the fixed seed.** With $T=2^t a_k$, the row budget gives $H\le T^t$, $L\le T^{t-1}$, $j\le F\le T$ and $W\le(t-1)T^{t-1}$: in each $La_i/d_i$ bound $L/d_i$ by the product of the other $t-2$ gaps. Thus R3-O (5), $B>2tT^{t+3}$, implies (3) simultaneously for $1\le r\le t$ (use $t-1<T$). In particular singletons stay distinct because $V$ increases. For one fixed seed $x_k\ge2(x_0/2)^{2^k}$ and $a_k\le2^k a_0$ by the recurrences. Thus the same argument applies at every sufficiently late $k$ with $t=\lfloor c2^{k/2}\rfloor$, $0<c^2<\log_2(x_0/2)$ and $c>0$: the normalized base-two log of $t(2^{t+k}a_0)^{t+3}$ tends to $c^2$ after division by $2^k$. No choice of a new seed is made.

[PROVED — PAPER] **Model test.** Use the prescribed index-5 data $(a,g,d)=(26,1,43),(43,3,78)$, one pair per turn. In two genuine turns followed by the first switched even choice, $U$ is constant on the three even slots and $V$ is affine in the turn number. With $B_-$ the first of their denominators, $9\mid B_-$ and $D=B_-/3$. All three denominators are multiples of $B_-$. Instead of (2), for $\Delta=N_0-2N_1+N_2$ in turn notation one gets $26\Delta\equiv12\cdot43=516\pmod{B_-}$, because the last $26N_2$ is $13(B_2+43)$. Since $B_-\mid D^3$, this contradicts (2) for $B_->516$. For switches with less history, §3 tests the entirely post-switch block. The accounting (1) alone passes on the model; it is not the new invariant.

## 2. What is actually forced

[PROVED — PAPER] **Theorem 2 (returns or cost).** Select any $m$ slots in $I$ and let $q$ be their number of distinct phases. The number of joint pair sums, allowing diagonal pairs, and the number of joint sums of $r$ distinct selected slots satisfy respectively
$$
 S_2\le J^3 {q+1\choose 2}(2W+1),\qquad
 S_{[r]}\le J^3(2rH+1)(rW+1). \tag{5}
$$
Indeed count phase sums and clock sums, then apply (2). If $P={m+1\choose2}$, at least $P^2/S_2-P$ ordered pairs of **different** unordered pairs coincide, by Cauchy–Schwarz on the multiplicities. The same argument works for subsets. When (3) holds for singletons, distinct coincident pairs cannot share a slot. These are genuine nonzero ordinary carries: once $n_k\ge7$, $n_{i+1}>2n_i$, so different pairs have different ordinary sums by their largest differing slot, as do distinct subsets. Their differences on collision are nonzero multiples of $M^3$.

[PROVED — PAPER] **Bounded but high.** With all heads from $h$ through the block at most $A$, write $\Lambda(v)=\operatorname{lcm}(1,\ldots,v)$. Then $H\mid\Lambda(A)$, $L,J\mid\Lambda(2A)$ by (1), $W\le t A L$ and $q\le2A^2$ by counting $(a,d)$. For $m=t$, (5) gives $O_A(t)$ pair sums and $\Omega_A(t^3)$ nontrivial pair coincidences for large $t$. For arbitrary cardinality $r$, (5) gives $O_A((r+1)(rt+1))$ joint sums, hence $O_A(t^3)$ for the middle layer $r=\lfloor t/2\rfloor$ and $O_{A,r}(t)$ for fixed $r$. Taking $h=0$ includes **all** past cuts; a finite preperiod can be included by increasing $A$. The result applies even if heads $\ge43$ recur arbitrarily late, with no supposition of eventual periodicity. It also applies to positive-density selections within a block, e.g. every other slot.

**Sharpness (R4-RT audit).** Genuine bounded-head blocks of $m$ index-5 turns ($t=2m$, $9\mid B$, $h=k$, $B$ large enough for (3)) yield exactly $(m^3+2m+3)/3$ distinct middle-layer quotient residues modulo $D^3$. Even on any hypothetical fixed bounded infinite trajectory, sufficiently late even-length blocks force $\Omega_A(t^3)$ distinct middle-layer quotient residues modulo $D^3$.

[PROVED — PAPER] **Unrestricted heads.** Write $A=\max_{k\le i<k+t}a_i$, excluding the history for now. If the middle layer of all $t$ slots has no return, the largest binomial coefficient is at least $2^t/(t+1)$, so (5) gives
$$
 2^t\le12t^4 A H L j^3 R^3,\qquad
 \left(\frac{2^t}{12t^4 A H L j^3}\right)^2\le G^3. \tag{6}
$$
Here $2rH+1\le3tH$, $rW+1\le2t^2 A L$. In particular if $h<k$ and the left side of the second inequality is at least $(2^{k-h}a_h/a_k)^3$, a return is compulsory. This charges the actual historical loss, not every fee as an erasure.

[PROVED — PAPER] For the starting cube alone ($h=k$), or taking $A$ over the whole cohort instead, (6) implies
$$
 t\le18 A+\log_2(12t^4 A). \tag{7}
$$
Indeed $\Lambda(v)\le4^v$: the lcm divides $\Lambda(\lceil v/2\rceil){v\choose\lfloor v/2\rfloor}$ since any missing highest prime power above the ceiling contributes one carry in the factorial quotient and the preceding power is at most the ceiling. Induct using the binomial bound $2^v$ for even $v$ and $2^{v-1}$ for odd $v$ (two central terms). Apply this to $H,L,J$ with exponents $2A,4A,4A$ respectively. Along growing no-return blocks this forces $A\ge(1/18-o(1))t$ by separating $A\ge t$ first. On the fixed-seed windows of §1 this is a peak of order at least $2^{k/2}$ **if** the middle layer avoids a return on the starting cube. Unboundedness by itself implies neither avoidance nor a contradiction.

[PROVED — PAPER] **Why no forbidden singleton follows.** In the decoding range every forced equal-size relation has equal phase sum and equal clock sum. Two distinct singletons cannot do this, but the integer clock permits many balanced pairs. For the index-5 even slots $V$ is an arithmetic progression. For $m=13,r=6$ there are at most $r(m-r)+1=43$ index sums, by the extreme subsets. With $9\mid B$ all old denominators within the stabilized turn chain divide the latest one, $J=3$, and $27\cdot43=1161<1716={13\choose6}$. Thus a full return is compulsory. The switched model violates even this finite conclusion in §4; the next section proves a separation on each fixed infinite model.

### A full-clock carry visible in seven turns

[PROVED — PAPER] For a genuine index-5 block beginning at a 26-cut with $9\mid B$, let $n^{(r)}$ denote the first choice of turn $r$. Then
$$
 B^3\mid n^{(0)}-2n^{(3)}+n^{(6)},\qquad
 v_3(n^{(0)}-2n^{(1)}+n^{(2)})=3v_3(B)-2. \tag{8}
$$
Require the indicated rows to exist. At primes of $B$ other than 3, (4) at full precision applies since their fee orders vanish. At 3 put $y=x/3$ and $v_3(y)=s=v_3(B)-1\ge1$. The turn map $f$ is the composition of $y\mapsto y+3c_i y^2$ for $c_i=26/43,43/78$ in that order. Both coefficients are 3-integral; their sum $\alpha=3877/1118$ is a unit. For $E=f-\mathrm{id}$, $E(y)$ has order $2s$, $E'(y)$ has order $s$ and higher Taylor terms in $E(y+E(y))-E(y)$ have order at least $4s$. Thus the second difference has order $3s$. For $f^3-\mathrm{id}$ (three iterates) the quadratic coefficient is $3\alpha$, so displacement and derivative have orders at least $2s+1,s+1$ and the second difference has order at least $3s+2$. Multiply by 3 to return to $n=x+43/26$. This proves both assertions. The spacing-one loss explains why one cannot silently replace $D$ by $M$ in (2).

[PROVED — PAPER] **Model test.** In the post-switch notation below, twice the spacing-three difference reduces modulo the switch denominator to $43(1-2C^{21}+C^{1365})$, not a formal zero. The density result below rules out (8)'s full return at almost all later starts, not merely for three chosen fixtures.

## 3. A fixed local model has the opposite additive behavior

[PROVED — PAPER] **Theorem 3.** Fix the model of R3-O §4.2 once and for all, including its $K$ and integer $b_*$. Renumber **turns** from the switch. Let $X_r$ be the 26-cut denominator content, $N_r$ the first digit content and $P_r$ the second digit content divided by 3. For any fixed $m$, outside a set of starts $r$ of natural density zero,
$$
 \sum_{i=0}^{m-1}\epsilon_i N_{r+i}\not\equiv0\pmod {X_r}
 \quad\text{for all }0\ne\epsilon\in\{-2,-1,0,1,2\}^m. \tag{9}
$$
Thus the projected model violates **both** bounds in (5) at density one of turn starts: choose $m$ large, take $t=2m$ and the first digit of each turn. Distinct pair sums and all binary subset sums already separate on this weaker modulus. In particular this is not a comparison of two moving-seed families.

[PROVED — PAPER] **Proof, step 1: the unit that content loses.** Write $E_r$ for the ordinary auxiliary rational denominator at the turn start, not the content. R3-O (8) gives
$$
 E_0=1,\quad C=43\cdot13^2=7267,\quad E_{r+1}=CE_r^4,
 \quad 2N_r=X_r+43E_r,\quad
 3P_r=X_rN_r+1014 E_r^2,\quad X_{r+1}=X_rN_rP_r. \tag{10}
$$
Indeed the intermediate auxiliary denominator is $13E_r^2$ and $78\cdot13=1014$. The factors $N_r,P_r$ are prime to the old content, each other and all previous such factors by R3-O Theorem 3 (the carried 3 has been removed). They are odd and prime to $3\cdot13\cdot43$. In particular $X_r\mid X_{r+i}$, so the future $2N_{r+i}$ reduce to $43E_{r+i}$ modulo $X_r$. The actual local coordinates instead obey the ordinary phase rule at each place; one may not substitute them for these integers.

[PROVED — PAPER] **An every-turn check on (8).** In contrast to the genuine order $3v_3(X_r)-2\ge4$, the projected spacing-one second difference has order **exactly 2 at every post-switch start**. Indeed $9\mid X_r$, $E_r\equiv1\pmod3$ and (10) give $N_r\equiv P_r\equiv2\pmod3$, so $X_{r+1}\equiv X_r\pmod{27}$. Put $w=CE_r^3=C^{4^r}\equiv4\pmod9$ since $C\equiv4\pmod9$. The second difference of $E$ is $E_r(1-2w+w^5)$; substituting $w=1+3u$, $u\equiv1\pmod3$, gives $1-2w+w^5\equiv9(u+10u^2)\equiv18\pmod{27}$. Now use $2N=X+43E$. This calculation distinguishes the projected integers, not the true 3-adic coordinates.

[PROVED — PAPER] **Step 2: a growing supply of long periods, not an assumption on prime values.** For $r\ge1$, $E_r\equiv3\pmod8$. If both $N_r,P_r$ were 1 modulo 8, the first choice equation would give $X_r\equiv1\pmod8$, and the second would give $3\equiv1+6\pmod8$, impossible. Thus every turn from 1 supplies a distinct prime $p\not\equiv1\pmod8$ dividing $N_rP_r$. For these odd primes $v_2(p-1)\le2$.

[PROVED — PAPER] If $E_i\equiv E_{i+d}\pmod p$, then $CE_i^3=C^{4^i}$ gives $\operatorname{ord}_p(C)\mid 4^i(4^d-1)$. Its 2-part divides 4, so
$$
 p\mid C^{4(4^d-1)}-1. \tag{11}
$$
For $1\le d\le l$, the product of these positive integers has fewer than $70\cdot4^l$ distinct prime divisors: use $C<2^{13}$ and $52\sum_{d=1}^l(4^d-1)<70\cdot4^l$. Consequently if $R_0-1>70\cdot4^l$, among the primes already installed by turn $R_0$ there is one for which **every** $l+1$ consecutive $E$ values are distinct modulo $p$. Only this one prime is needed throughout the following interval. No converse to (11) is used.

[PROVED — PAPER] **Step 3: count the exceptional starts.** For $R_0\le r<2R_0$, a violation of (9) makes $E_r$ a root modulo that prime of one of the polynomials
$$
 \sum_{i<m}\epsilon_i C^{(4^i-1)/3} Z^{4^i}.
$$
The exponents are distinct and every nonzero coefficient stays nonzero. There are fewer than $5^m$ polynomials of degree at most $4^{m-1}$. Grouping into runs of $l+1$ distinct arguments bounds the number of bad starts by
$$
 \left(\left\lfloor R_0/(l+1)\right\rfloor+1\right)5^m4^{m-1}. \tag{12}
$$
Take $l=\lfloor(\log_4 R_0)/2\rfloor$ for large $R_0$. The fraction tends to zero even for $20^m=o(\log R_0)$, for example $m=\lfloor\tfrac12\log_{20}\log R_0\rfloor$. Summing dyadic blocks gives density zero for fixed $m$ (and the displayed dyadic growing choice). This proves (9). The installed primes here serve to distinguish the discarded **units** in (10); their number alone says nothing about an ordinary orbit's additive energy.

[PROVED — PAPER] **Boundary of the obstruction.** On a genuine bounded trajectory, (2) forces the same pair of subsets to work at every old cut after accounting for the finite fiber. On the model, a new exceptional-place multiplier is repeatedly squared and survives reduction even at unchanged places. Long-period detection of this multiplier proves (9). Conversely, many balanced additive returns are compatible with an injective singleton clock: the index-5 quotient is already an example of this distinction. The argument does not turn a balanced relation into an unbalanced one.

## 4. Exact controls and scope

[EXACT COMPUTATION] From the lab root, with assertions enabled:

    python3 -B theory-exploration/round4/r4-O/verify_r4_o.py

[EXACT COMPUTATION] The verifier uses only standard-library integers and fractions. It checks peak losses for every old interval, then both extreme cohorts $h=0,k$ for each block, including one-slot controls. It tests (4) after rational cancellation, fibers and inverse decoding for pairs, middle subsets through length 9, the bounds and the R3 sufficient test. It also checks the two-phase middle-layer count against explicit subset signatures for $1\le m\le6$. The three counts below are cohort-block checks, checks satisfying R3 (5) with $t\ge2$, and old intervals with $R>1$ (not distinct erasure events).

| Tier | Seed or family | Counts |
|---|---|---|
| [EXACT COMPUTATION] | $395/3719$, peak 5024, fees ending $3,5,7,25,1$ | 144, 34, 11 |
| [EXACT COMPUTATION] | $19636/373095$, fees $3,3,9,3,3,3,3,15,3$ | 81, 14, 0 |
| [EXACT COMPUTATION] | $26/22149592695$, cut 6; replacement | 49, 24, 0; 49, 0, 0 |
| [EXACT COMPUTATION] | $157/1137$, cut 7; replacement | 64, 8, 0; 64, 0, 0 |
| [EXACT COMPUTATION] | $9,9^2,\ldots,9^{2^m}$, $m=1,2,5,9$ | $m^2,0,0$ in each run |

[EXACT COMPUTATION] For the two `Shadows.lean` controls the cut remainder is $2/B$. The verifier replaces it by $1/(Bh_1^2)+1/(Bh_2^2)$ using $h_i=1+2m_0\operatorname{lcm}(b_0,\ldots,B)\prod_{j<i}h_j^2$ (lcm over the cuts), $m_0=8\cdot3^4\cdot5\cdot11\cdot13\cdot29\cdot41\cdot43$. It checks Shift, Match, Tracks and EndAt directly: square scaling, modular coordinates, common positive decrease, preserved digits and fees on the prefix, and exactly two replacement subtractions. Both starts are audited separately. No Lean build was run. The tower controls have constant denominator $9^{2^m}$ and positive fees equal to their choices. At $2/15$ the sole positive-row digit is 9, but the terminal digit 45 also has 3-part 9. No positive-row bound is applied to it.

[EXACT COMPUTATION] A genuine finite 15-turn control uses the returning roots of $(X+43)^2+2028$ as in R3-O §4.1, with the first two turns evaluated literally and the remaining 13 carried modulo the old cube times all required division factors. At the 13 selected slots the 1716 six-sets give **43** clock ranks and **307** full joint residues. All 13 singletons differ. The spacing-three and exact spacing-one tests (8) pass at seven starting positions for the common old modulus.

[EXACT COMPUTATION] For $K=1,2,3$ the original denominators $3855159,1113371775,1279823121495$ replay to the genuine exit and terminal subtraction. At the switch the content denominator has respectively 72, 399, 2230 bits. Five switched rational rows verify the content formulas and projected gcd fees; for $K=2,3$ the first switched row has $26N\equiv4$ instead of $B+43\equiv3\pmod5$. For each model **all 8192** binary sums on the 13 even slots differ already modulo the switch denominator, and all nonzero coefficient tests in $[-2,2]^7$ avoid zero. The spacing-one second difference has 3-order 2 instead of 4; the spacing-three difference is nonzero even modulo the switch denominator. For the last two models, primes 5683 and 3119 enter on post-switch turns 18 and 15 (zero based); the $E$ periods from the next turn are 1419 and 779, with respectively 12 and 9 starts having a repeated unordered pair sum among four slots modulo that prime. The verifier tracks $E$ itself rather than inferring its period from $CE^3$.

[EXACT COMPUTATION] Final verifier line: `[EXACT COMPUTATION] PASS`; exit status 0. Finite examples check the calculus, not the infinite claims.

[OPEN] **Remaining forcing question.** In the bounded high regime the linear-size pair spectrum is compulsory, but no lower bound here contradicts it for the actual ordinary integers. In the unbounded regime neither (6) nor the telescoping budget restricts all possible simultaneous growth of $H,L$ and the peak. The missing step is a reason on the **same seed** why the balanced relations must fail or force an individual coincidence or unaffordable erasure. This is separate from the low-cycle exclusions in the archived ceiling-42 reduction. No infinite rational witness or termination theorem is claimed.
