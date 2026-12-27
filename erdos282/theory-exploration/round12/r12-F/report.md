SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R12-F · Common origin: a ten-root price and a sliding replay bound

## 1. Hard Acceptance Gate verdict

**[PROVED — PAPER] PASS (iii).** Three successive near-resonances of a specified kind force a large denominator in **one common ten-root cell**. The obstruction is a directed graph modulo 5 on the actual remainders. It needs neither square markers nor a fixed growth constant. There exist infinite strict square-greedy words triggering the obstruction, even with nonconvergent step factors. No such word admits an infinite locking chain, even one skipping every obstructed cut. See §§2–4.

**[PROVED — PAPER] Also (i), for a specified address family, not the whole cycle.** On the actual cycle $O$, reserve just one binary choice every $B$ laps at 13. A deterministic rule for those choices forces, at *every* starting lap, least integer replay of order the full modulus, both at 13 and jointly with the other simple data. All other bits can be arbitrary, including adversarial. There is an explicitly coded short-match subfamily with computable members and no deletion of algebraic or countably many exceptional streams. See §§5–6. This is a sufficient rule for exclusion, not a necessary description of excluded addresses.

**[OPEN]** Neither (ii) nor (iv) is claimed. In particular the rule does not constrain a stream allowed to ignore the reserved decisions. Neither original question is settled. The two arguments below are separate; no entropy or typical-orbit inference is used.

Read-only inputs: [R11-F](../../round11/r11-F/report.md) O1–O2, X1–X4; [R11-O](../../round11/r11-O/report.md) §§2,4–5; [R11-X](../../round11/r11-X/report.md) §§2–5; [R11-RT-F](../../round11/r11-redteam/report_F.md) F1, V1–V2. Comparisons of progress are internal, not external priority claims.

## 2. Square: one rational lift pays for all three transitions

### Coordinates and height

[PROVED — PAPER] Use the ordinary positive suffix of the unused-square problem as in R11-X §2. Start at $n_0\ge8$. Put
$$
 s_i=\sum_{h<i}n_h^{-2},\quad r_i(z)=z-s_i,\quad
 \Delta(n)=(n-1)^{-2}-n^{-2}<4n^{-3},\qquad
 I_t=\left[s_{t+1},\min_{0\le h\le t}(s_h+(n_h-1)^{-2})\right].
$$
An infinite real word has $x=\sum n_h^{-2}$ and **strict** cells
$n_i^{-2}<r_i(x)<(n_i-1)^{-2}$. Conversely these make the choices greedy; $x<1/49$ is in the lower window. Closed $I_t$ are only outer tests. They nest, have width at most $\Delta(n_t)$, and allow even a terminating lower endpoint. On an infinite word $n_{i+1}>n_i^{3/2}/2$ and $L_i=\log n_i$ grows at least geometrically after subtracting $\log4$.

Let $W_i$ be positive integers with $W_i\mid W_{i+1}$ and $W_i s_i$ integral. Examples: $M_i^2$ for $M_i=\operatorname{lcm}(D,n_0,\ldots,n_{i-1})$, or $D\prod_{h<i}n_h^2$, with **fixed** positive integer $D$. Write $\beta_i=W_{i+1}/n_i^2$ for the integral debit, never $c_i$. Define
$$
 H_t=\min_{z\in I_t\cap\mathbb Q}\operatorname{den}(z),\qquad
 C(i,t)=\min_{z\in I_t\cap\mathbb Q}\operatorname{den}(W_i z),\qquad
 c_i=C(i,i+2).
$$
We use nonempty cells. Here $H_t$ is entry height (these numbers lie in $[0,1]$). It and each **fixed-row** $C(i,t)$ are nondecreasing in $t$, but $c_i$ need not be. Indeed a single lift of denominator $q$ pays $q/(q,W_i)$ at row $i$. One can lose a previously feasible small height forever, but moving the scale can absorb its cost. The distinction is essential below.

### X12. A local price without any a priori integrality at 5

[PROVED — PAPER] Take the three starts $j=i,i+3,i+6$. Write
$$
 A_j=W_{j+3}/W_j,\qquad
 \sigma_j=\prod_{h=j}^{j+2} n_h^{-2}\pmod5\ \in\{+1,-1\}.
$$
Require all nine subtracted roots to be units at 5 and all three signs equal. Choose positive integers $d_j,m_j$ such that $d_j A_j$ is a 5-unit and
$$
 t_j=m_j/(d_j A_j)\equiv 2\ \text{or}\ 3\pmod5 .
$$
No boundedness or common value is assumed. Define the computable, positive errors
$$
 E_j=W_j\left(\left|\frac{d_j A_j}{n_{j+3}^2}-\frac{m_j}{n_j^2}\right|
      +d_j A_j\Delta(n_{j+3})+m_j\Delta(n_j)\right),\qquad E=\max_j E_j.
 \tag{1}
$$
Then for **each** rational $z\in I_{i+9}$,
$$
 \boxed{\quad \max_{j=i,i+3,i+6} E_j\operatorname{den}(W_jz)\ \ge 1,\qquad
 H_{i+9}\ge C(i,i+9)\ge\lceil 1/E\rceil .\quad}                 \tag{2}
$$
The first assertion uses the actual remaining denominators; absorption only strengthens it. If $E\to0$ along any subsequence, the word is irrational. The maximum of the price floors seen so far is an irreversible lower bound on entry height, even if future clearers include every old prime.

**Proof.** For $q_j=\operatorname{den}(W_j z)$ both $q_j W_j r_j(z)$ and $q_j W_{j+3} r_{j+3}(z)$ are integers. The signed difference
$$
 h_j=q_j W_j\big(d_j A_j r_{j+3}(z)-m_j r_j(z)\big)
$$
has $|h_j|\le q_j E_j$ by the two closed endpoints. Three zeros would imply
$$
 r_{j+3}=t_j r_j,\qquad (1-t_j)r_j=\sum_{h=j}^{j+2}n_h^{-2}.
 \tag{3}
$$
The right side is a sum of three signs modulo 5, hence a unit. Since $1-t_j$ is a unit, (3) **forces** $r_j$ to be a 5-unit even for an originally unrestricted rational lift. This deduction is not available at 3 in X4.

If $\sigma=+1$ the sum is $3$ or $-1$ modulo 5. For $t=2$ the possible edges $r_j\to r_{j+3}$ are $2\to4,1\to2$; for $t=3$ they are $1\to3,3\to4$. The union is
$$
                 1\longrightarrow\{2,3\}\longrightarrow4 .
$$
For $\sigma=-1$ negate both vertices. Neither graph has a path of length three. More precisely, for a prescribed list of triples put $B_j=\sum_{h=j}^{j+2}n_h^{-2}\bmod5$ and $u_j=B_j/(1-t_j)\bmod5$. The full system (3) **modulo 5** is soluble iff $t_j u_j=u_{j+3}$ at every internal join: each incoming residue is forced, and the last output is free to take its prescribed value. This is not an iff for rational lifts. Thus some $h_j$ is nonzero. Since $q_j\mid q_i$, this proves (2). No transition is inferred from a choice of three *different* seeds.

[PROVED — PAPER] **Boundary and extension.** Two edges really are possible in the residue graph. Alternating pairs of opposite orientations allow $1\to2\to4\to3\to1$ repeatedly. This is a modular control, not a rational orbit. More generally on any consecutive run of such triples, each edge joins the middle set $\{2,3\}$ to the endpoint set $\{1,4\}$ or conversely. At every internal endpoint the orientation must switch. Thus if **both parities** of internal boundaries contain a nonswitch, a common zero run is impossible. The same maximum price applies over that run, ending at its last successor root. This permits arbitrarily separated nonswitches. A 5-nonunit root, or $t\equiv1$, invalidates the stated calculation; no automatic exclusion there.

### Why the price rules out linked paths

[PROVED — PAPER] Recall the exact mechanism of R11-F X1. Choose $y_a\in I_{a+2}$ with $\operatorname{den}(W_a y_a)=c_a$. For $a<b$ put
$$
 \Lambda_{ab}=\operatorname{lcm}\big(c_a/(c_a,W_b/W_a),c_b\big).
$$
If the lifts differ then
$$
 1\le\Lambda_{ab}W_b|y_a-y_b|\le\Lambda_{ab}W_b |I_{a+2}|
 \le c_a c_b W_b\Delta(n_{a+2}).                                  \tag{4}
$$
Clear the nonzero difference at scale $W_b$ and use nesting. An infinite increasing chain with the middle width bound strictly below one on every link locks to one rational, necessarily $x$ by shrinking. The argument works with nonminimal candidates and their own costs too. Consequently **no such chain at any admissible scale** exists on a word with $E\to0$ on a subsequence at even one scale. Skipping the triples or changing the scale used by a proposed locking proof does not undo (2).

For product or LCM history, summing $L_h\le(2/3)(L_{h+1}+\log2)$ backwards gives $\log W_{a+1}\le6L_a+O(a+1)$. At adjacent changes (4) therefore gives
$$
 \log c_a+\log c_{a+1}\ge (9/2)L_{a+1}-6L_a-O(a+1).
$$
Relative to $L_a+L_{a+1}$ this is at least $3/10-o(1)$, since $((9/2)g-6)/(1+g)$ increases for $g\ge3/2$ and the lower bound on $g=L_{a+1}/L_a$ has vanishing slack. Thus the excluded words cannot have eventual $c_a\le n_a^{3/10-\epsilon}$ either. This last implication is inherited; the new step is forcing a mismatch from the word itself.

## 3. The price fires on strict infinite words

[PROVED — PAPER] The following construction gives actual real greedy words, not just local solutions of (3). It also gives a **bounded-window** cost gap. Use LCM history with $D=1$. At multiples of three use fresh triples
$$
 (n_j,n_{j+1},n_{j+2})=(ab,ac,bc)
$$
with all factors pairwise coprime within and between triples, prime to 10. Then $A_j=(abc)^2=n_j n_{j+1} n_{j+2}$ and $\sigma_j=+1$. Independently at each triple choose $m_j=3$ or $7$, $d_j=1$. Since $A_j=\pm1\bmod5$, both choices work. Even the order of the two rates may be aperiodic.

At each triple select three real numbers $\ell_0,\ell_1,\ell_2\in[6/5,99/50]$ of product $m_j$. Equal cube roots work, but equality is unnecessary. From large $T_0$ prescribe successive nominal roots by
$$
 T_{h+1}=T_h^{3/2}/\sqrt{\ell_{h-j}}\quad(j\le h<j+3).
$$
For instance use $(3/2,7/5,10/7)$ at 3 and $(19/10,19/10,700/361)$ at 7. At $T=T_j$, take factors just above
$$
 \sqrt{T_j T_{j+1}/T_{j+2}},\quad
 \sqrt{T_j T_{j+2}/T_{j+1}},\quad
 \sqrt{T_{j+1} T_{j+2}/T_j}
$$
respectively, in intervals of length $T^{1/16}$. The sizes are uniformly comparable to $T^{1/8},T^{7/8},T^{11/8}$. The product $B$ to avoid, including 10 and factors just chosen, is $T^{O(1)}$ by backwards geometric summation. For $k$ distinct prime divisors, $k!\le B$ gives $k=O(\log T/\log\log T)$. Inclusion-exclusion leaves at least $T^{1/16}2^{-k}-O(2^k)>0$ choices per factor. This proves infinite extendability of the **real** construction for arbitrary rate choices.

Each root of a triple has relative error $O(T^{-1/16})$, also an upper bound for the next first root's relative error. Hence $n_h^3/n_{h+1}^2=\ell_{h-j}(1+O(T^{-1/16}))$ on its three transitions. In particular $(n_{h+1}-1)^{-2}<\Delta(n_h)$ from a sufficiently large start, since $n^3\Delta(n)\to2$. Backwards induction on finite tails and then a limit give strict upper cells using that strict inequality; the positive next term gives strict lower cells. No closed-cell endpoint is being used as an infinite example.

At boundaries write $Y_j=W_j/n_j^2$. Then
$$
 \frac{Y_{j+3}}{Y_j}=A_j n_j^2/n_{j+3}^2
 =\prod_{h=j}^{j+2}(n_h^3/n_{h+1}^2)=m_j+O(T^{-1/16}).
$$
Thus $Y_j\le Y_0 8^{j/3}=n_j^{o(1)}$ as an upper bound. In (1) the main error is $Y_j O(T^{-1/16})$ and the widths cost $O(Y_{j+3}/n_{j+3}+Y_j/n_j)$. This proves, at **every** late boundary $i$,
$$
 E_j\le n_j^{-1/16+o(1)}\ (j=i,i+3,i+6),\qquad
 H_{i+9}\ge C(i,i+9)\ge n_i^{1/16-o(1)}.                              \tag{5}
$$

[PROVED — PAPER] **Localizing back to three-root costs.** Among $y_i,\ldots,y_{i+7}$ either there is an adjacent change, giving a normalized cost at least $3/10-o(1)$ somewhere by (4), or they coincide in $I_{i+9}$. In the latter case (2) charges one of $c_i,c_{i+3},c_{i+6}$ at least $1/E_j$ at its **own** scale. Hence
$$
 \max_{i\le h\le i+7}\frac{\log c_h}{\log n_h}\ge 1/16-o(1)
$$
for every late triple boundary. Mere irrationality plus R11-F (8) would allow arbitrarily long cheap stretches.

[PROVED — PAPER] **Scope beyond R11-X B5–B6.** The fresh-factor rounding is adapted from B5. The rate can switch without settling to any $\kappa$ in its (19); e.g. use the two displayed patterns infinitely often. Neither factorization nor regular spacing of the price windows nor bounded exposure is a premise of (2). It suffices to find isolated ten-root windows with the indicated signs and vanishing errors. Conversely the greedy inequalities alone do not force those windows. In particular (1) may be large when $W_j/n_j^2$ is large or the nearest admissible rate is far away.

## 4. Square controls and failure boundaries

[PROVED — PAPER] **Genuine versus repaired histories.** An actual positive rational prefix with seed denominator $q$ has $H_t\le q$ and $C(i,t)\le q/(q,W_i)$. In contrast the R10-X A2 unit repair (R11-F X2) starts at $W_0=101,U_0=1$, chooses $n_i=\lceil\sqrt{W_i/U_i}\rceil$, and sets
$$
 W_{i+1}=W_i n_i^2,\qquad U_{i+1}=n_i^2 U_i-W_i+1.
$$
The positive unit defect telescopes to $W_i x=W_i s_i+U_i+\sum_{h\ge i}W_i/W_{h+1}$. The sum lies between $n_i^{-2}$ and $(n_i^2-1)^{-1}$; it fits the upper margin at least $(n_i-1)^{-2}$ in these units. Indeed the formal next ratio is below $\Delta(n_i)+1/(n_i^2(n_i-1)^2)<5n_i^{-3}$, so roots increase from 11 and the tail formula follows by taking limits. Also $W_i |I_{i+2}|\le n_i^{4-27/4+o(1)}=o(n_i^{-2})$. Thus the whole scaled interval is above an integer and within $(1+o(1))n_i^{-2}$ of it: $c_i\ge(1-o(1))n_i^2$. This control tests the actual cells, not just a flag announcing the repair.

[REFUTED] **Unqualified X4 and pairwise sufficiency.** For 3-unit roots and **3-integral** square pairs at markers, incoming and outgoing residues have to be 1 and 0 mod 3, so the post-state lies in $9\mathbb Z_3^{\,2}$ (nine times a square). On gaps 36 with roots $1\bmod27$, the post-state translates at three markers are $\{0,9\},\{9,18\},\{18,0\}$ mod 27. Each pair works to every precision: a difference $9d$ is the difference of the squares of $3(d+1)/2$ and $3(d-1)/2$; adding a root debit gives a unit $1\bmod3$, hence a square by digit lifting. The triple fails. This applies to B3-denominator lifts, **not** arbitrary rational lifts. Starting instead at post-state $1/9$, multiplying every incoming and post-state by 9 gives units $1\bmod3$ forever, so the same local test passes. Gaps 81 with roots $1\bmod81$ also pass integrally with first post-state 9. These are local controls only. The 5-unit conclusion of (3) uses a different equation.

[OPEN] B3's formal seed failure and the B5 irrational selection in R11-F §5 are not a universal rejection of the bare B3 projection. In fact at its $5/3$ log-growth rate the fresh construction above (step exponent $3/2$) is inapplicable. R11-F X3 bounds the number of cheap siblings, not the cost of a designated exceptional sibling. The R11-X B4 plateau mismatch remains possible: $H$-grid lifts there jump from $1/147$ to $20932/3076983$; neither membership in two cells nor scale divisibility alone says the lifts coincide. We use (4) only with a strict lock or its nonzero-difference alternative. No new counting cutoff is used.

## 5. Odd: full replay cost with arbitrarily sparse control

### The actual cylinders, not an abstract binary tree

[PROVED — PAPER] Use phase zero of
$$
 O=(8,11,16,13,16,11,8,13),\qquad
 r=a_{\rm next},\quad n=(b+r)/a,\quad b'=bn=F(b),\quad F(X)=X(X+r)/a.
$$
For an ordinary start $b>24$, unit fees and admissible labels, $0<r<2a$ makes $n$ the least odd choice. Freshness persists by the reciprocal update $x'=x+x^2/(r/a)>n$ for $x=b/a>3$. Any active prime $2,11,13$ dividing a denominator or label on an infinite path would persist to a head containing it. Hence these coordinates are units. Other primes impose no congruence here.

[EXACT COMPUTATION] The following are the R11-O C1 four-row input lists, rechecked by the verifier. Iterate the first three rows modulo the prime, discard zero and require $b=-r$ on the last input. Simple means all four $2b+r$ are units there.

|Prime|Start phase|Simple|Other survivors of that test|
|---|---:|---|---|
|13|0|4, 11|none|
|13|4|6, 9|none|
|11|2|4, 5|none|
|11|6|1, 3, 6, 8|10|

[PROVED — PAPER] Work with arbitrary simple 11 choices (no assertion about 10), starting with the phase-zero guard 9 mod 11. It goes to 6 at phase 1, with simple derivatives through the division. At 2 use the necessary entry $13\bmod16$, then arbitrary simple odd-phase pairs. For odd phase head $a$, next two heads $R,c$, take odd inputs $x\bmod R$ such that $x(x+R)=a(R-c)\bmod 2R$. These are $1,7$ at 8 and $7,9$ at 16. They ensure odd labels on both rows.

For congruent inputs the difference multiplier is $(x+y+r)/a$. At a simple odd block the net loss is one digit, as also from the 11 guard to phase 2. At 2 the guard loses three bits; each pair loses $v_2(R)-1$, since the first secant numerator has order one and the next is odd. In each case the disk maps onto all integral outputs (odd at 2): distinct lifts at source precision equal to output precision plus the loss give distinct outputs by this exact valuation formula, and the finite cardinalities agree. Thus every infinite branch sequence on these disks lifts by nesting.

At start lap $s$ and length $N\ge1$, prescribe:

* the $2N$ binary 13 symbols in those laps, smaller residue first in the alphabet;
* the actual phase-zero 11 residue there and the $2N$ symbols at phases 2 and 6 in those laps;
* the phase-zero 2 guard and $4N$ pair choices starting at phase 1, including the last pair running through the next phase zero.

The 11 guard at a later lap is 2 for phase-6 inputs 1 or 8, and 9 for inputs 3 or 6; both guards give 6 at phase 1. Indeed the first two steps to phase zero use only units in the divisors and the induced guard through phase 1 is simple. At 2 the last pair includes one extra row, intentionally. With $3+3+2+2=10$ bits lost per four pairs, the 13-only and joint data are respectively **one** residue $x_{s,N}$ modulo
$$
 M_N=169^N\qquad\text{or}\qquad
 M_N=2^{4+10N}11^{1+2N}13^{2N}.                                      \tag{6}
$$
Use the corresponding $x$ in each case. Both refine with $N$. Joint positive representatives above 24 give actual ordinary replays for at least $8N$ rows: the disks ensure all required divisions, oddness and units at every head or gap prime, so $(r,bn)=1$. The projection at 13 alone tests only those symbols. In particular finite replay is always possible without an infinite ordinary seed.

### O12. A deterministic rule, uniform over sliding windows

[PROVED — PAPER] Fix any integer $B\ge1$. In each group of $B$ laps reserve the **last** 13 symbol of the last lap. All remaining 13 choices and both other streams may be arbitrary. They need only have supplied the current data before a reserved decision. There is a finite algorithm below for the reserved bits with the following guarantees, simultaneously for both moduli (6). Let
$$
 D(s,N)=B\left\lceil\log_{3/2}\big(128B\min(s+1,N)^2\big)\right\rceil .
$$
For $N>D(s,N)$, write $n=N-D(s,N)$. Every integer $z$ in the window residue and every reduced fraction $u/v$ in it ($v>0$, $(v,M_N)=1$, $u\equiv x_{s,N}v\bmod M_N$) satisfy
$$
 |z|\ge M_n/2,\qquad
 \operatorname{ht}(u/v)=\max(|u|,v)>\sqrt{M_n}/3 .                      \tag{7}
$$
Thus for **each fixed** $s$ the minimum integer above 24 is $\asymp_{B,s} M_N$ (upper bound $24+M_N$). Uniformly in all $s$ the loss is only polynomial in $N$. In particular a choice of the free symbols is not required to avoid periodic templates, integer starts, or any enumerated list.

**Algorithm.** Maintain a finite list of candidate residues represented by ordinary numbers, indexed by starting lap, type of modulus and time of insertion. Repeated entries are separate. On extending one lap:

1. Drop all old entries inconsistent with the extension of their own window. At a reserved decision evaluate the two extensions and take the one retaining **less total old weight** (ties take bit 0); then multiply surviving old weights by $3/2$. At other laps there is no multiplication.
2. For each window just completed, of length $k$ with start $s$, in each modulus insert its centered integer representative, and also the reduced fraction in the residue with $u^2+v^2\le M_k/4$ if one exists. Give **each** new entry weight
$$
                  \frac{1}{128 B\min(s+1,k)^2}.
$$

There is at most one such fraction: the determinant of two vectors is a multiple of $M_k$ but has absolute value at most $M_k/4$. Primitive vectors with positive second coordinate on one line agree. Finite enumeration suffices; no infinite coordinate needs to be evaluated. This is an online condition on an address and can also be checked on prefixes. It is not an instruction to discard unknown ordinary streams from an uncountable family.

**Proof.** An old rational has 13-unit denominator. For every old start the two possible extensions differ at the new symbol and give disjoint 13 disks. Hence an old entry survives at most one choice, even in the joint test. Each controlled update retains at most half the old mass before multiplication. At one time each value of $\min(s+1,k)$ occurs at most twice since $s+k$ is fixed. With at most four inserts per window and $\sum_{l\ge1} l^{-2}<2$, the total arrival weight is below $1/(8B)$. A group of $B$ laps therefore ends with mass at most $3/4$ of the starting mass plus $1/8$. From zero the group-end mass is at most $1/2$, and even within groups the mass stays below one.

If a candidate present at length $k$ survives $h$ subsequent controlled decisions, then
$$
 (3/2)^h <128B\min(s+1,k)^2 .
$$
In particular nothing inserted at $n=N-D(s,N)$ survives to $N$. Any integer of absolute value strictly below $M_n/2$ in the final residue would have been the centered integer then. Any reduced rational of height at most $\sqrt{M_n}/3$ would have had squared norm at most $2M_n/9$ and been inserted too. This proves (7). The minimum heights for fixed start are monotone by nesting, whereas the mass is a bookkeeping device, not a monotone quantity. A lost candidate can never return for the same start.

**Sharp rational scale at 13.** For fixed $s$ the rational minimum there is also $\asymp_{s,B}13^N$. Here are details since naive pigeonholing need not produce a unit denominator. Enlarge the loss to the constant $D_s=B\lceil\log_{3/2}(128B(s+1)^2)\rceil$. On the lattice
$$
 \mathcal L_N=\{(u,v):u\equiv x_{s,N}v\bmod 13^{2N}\}
$$
every nonzero vector has sup norm at least $13^{N-D_s}/3$. Indeed strip the common gcd $g$ and let $e=v_{13}(g)$. The primitive vector satisfies the congruence at length $k=N-\lceil e/2\rceil$. If $k>D_s$ its denominator is a unit and (7) gives the bound after multiplication by $g\ge13^e$. If $k\le D_s$, $g$ alone suffices. The sign of a vector may be reversed.

The determinant is $M=13^{2N}$. Among pairs in $[0,13^N]^2$ two have equal $u-xv\bmod M$, giving a nonzero difference of norm at most $\sqrt{2M}$ in Euclidean length. A shortest vector $a$ is primitive **in the lattice basis** $((M,0),(x,1))$, so Bézout completes it to a basis $a,b$. Subtract a multiple of $a$ to leave parallel component of $b$ at most $\|a\|/2$ and perpendicular length $M/\|a\|$. Both lengths are $O_{s,B}(\sqrt M)$ by the lower bound. One basis vector has 13-unit second coordinate since the lattice contains $(x,1)$. Reducing that fraction preserves the congruence. This upper bound is for signed rational lifts at 13, not ordinary positive greedy starts or a claimed joint rational upper exponent.

## 6. What the Odd result separates

[PROVED — PAPER] On any ordinary realization, $\log b_h=\lambda 2^h+O(1)$ with $\lambda>0$ here: the one-step log error is bounded and $x'=x+x^2/(r/a)>x^2/2$ for the fresh reciprocal. Thus at phase zero of lap $s$ the available log height is $\lambda256^s+O(1)$. With $M_N=C A^N$ from (6), (7) forces
$$
 N\le D_s+\frac{\log(2b_{8s}/C)}{\log A}
$$
whenever $N>D_s$. For any fixed $s$ this is finite. Even a tail beginning at another phase would hit a later phase zero. In fact (7) at 13 rules out **any rational** at each such origin. No conclusion about the ability of *other* addresses to originate at that integer follows.

[PROVED — PAPER] **Short matches without a countability deletion.** Use $B=5$ and write the 13 symbols of group $j$ as
$$
                 1\,0001\,u_j\,1\,v_j\,1\,w_j ,
$$
where $u_j$ is parity of the digit sum in base two, $v_j$ is arbitrary and $w_j$ is the rule's bit. The reserved index is 9 within a ten-symbol packet. One can set every $v_j=0$ and use periodic simple guards at the other places to get a named computable stream, or take arbitrary data in $v_j$ and the other streams. For a computable example without periodic companions, at both 2 and 11 use digit-sum parity of the successive pair or block indices to select between the two smallest allowed residues. This does not change the short-match argument at 13.

As in R11-O C1, the parity sequence has no equal factors of length $5d$ at displacement $d>0$. Indeed $u_{2k}=u_k$, $u_{2k+1}=1-u_k$ forbid constant triples. An alternating five would give a constant triple on a parity subsequence. Thus any five contain an equal adjacent pair, which can start only at an odd position; the displacement must be even. Taking the longer parity subsequence then gives a match of length at least $5(d/2)$ at displacement $d/2$, impossible by descent. In the displayed packets the runs of three zeros occur exactly at one fixed offset per packet. A match of length $5d+20$ aligns these runs, so $10\mid d$, and includes at least $5d/10$ complete packets, contradicting the parity bound. This proves aperiodicity and bounded match length relative to displacement **regardless of the free bits**. The earlier deletion of all algebraic initial coordinates is not used. No transcendence claim is needed or made. In particular long fixed-period repetition is not the source of the exclusion.

[PROVED — PAPER] **Leak tests.** The guarded joint modulus is the same size on uncontrolled simple paths. It measures precision, not the least representative. Any specified finite simple prefix has an ordinary CRT replay; starting the controller anew after that prefix still excludes the resulting infinite continuation, by applying (7) to the new tail. Thus no fixed initial precision suffices. Also one can graft these active choices onto the R11-O C2 exterior comparison $z_0=24292165005$ propagated by the fixed maps away from $2,11,13$. At passive primes the factors are integral; each rational is positive with denominator supported on the active set. Active denominator and label orders are zero, and active derivative orders are fixed (odd-prime units on simple branches; 2-order zero at even heads and one at odd heads). Thus all three contents are finite and independent of the free bits and $C(b')=C(b)C(n)$ holds. None of this repairs (7). This argument concerns the **point**, not an ordinary reconstruction of the exterior, nor a claim that its first 15 rows agree with every active address.

[REFUTED] **Boundary shortcuts.** R11-F O1 has fixed finite algebraic lists at fixed primes, a fixed pullback depth $k$, then a limsup in time, *then* arbitrary $k$. The inverse lists depend on $k$; neither an expanding list nor the earlier cut $b_{i-m(i)}$ is automatically covered. Here moving rational candidates are tested by a decision rule on **constructed** streams, not by inserting them into O1. We have not proved O1 for moving targets on an arbitrary ordinary orbit. The guarded periodic replay asymptotic on $H$ is not transferred to unguarded arbitrary $O$ paths. R11-O B2's offset may depend on the requested threshold; $\sum_{i\ge0}6^{i^2}$ at offset zero remains a counterexample to the every-offset reading. No shift-spectrum or fixed-offset assertion is used here.

[OPEN] Without controlled decisions both children together may retain every old candidate, and the actual branch could always choose the heavier child. Precision growth alone then yields no lower bound of the form (7). This is exactly where the construction stops short of excluding all $O$ addresses. Nor does it address HighExclusion on different head alphabets.

## 7. Classification and reproduction

|Tier|Status|Result for Erdős #282|
|---|---|---|
|1. Full resolution|[OPEN]|Neither ordinary termination question resolved.|
|2. Closing a full branch|[OPEN]|Neither the whole cycle $O$, HighExclusion, nor unrestricted square lifting is closed.|
|3. Specific orbit family|[PROVED — PAPER]|**Gate (iii)** no infinite linked low-cost path on recurring vanishing-price-error windows, realized by §3; **(i)** excludes the §5 addresses, including the §6 short-match family. No infinite rational example.|
|4. New necessary condition|[PROVED — PAPER]|Every rational square lift pays (2) with actual remaining denominators; (5) forces frequent high three-root costs on the construction. Odd replay costs (7) contradict any fixed ordinary origin on the stated family.|
|5. New equivalence|[CONDITIONAL]|No new global iff claimed. Conditional on the given rate and sign data, the residue-only iff is stated below (3). The self-improvement here is from small real errors to forced exact edges and then to a quantitative price, not a redefinition of rationality.|
|6. Finite verification only|[EXACT COMPUTATION]|Local tables, online choices, ordinary replay, graph, finite prices and projection controls below. No extrapolation from exit status.|

[EXACT COMPUTATION] From the lab root, with assertions enabled:

~~~sh
python3 -B theory-exploration/round12/r12-F/verify_r12_f.py
~~~

The standard-library verifier uses integers and exact fractions. For the online rule it uses $B=1$, first bit of each lap given by digit-sum parity of the positive lap number, second bit controlled. It recomputes all suffix residues, not only the entry residue. For each modulus it reduces the two lattice vectors by nearest integer subtraction. At termination the longer vector's parallel projection has length at most half the shorter length; any combination using it twice or more has perpendicular length at least $\sqrt3$ times the shorter length, and using it once cannot shorten it. Hence the returned vector is shortest. If a primitive short candidate exists it is collinear with that vector by the determinant argument, so it is found. For the closed square intervals, stripping a common integer part and inverting until the first integer gives a simultaneous numerator/denominator minimum: the inverse step $(u,v)\mapsto(au+v,u)$ preserves coordinatewise order for $a\ge0$.

The ten-root finite test uses $D=2^{160}$, rounded nominal roots and rates $3,7,3$; it checks the price and the actual integer differences on a rational midpoint. It is not the infinite construction's $D=1$ and is not a claim of infinite rational continuation. The X4 checks use representative unit debits and modulus $3^8$ for the pair and escape controls, not a full B3 history. The verifier does not establish asymptotics, external priority, a Lean proof, or outside review.


[EXACT COMPUTATION] Observed exit status **0**, last line **[EXACT COMPUTATION] R12-F PASS**. The run covered 20 controlled laps and one ordinary eight-row replay, both signs of the general mod-5 graph, all eight three-rate residue schedules for fresh triples, a ten-root price greater than one, and nine three-root minima each for the genuine $1/101$ and unit-repaired controls. Selected lifts changed zero versus eight times respectively. These are finite checks, distinct from the proofs of (2), (5) and (7).
