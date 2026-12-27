SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R95-O | A complete two-prime switching language, with exact integer cylinders

Work on the original fresh reduced odd greedy iteration from initial numerator
$D=256$, odd denominator $b>3D$, and require that every head (reduced numerator) exceed one and have no odd prime divisors except possibly $P=331$ and $Q=397$. Set $H=512$ and $Y=662=2P$. **No fee, height, or switching restrictions** are imposed. The two primes and the first head are fixed.

## Results

* Every infinite path, if any, has the following form. The core consists of arbitrary concatenations of the two closed blocks
$$
 \begin{array}{c|l}
 0 & D,P,H,Q,H,P,D,Q,D\\
 1 & D,P,H,Q,H,P,D,Q,Y,Q,D .
 \end{array}                                                                  \tag{1}
$$
The joining D is shared. There may be an initial short passage $D,Q,D$ or $D,Q,Y,Q,D$ before entering the core. At a low Q (one entered from D), the return can instead be replaced by $Q,Y,Q,Y,\ldots$ forever. Every fee is one except that $Y\to Q$ always costs three.
* Conversely every finite prefix of every indicated path is realized by an ordinary positive denominator, with one qualification at the very beginning: for a path **starting** $D,Q,Y,\ldots$ take the initial denominator divisible by nine as in §4. This is a sufficient choice, not a necessary one. In particular any prescribed sparse, nonperiodic sequence of inserted detours works at the level of finite prefixes and a profinite path. The square-fee hypothesis of [R94-O](../../round94/r94-O/report.md) cannot simply be relaxed to zero-density nonsquares **at that level**.
* For m complete core blocks with f ones and a final two rows $D,P,H$ (no initial short passage), **all** ordinary inputs producing this exact word above $3D$ form
$$
 \boxed{\quad 2^{1+10m+3f}\ \text{classes modulo}\
              2^{9+30m-f}\,331^{2m+f+1}\,397^{2m+f}.\quad}                    \tag{2}
$$
This count does not require any condition on the input at three.
* Let $\alpha$ be the positive solution of
$$
                         16(2^{-30\alpha}+2^{-29\alpha})=1.                  \tag{3}
$$
The dyadic projection of the infinite core paths (no eventual $Q,Y$ tail) is a disjoint two-length construction of Hausdorff dimension exactly $\alpha$. Among the original ordinary denominators, all infinite paths under the stated head support, **including** eventual $Q,Y$ tails, give at most $O(B^\alpha)$ inputs in any interval of B consecutive integers. The latter assertion needs another prime: on the eventual $Q,Y$ part the dyadic condition alone can stop costing digits.

The distinction between a language of actual finite prefixes and the existence of a single positive ordinary seed for an infinite path is essential. Nothing below proves such a seed exists or that none does.

## 1. Exact head reduction

At a row $x\xrightarrow{g}y$ with odd fee g the digit N and next denominator satisfy
$$
   xN=b+gy,\qquad b'=bN/g,\qquad b(b+gy)=gx b',\qquad 0<gy<2x.                 \tag{4}
$$
Adjacent heads are coprime and of opposite parity. At an interior even head x, with neighbors $A,C$ and incident fees g,h,
$$
                       ghAC=-1\bmod\gcd(8,2x).                               \tag{5}
$$
At an interior odd head x, the negative product of its neighbors and both fees is a unit square modulo x whenever the fees are prime to x. See [R82-O §1](../../round82/r82-O/report.md).

From D or H the next odd head must be P or Q: the raw bound is at most 1024. From P or Q the even head is below 794 and must be at least 166 to have a following odd head at least 331. Thus it is D, H or Y; Y can only be flanked by Q. From Y the next odd head is again Q by coprimality and the size bound. This proves closure by induction.

The raw inequalities now allow a fee larger than one only for $H\to P$, $Q\to D$, $Y\to Q$, and then only three. Equation (5) at Y forces the three since $Q^2=1\bmod4$. At H an outgoing fee of three on P would give contact $3P=1\bmod8$ while both possible incoming contacts are 3 or 5. At D an incoming fee of three on Q would give $3Q=7\bmod8$, incompatible with either outgoing contact. Thus only the stated fees remain.

At a pure head D or H, the contacts must alternate P and Q across that head. A P slot between pure heads must switch D and H by $(-1/P)=-1$ and $(-2/P)=1$. A single Q must preserve the pure head by $(-1/Q)=1$ and $(-2/Q)=-1$. If $Q,Y,Q$ occurs once or repeatedly between pure heads, its first and last Q can be attached only at D. Indeed $-DY$ is square modulo Q while $-HY$ is not, and $3$ is square there. The same left condition holds at entrance to an infinite alternation $Q,Y,Q,\ldots$. This proves the skeleton of (1), except for the number of repetitions of $Q,Y,Q$ before returning to D.

## 2. A dyadic test with a hard upper bound of one detour

For $t$ the odd denominator at Q, define the two-row return map at $Q,Y,Q$ by
$$
       w=t(t+2P)/Q,\qquad T(t)=w(w+3Q)/(6P).
$$
Every odd input gives $w=3\bmod4$ and $T(t)$ odd. For odd inputs the difference valuation has the exact formula
$$
 v_2(T(t)-T(s))=v_2(t-s)+v_2(t+s+2P)-1                                    \tag{6}
$$
since $w(t)+w(s)+3Q$ is odd. Thus the map is well-defined modulo 256 on odd classes.

When leaving Q for D, the following head must be P. At the final Q the necessary condition is therefore
$$
     t(t+D)/Q=D-P\bmod 2D .
$$
The allowed classes modulo D are precisely $57,199$. Starting from the 128 odd classes modulo D and applying T once gives 23 classes, of which **only 57** is allowed. The double image is
$$
                     \{23,25,87,151,153,169,215,233\},
$$
which meets neither target. All later images are contained in the double image. Hence at most one detour is possible before a return. The complete preimage of 57 modulo D is $3,103,131,231$, i.e. two classes modulo 128. These are direct residues checked in [check.py](check.py). Together with §1 this proves the head classification.

### The precise inverse domains

At any pure input $2^v\to X$, where $X=P$ or Q, the required odd digit means the denominator is $2^v-X\bmod2^{v+1}$. This ball maps bijectively to the odd ball and loses v digits of precision. At $X\to 2^{v'}$ each of the two odd classes modulo four maps bijectively to the ball $X^{-1}\bmod8$, gaining one digit. These statements follow from (4) by subtracting two values: the nontrivial secant factor has exact order zero at the even head, one on either specified odd class at the odd head. At corresponding depths the injective finite residue maps have equal domain and range size.

For the single detour on $D,Q,Y,Q,D$, take the terminal D input in
$$
                    B_0=\{b=D-P\bmod2D\},\qquad \text{depth }9.              \tag{7}
$$
It is important here to prescribe **nine** digits, not merely three. The row $Q\to D$ has two inverse classes beginning at 57 or 199 as above, with exactly one input in each class per full dyadic target. At T only the first class survives. On the two input balls $3,7\bmod8$ equation (6) increases precision by exactly one and maps each ball onto $9\bmod16$ (the output at each center and the exact difference formula suffice). This gives two inverse choices for any target beginning at 57, one in each ball; no other choices survive the residue test. Thus the ordinary and detoured short passages have two inverse similarities each, from $B_0$ into disjoint balls, gaining respectively seven and six digits. In the forward direction on these balls the same counts of digits are lost. The ordinary and detoured alternatives do not overlap: the first Q must be in $57,199\bmod256$ for the former, $3,103\bmod128$ for the latter.

The first three pairs in (1), $D,P,H$, $H,Q,H$, $H,P,D$, contribute two inverse choices each with depth gains $7,8,8$. Each next target has the required residue modulo eight since $PQ=7\bmod8$. The low D before the short passage has the residue required for its following Q. Consequently **each** core block gives 16 similarity inverses from $B_0$ into disjoint subballs of $B_0$, gaining 30 or 29 digits respectively. The full 32 images are disjoint. The appended $D,P,H$ in (2) requires exactly $B_0$ at two, so the dyadic factor of the count is $16^m$ classes modulo $2^{9+30m-f}$.

## 3. All odd-prime branches

Let r be P or Q. A zero head means a head divisible by r. Only the denominators up to and including the last zero head must be units at r. Necessity follows because each fee is prime to r and each true digit is integral. At any zero head x the unit input to (4) for a given output starts at $b=-gy\bmod r$; this is a simple root, with a unique lift for every given output modulo $r^d$, to precision $d+1$ because $v_r(x)=1$. This also covers $d=0$ when that output is unrestricted.

For the intervening gaps the table gives **all** valid unit residues of the denominator at the first head of the displayed list. Its penultimate head is the next zero. Use (4) forwards in the field until that head, requiring the value there to be minus the last head times the outgoing fee. The fee at $Y\to Q$ is three everywhere, including the last row of a gap.
$$
\begin{array}{c|l|l}
r & \text{head list} & \text{first denominator residues}\\\hline
331 & H,Q,H,P,D &117,148,291,305\\
331 & D,Q,D,P,H &3,7,258,262\\
331 & D,Q,Y,Q &286,310\\
331 & Q,D,P,H &91,130,276,315\\
397 & D,P,H,Q,H &118,345\\
397 & H,P,D,Q,D &121,342\\
397 & H,P,D,Q,Y &123,142,321,340\\
397 & Y,Q,D &183,214
\end{array}                                                               \tag{8}
$$
All rows of every listed chain have nonzero derivative in the numerator $b(b+gy)$, checked by direct substitution and the independent all-root search below. Thus each chain lifts backwards uniquely from every allowed endpoint of the given residue. Distinct targets give disjoint inverse choices by the forward precision bound. For infinite $Q,Y$ alternation the recurring extra gaps are $Q,Y,Q$ at P and $Y,Q,Y$ at Q, each a single square-root test of class $-3$, with two simple roots. The initial and final partial gaps of arbitrary subwords may use suffixes or prefixes of these chains.

For the exact word in (2), at P the first $D,P,H$ has two possible starts modulo P since $-DH$ is square. Every block then has a high gap with four choices and either a low gap of four or two successive gaps with $2\cdot4$ choices, using the first two rows of the next block or the appended two rows. This gives
$$
                     2^{1+4m+f}\quad\bmod P^{2m+f+1}.
$$
At Q each block begins with two choices and then has either two more or $4\cdot2$ more, giving
$$
                     2^{2m+2f}\quad\bmod Q^{2m+f}.
$$
There is no condition at Q after the last Q. These counts also hold for $m=0$ with trivial Q modulus.

## 4. Actual greedy inputs, including the prime three

For words beginning with the core there is no restriction at three. The first $H,Q,H$ occurs before any charge. Dividing heads and denominators by H modulo three, put $z=Q/H$. A first denominator s goes to $v=s(s+z)$ and then $v(v+1)/z$, which is zero for every s since $z\in\{1,-1\}$. Thus three divides the denominator by the end of this passage. Once present, three stays: at unit-fee rows the next digit is a unit there, and at $Y\to Q$ the required digit is a multiple of three, so the next denominator after dividing by three is again a multiple of three. All heads are prime to three. For initial short or immediate infinite alternations one may simply require $9\mid b$ initially.

Given a finite prefix of any indicated path, choose compatible inverse data. At odd primes the required gap chains can be completed on the displayed path, or preceded by a core block to handle an initial short passage. In the infinite alternating case any finite further run of $Q,Y$ admits the two simple inverse chains just described. At two use §2 for closed blocks. For an entrance to perpetual alternation any odd input at the first Q continues there, and the preceding $D\to Q$ can map onto that odd ball; the earlier pairs and blocks then lift as above. Other partial prefixes can be extended first and restricted back. These arguments work independently at the three support primes. Compactness gives compatible dyadic and odd-adic coordinates for a full infinite prescription as well.

For finite words, by CRT take an ordinary positive b above $3D$ in the prescribed classes. In (4), each division loses at most the order of the corresponding input head at the support primes, and the odd denominators ensure an odd digit. The full required unit conditions give integral digits and next denominators reduced at the next head; at three the argument above gives the exact division when required. Thus (4) gives true integer greedy rows: the raw bound selects the least admissible odd digit, and freshness persists. In particular for (2) the exact local conditions are necessary and sufficient, and their product is the stated count.

## 5. Covering the integer starts

The 32 disjoint inverse similarities in §2 describe the entire dyadic projection of infinite core words with infinitely many completed blocks: the odd-prime choices never obstruct their continuation, as §4 shows. For a block sequence w of length m write $d(w)=30m-f$. Its $16^m$ inverse balls have depth $9+d(w)$. Give each individual branch of gain d probability $2^{-\alpha d}$, with $\alpha$ defined by (3). These probabilities sum to one. Finite generations give covers of bounded total $\alpha$-cost, and a ball of depth k has mass $O(2^{-\alpha k})$: stop just after the first accumulated depth at least k, which overshoots k by at most 29, with at most $2^{29}$ disjoint stopping balls inside. Since every set of dyadic diameter $2^{-k}$ lies in such a ball, the Hausdorff dimension is exactly $\alpha$.

For the integer count set $B\ge2$. First take surviving paths that complete enough blocks to have $d(w)\ge\log_2 B$, using the shortest such w. The total number of their dyadic classes is $O(B^\alpha)$ because $d(w)<\log_2 B+30$ and the stopping branch probabilities sum to at most one. Each class contains at most one integer in the interval. An initial short passage affects this only by a fixed multiplier; before the core it maps each inverse ball to at most two subballs of at least the same depth in initial coordinates.

Now consider paths that eventually alternate $Q,Y$ but complete fewer blocks first. For a fixed prescription of the completed blocks and initial type the remainder is determined: after entry to the core, infinite alternation can only begin at the low Q of the next block. Immediate alternation after $D,Q$ can be counted separately. At Q, every gap from one zero head to the next has at most two inverse choices, except that the gap $H,P,D,Q,Y$ of (8) has four. The latter gaps are at least **three** Q-visits apart: the paid block has two low Q's and the next block has a high Q before its own first low Q. In the final alternation all gaps have two. Thus the Q-adic initial projection of any such individually prescribed path meets at most
$$
                        C\,2^{4j/3}\quad\text{classes modulo }Q^j            \tag{9}
$$
by taking the first j visits to Q, including the forced residue at the last one and allowing a constant for an initial partial gap. This constant is independent of the number of blocks. Put
$$
                   \beta=4/(3\log_2 Q)<1/6<\alpha .
$$
The strict upper inequality for $\beta$ follows from $Q>256$; at $1/6$ the left side of (3) exceeds one.

For $d(w)=s<\log_2 B$ use the dyadic classes for w up through the terminal D, which still has target (7) since the subsequent partial block begins $D,P$. For each such class the candidate integers lie on a progression of length at most $1+B/2^s$ with power-of-two spacing. That spacing is invertible modulo Q. Applying (9) with $j=\lceil\log_Q(1+B/2^s)\rceil$ bounds the count in this progression by $O((B/2^s)^\beta)$. For w of a fixed gain s the sum of $16^{|w|}2^{-\alpha s}$ is at most one: these are disjoint cylinder probabilities, since no w with this gain strictly extends another with the same gain. Hence all early exits together cost
$$
                          O\left(B^\beta
                              \sum_{0\le s<\log_2 B}2^{(\alpha-\beta)s}\right)
                             =O(B^\alpha).
$$
Immediate alternation after the initial $D,Q$ costs $O(B^\beta)$ by (9) alone. This proves the claimed interval bound, including every possible exit position; no countable union of density-zero assertions is used.


## 6. Verification and remaining obstruction

* [search.py](search.py) independently rediscovers the two primes, testing both unit and detoured returns. It searches simple roots only; it is **not** the completeness check.
* [check.py](check.py) tests (6) on all odd classes and enumerates (8) without excluding multiple roots beforehand. It checks (2) by a second method: lift **all** local roots digit by digit without derivative pruning, test that projecting the dyadic list onto the smaller stated modulus loses precisely the redundancy, then form all CRT classes. For the empty, plain and paid words (including the two appended rows) the counts are 2, 2048 and 16384. All representatives pass a forward modular replay, and selected representatives including each residue modulo three for each nonempty word pass full greedy integer replay with reduction.
* [splice.py](splice.py) builds actual ordinary seeds by whole-word lifting and checks their forward trajectories at the required finite precision. In addition to both two-block orders, it checks a 150-row mixed word with an initial paid passage, and a 193-row word including 24 final alternating pairs. The respective initial seeds have bit lengths 1305 and 1665. The long checks use shrinking moduli, **not** expanded large denominator products.

Use `python3 -B search.py`, `python3 -B check.py`, `python3 -B splice.py`. With starting precision $2\prod x_i g_i$, each modular step checks the gap and $g_i=\gcd(g_i x_{i+1},b_i^2)$ and loses at most the factor $x_i g_i$ in the current denominator precision.

The complementary modes of contraction in §5 are why doubling the number of possible word types need not make ordinary survival likely. The proof supplies no common positive integer in the resulting infinite inverse systems.

