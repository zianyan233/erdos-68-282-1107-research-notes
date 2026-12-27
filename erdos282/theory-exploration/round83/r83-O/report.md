SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R83-O | Two dyadic levels, and no third

**Theorem (paper).** In a finite segment of the original fresh odd greedy trajectory, let every reduced numerator be above one and suppose at most two different odd primes occur in the union of the reduced numerators. Between any two pure even heads (powers of two) in that order,
$$
                       2^u\longrightarrow 2^v\qquad\Rightarrow\qquad v-u\le 2 .
$$
The constant is **sharp**: the actual rational $64/1281647$ gives $64,81,158,243,256$. Moreover, every numerator on the segment is $<576$ times the first, with no bound on cancellations, switching, length or the two primes. The weaker eight-level argument of [R82-O](../../round82/r82-O/report.md) used signs and window counts. Here a denominator obstruction at 3 is essential to the proof.

## 1. Bridge facts and the case without 3

We use [R82-O, §§1–2](../../round82/r82-O/report.md), summarized here. Write $x\xrightarrow{g} y$ for consecutive reduced numerators with actual odd fee g. Thus $gy<2x$, $(x,gy)=1$, and $\mathrm{sf}(g)$ is coprime to y, where $\mathrm{sf}$ removes even prime powers. At
$x\xrightarrow{g}y\xrightarrow{h}z$:
$$
 -xz\,\mathrm{sf}(g)\mathrm{sf}(h)
 \text{ is a unit square at every odd prime in }y,\qquad
 ghxz\equiv7\pmod{\gcd(8,2y)}\quad(y\text{ even}).
 \tag{1}
$$
A bridge starts at $D=2^u$ and ends at the next pure head $D'=2^v$. Let $X_0,\ldots,X_k$ be the intervening odd heads, and g and h the **first and last** fees. Then
$$
 g X_0<2D,\qquad h D'<2X_k,\qquad gh D'/D<4X_k/X_0.
 \tag{2}
$$
For $k\ge1$ all these X are powers of the same odd prime p, by coprimality with the intervening nonpure even heads. The only possible increase is $3^c\to3^{c+1}$ with unit fees via $Y=2q^b$, where q is the other prime, $q\equiv1\bmod3$, $q\ge7$, and
$$
                     q^b<3^c<4q^b/3 . \tag{3}
$$
Indeed (1) at Y forces its dyadic exponent to be one and requires $-3$ square modulo q. These increases cannot be consecutive by (1) at the common 3-head. Consecutive powers of 3 cannot agree either, since equality of odd heads requires fee product 3 by (1) modulo four and the size bound, impossible for adjacent 3-heads. Thus $X_k\le3X_0$, and the same holds on each sublist. In particular when $X_k=3X_0$ the list alternates increases and decreases of exactly one exponent, starting and ending with an increase: the first and last internal even heads are both 2 modulo 3 with both neighboring fees one.

Call a prime eligible if it is 1 or 3 modulo eight, equivalently $-2$ is a square modulo it. Fill a smaller support to a pair of odd primes if necessary. First suppose neither prime is 3. An upward bridge gains exactly one level, g and h are one, and all X agree in $(D,2D)$. For a single X every prime in it must be eligible by (1). If both support primes are eligible, the last-crossing argument of R82-O case A gives at most one level: the next nondecreasing bridge after a last ordinary rise would have endpoint fees 1 or 3 and both incident odd heads are 1 or 3 modulo eight, contrary to (1) at the shared even head divisible by four.

If some prime is ineligible, each rising bin $(D,2D)$ must contain a power of just one prime. Three consecutive crossed bins must be supplied in order by $p,q,p$ since each prime is at least five. The ratio between the two p-powers is less than eight, so $p=5$ or 7. Since both are ineligible, the rising bridge using p must have $k\ge1$. All repeated X agree, so each interior pair has fee product 3. Each internal even head has form $2q^b$: equation (1) forces this dyadic order, as well as $q=1\bmod3$. Multiplying the square conditions at the $k+1$ odd p-heads requires $(-2)(-3)^k$ square modulo p (the internal even heads occur twice, and $D'=2D$). This excludes 7. Thus $p=5$, so the middle rising q-bridge must be single: otherwise $-3$ would be square modulo 5. Hence q is eligible as well as 1 modulo three, giving $q\ge19$. But in the **first** rising bin $D<X<2D$, the internal head $2q^b$ lies between $X/2$ and $2X$, so $D/4<q^b<2D$. The middle bin $(2D,4D)$ cannot then contain another power of q, since their ratio would be less than 16. This proves the theorem without 3.

## 2. The even-exponent gate for support $\{3,q\}$

Suppose now the pair is 3 and q. Call a bridge positive if $D'>D$ and flat if $D'=D$. For $k\ge1$, any nondecreasing bridge must use powers of 3: powers of $q\ge5$ would have to be constant by (2), but equality would require fee product 3 around an even head divisible by 3, impossible by coprimality in (1). When the odd heads are powers of 3 put $X_k=3^s X_0$; for nondecreasing bridges $s\in\{-1,0,1\}$. For a single odd head, whether or not a power, take $s=0$.

* If $s\le0$, a positive bridge gains one level with $s=0,\ g=h=1$. A flat bridge has $gh<4$.
* If $s=1$, the two internal contacts noted in §1 give
$$
         D\,\mathrm{sf}(g)\equiv D'\,\mathrm{sf}(h)\equiv1\pmod3 . \tag{4}
$$
Here $gh D'/D<12$ by (2), $3\nmid h$ and any positive 3-order of g must be even. For a gain of at least two levels $gh<3$, hence $g=h=1$ and u and v are both even by (4). Such a bridge gains exactly two levels since $D'/D<12$. For a gain of one, $gh<6$ and (4) forces a fee 5 at the **odd-exponent** pure endpoint, fee one at the other. On a flat bridge at an even-exponent D the possible pairs are
$$
                 (1,1),(7,1),(9,1),(1,7).
 \tag{5}
$$
Indeed $gh<12$ and each squarefree part must be 1 modulo three; the outgoing fee h cannot be 9.

If three levels are gained, there is a strictly intermediate even exponent w. On the first passage above $D=2^w$ one must enter D from below by a positive bridge, possibly take some flat bridges there, then leave by a positive bridge. This follows because the only two-level jumps start and end at even exponents, so cannot skip w. At this D, which is divisible by four, the arriving positive bridge and the departing one both have **incident fee one**. Write L and R for their incident odd heads, respectively. The following useful bounds include the one-level fee-5 cases:
$$
 D/2<L<3D/2,\qquad 2D/3<R<2D. \tag{6}
$$
For a one-level arrival actually $L<D$ (if $s=1$, the starting fee is 5 and $L<3D/5$); for a one-level departure $R>D$ (if $s=1$, the ending fee is 5 and $R>5D/3$). For a two-level jump use (2) and $X_k=3X_0$. We prove that this gate cannot be passed.

For each incident edge at D call the odd head multiplied by its fee the contact. By (1) each successive incoming and outgoing contact has product 7 modulo eight. The two groups of residues $A=\{1,3\}$ and $B=\{5,7\}$ must therefore alternate **across D**.

## 3. Eligible q

Both L and R are in A modulo eight. A flat bridge must start in B, and a flat bridge must end in B (the first and last flat bridges respectively). The only possible B contacts on a flat bridge come from fee 7 in (5), since otherwise the heads and incident fees are all 1 or 3 modulo eight. Thus some $s=1$ flat bridge starts with fee 7, and another ends with fee 7.

The former has $D/6<X_0<2D/7$ and the latter $7D/6<X_0<2D$ by (2). These are powers of three and their ratio is strictly between $49/12$ and 12, hence exactly 9. On each such bridge the first internal increase starts at $X_0$, so (3) gives q-powers in ratio strictly between $27/4$ and 12. Yet an eligible q satisfying (3) is at least 19. This is impossible.

## 4. Ineligible q: the denominator at 3

Now L and R are powers of three. Indeed a positive bridge with a single odd head permits only eligible primes there by (1), and §2 handles longer positive bridges. A flat bridge with a single odd head divisible by three is impossible: fee product 3 is excluded at that head, and product one would require $-1$ square modulo three by (1). Hence every flat bridge is either a list of 3-powers with $k\ge1$, or a single head $Q=q^b$ with
$$
                D/2<Q<2D,\qquad gh=1\ \text{or}\ 3. \tag{7}
$$
There is at most one possible Q because $q\ge5$.

**Debt rule.** A fee divisible by three on a Q-bridge leaves the denominator divisible by three. Once divisible by three it stays so until a fee divisible by nine. Indeed at a non-3-head the output order is $E+v_3(b+r)-v_3(g)$ at input order $E=v_3(b)$ and raw gap r. For $E\ge1$ this remains positive when $v_3(g)\le1$, since $g\mid r$; a fee 3 itself requires $E\ge1$. Reducedness precludes reaching a 3-head with this debt. In particular after a Q-bridge with fee product 3 the first subsequent 3-head must have incoming fee divisible by nine.

By (6) either $R=L$ or $R=3L$: the ratio lies strictly between $4/9$ and 4. A direct passage without flat bridges is impossible since their contacts lie in A.

### Different incident powers

Put $z=L$, $R=3z$, so $D/2<z<2D/3$. Normalize contacts by dividing by z modulo eight. Products across D still equal 7 since $z^2=1\bmod8$. The first flat bridge must start at 7 and the last must end at 5 (to meet the normalized contacts 1 and 3).

No flat 3-power bridge can do either. Its first head lies in $(D/6,2D)$ and its last in $(D/2,6D)$ by (2). Thus the first is among $z/3,z,3z$ and the last among $z,3z,9z$. With $s\le0$ both fees are one since 3 is forbidden at these contacts. In (5) a starting fee 7 forces $X_0=z/3$, giving initial contact $7/3=5\bmod8$, not 7. An ending fee 7 forces $X_k=9z$, giving final contact $7\cdot9=7\bmod8$, not 5. The other contacts are in A.

Consequently both extreme flat bridges use the same Q in (7). The last has fee product one by the debt rule, since the departing positive bridge immediately enters a 3-head at fee one. Therefore $Q/z=5\bmod8$. The first Q-bridge must have starting fee 3 to supply 7, and ends at 5. The next required contact is 3, so another Q-bridge cannot follow (its possible starts are 5 and 7). A 3-head must come next, at fee divisible by nine. This cannot be the departing positive bridge. The necessary flat bridge has $(g,h)=(9,1)$, $X_0=z/3$, $X_k=z$ by (2),(5). Its normalized final contact is again 1. The same reasoning now repeats: a start at 7 forces the paid Q-bridge, followed by this forced return to 1. No finite string can end at the required 5 and then legally depart.

### Equal incident powers

Write $z=L=R$, so $2D/3<z<3D/2$. At least one of the two positive bridges gains two levels, by the strict one-level bounds after (6); hence $q=1\bmod3$ by (3).

Every flat 3-power bridge has $X_0$ equal to $z/3$ or z (the range is $(D/6,2D)$). A starting fee of 9 is impossible since $X_0\ge z/3>2D/9$. At least one flat bridge must use Q: otherwise we need both a 7 starting fee and a 7 ending fee as in §3. These would force $X_0<2D/7$ and $X_0>7D/6$ respectively, impossible for the two available powers whose ratio is only three.

Consider the **last** Q-bridge. Its fee product must be one: the next 3-head cannot pay nine. But both D and Q are 1 modulo three. The two successive unit-fee rows $D\to Q\to D$ therefore both act by
$$
                             b\longmapsto b(b+1)\pmod3 .
$$
Every input reaches zero in at most two steps. The next 3-head is impossible by the same debt rule. This completes the proof of the two-level bound.

## 5. Size bound and diagnostic checks

Until the first pure head, if there are several odd heads they again form a list of powers of one prime as in §1. Thus the odd heads are below six times the first numerator, and the even heads through the first pure one below twelve times it. The same holds up to the next pure head or the end when starting from any pure D. Every pure head is at most four times the first pure head; multiplying gives $12\cdot4\cdot12=576$. Endpoint cases with no pure or no odd heads satisfy the same bound.

The proof does not use a floating-point estimate, a primality heuristic, or a finite-height computation. It remains an obstruction to unbounded growth with two odd head primes. It does not exclude the bounded local words, nor establish termination for arbitrary odd support.

### Independent checks

Run [audit.py](audit.py) with Python 3.9+ and assertions enabled. For §4 it partitions the entire rational interval of $z/D$ at all strict size thresholds for endpoint fees and relative powers, and checks the finite state (incoming contact, denominator multiple of 3 or not). It permits extra Q-fee placements even when size would forbid them, and both possible outgoing debt states at every valid internal 3-power list. In the different-power case four of eight abstract cells survive when ignoring debt, none with it. In the same-power case five of twenty survive without debt, none with it. These diagnostics supplement rather than replace the proof.

The word $(128,243,256,229,256,243,458,729,1024)$ with fees one passes every separate turn congruence by direct enumeration of odd digit residues; the $256,229,256$ passage forces entry into the denominator at 3. The same test script replays the sharp seed by exact rational subtraction and checks a second one, $64/81605425007$, constructed by [backward CRT lifts](inverse.py). That constructor imposes units at its chosen primes throughout; it is only a sufficient search for witnesses, never a proof of nonexistence.
