<!-- SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude -->
<!-- Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved. -->

# R3-O · When does an old prime force a decision?

[PROVED — PAPER] **Main result: a structural barrier, not an exclusion.** For every prescribed number $K\ge1$ of index-5 turns there is a genuine integer start that makes exactly those turns and then goes $26\to1\to0$. Changing just its 13- and 43-adic coordinates gives a single infinite local trajectory. Its valuation products are finite ordinary integers at **every** cut, agree with the genuine choices through the prescribed turns, grow on the doubly exponential scale, satisfy the exact multiplicative denominator law and even give the correct gcd fees. Apart from the fee 3, every new digit factor survives forever. All local additive equations hold to all precisions. Yet the ordinary integers reconstructed from the valuations fail the additive equation on the very next row. For $K\ge9$ one can see the failure modulo **5**, not just at one of the two changed places. Section 4 specifies exactly which objects are being compared.

[PROVED — PAPER] **Positive coupling results.** On an ordinary integer trajectory, a return of two future choices modulo the **cube** of an old denominator forces a lower bound on the intervening head/fee data, even across cancellations. For an untouched part there is an exact weighted return test; the square instead of the cube genuinely allows short returns. Separately, for any prescribed digit index one can arrange a prime first born there to force a later collapse from an arbitrarily high head to 1, with no payment between birth and collapse. Neither argument assumes a rise cap on the ambient algorithm.

[OPEN] No argument here forces the return, or the encounter with a multiple of a stored prime, on an arbitrary infinite rational trajectory. Neither HighExclusion nor #282 is settled. No new Lean certification is claimed.

## 1. Setup and the distinction between spending and erasing

[PROVED — PAPER] Work at a fresh cut of the distinct-odd rule, renumbered 0, with reduced positive $a_i/b_i$, odd $b_i$, and $b_0/a_0>3$. Write $n_i$ for the least odd integer at least $b_i/a_i$. An infinite distinct-choice trajectory reaches such a cut: otherwise, once the unconstrained choice is large, perpetual blocking would subtract a divergent tail of consecutive odd reciprocals. The unconstrained threshold does become large: a positive limiting remainder would also force eventual consecutive choices. At a fresh choice $n\ge5$ the next positive reciprocal threshold exceeds $n(n-2)/2>n$, so no earlier deletion matters again.

[PROVED — PAPER] Only positive-to-positive rows carry fees. Put
$$
 d_i=a_i n_i-b_i=g_i a_{i+1},\quad g_i=\gcd(d_i,b_i n_i),\quad
 b_{i+1}=b_i n_i/g_i,\qquad 0<d_i<2a_i.
$$
Here $d_i$ is the **raw gap on a reduced row**, not R2's last-cover factor. Set $s_i=d_i/a_i$ and $x_i=b_i/a_i$. Then
$$
 (a_i,d_i)=1,\qquad n_i=x_i+s_i,\qquad x_{i+1}=x_i+x_i^2/s_i. \tag{1}
$$
Thus $s_i$ in lowest terms determines both $a_i$ and $d_i$. Two successive ratios determine the first fee too. A head 1 instead chooses its odd denominator and stops. The odd fees imply alternating head parity.

[PROVED — PAPER] For $e=v_p(b_i), f=v_p(n_i), t=v_p(b_{i+1})$, unequal orders give $t=\max(e,f)$ by subtraction of the two fractions; a positive tie gives $t\le e$. Also $v_p(g_i)=e+f-t$. In particular a prime in both inputs is paid, but need not be lost. Until a prime in the denominator is paid it cannot divide a head or another choice. Even a payment need not allow a head hit. Summing $v_p(g_i)\ge2(e-t)_+$ separately to each prime's first minimum gives the R2 budget
$$
 (b_u/\gcd(b_u,\ldots,b_v))^2\mid G_{u,v}:=\prod_{u\le i<v}g_i,\qquad
 G_{u,v} a_v<2^{v-u} a_u\quad(v>u). \tag{2}
$$

[PROVED — PAPER] **An exact cumulative accounting rule.** Put $B=b_u$, $P=\prod_{u\le j<v}n_j$, $J=\prod_{u\le j<v}d_j$ and $G=G_{u,v}$. Then
$$
 g_j=\gcd(d_j,b_j^2),\qquad
 \gcd(B,P)=\gcd(B,G),\qquad
 \gcd(B^2,J)=\gcd(B^2,G).
$$
For the row identity multiply $b_jn_j$ by the unit $a_j$ modulo $d_j$ to get $b_j^2$. For the first product identity fix $p^e\parallel B$. Until a choice has order at least $e$, the denominator order stays $e$ and the fee order equals the choice order. At the first such choice both cumulative orders saturate at $e$ or higher. For the last identity $J=G\prod_{u<j\le v}a_j$. Any extra $p$ from those heads requires loss of the entire initial power, so (2) has already saturated the fee at $2e$.

[PROVED — PAPER] In particular $C_v=\gcd(B^2,J)$ increases by divisibility, $C_{v+1}/C_v=\gcd(B^2/C_v,g_v)$, and $a_v<2^{v-u}a_u/C_v$ for $v>u$. Thus the raw gaps alone read off **exactly the part of the fee product charged up to the old square budget**, not the loss of pole order. At an untouched $p^e\parallel B$, a first raw-gap hit of order $w>0$ pays $\min(w,2e)$ levels and gives the landing head order $(w-2e)_+$. This specifies the missing event: a fee needs a gap multiple, whereas a simultaneous head hit on that first contact needs strictly more than twice the old order.

[EXACT COMPUTATION] Neither product identity universally tolerates one more power of $B$. On the first row of $2/15$, the choice 9 and fee 3 differ modulo the second 3-level in the gcd test. On the first row of $14/183$, the gap 27 and fee 9 differ at the third 3-level. Both examples are replayed to termination.

## 2. A return of choices forces height or spending

### 2.1 Clean old powers: a weighted clock for arbitrary words

[PROVED — PAPER] **Theorem 1.** Fix $u\le k<l$ with positive rows through $l$. Let $D>1$ be a unitary divisor of $B=b_u$, meaning $(D,B/D)=1$. First suppose $(D,G_{u,l+1})=1$. Put
$$
 S_{kl}=\sum_{j=k}^{l-1}\frac{a_j}{d_j},\qquad
 L_{kl}=\operatorname{lcm}_{k\le j<l}d_j .
$$
All heads and gaps in the window are units modulo $D$. In rationals with denominators coprime to $D$,
$$
 n_l-n_k\equiv s_l-s_k+x_u^2 S_{kl}\pmod{D^3}. \tag{3}
$$
If $D>2\max(a_k,a_l)^2$, equality of the two choices modulo $D$ is equivalent to $(a_k,d_k)=(a_l,d_l)$ and also to equality modulo $D^2$. Whenever the two pairs coincide, even without this size test,
$$
 n_l\equiv n_k\pmod{D^3}\quad\Longleftrightarrow\quad D\mid L_{kl}S_{kl}. \tag{4}
$$

[PROVED — PAPER] **Proof.** By §1 all prime powers of $D$ persist without reuse. Equation (1) gives $x_j\equiv x_u\bmod D^2$ for every later cut in the window, so $x_j^2\equiv x_u^2\bmod D^3$. Sum (1), then add the gap difference. The numerator $a_kd_l-a_ld_k$ has absolute value strictly less than $2a_ka_l$. If it vanishes modulo a larger $D$, it is zero over the integers. Reducedness of the ratios gives the pair equality. For (4), $x_u/D$ and $L_{kl}$ are units at every prime of $D$. Positivity makes $L_{kl}S_{kl}$ a **nonzero** integer. This is where a mere telescoping congruence acquires a size obstruction.

[PROVED — PAPER] **A decision rule with no cleanliness assumption in its input.** Take an arbitrary such $D\parallel b_u$, a proposed integer cap $A\ge1$, and $L_A=\operatorname{lcm}(1,\ldots,2A)$. If
$$
 D>\max\{2A^2,(l-k)A L_A\},\qquad n_k\equiv n_l\pmod{D^3},
$$
then some $a_j>A$ for $u\le j\le l$ **or** a prime of $D$ is paid on $[u,l]$. Indeed otherwise $L_{kl}\mid L_A$ and $0<S_{kl}\le(l-k)A$, contradicting (4). If the bases of $D$ all exceed $2A$, the payment alternative itself requires a head above $A$. This is an implication about an observed modular return, not a guarantee of a return by a deadline.

[PROVED — PAPER] **Why the cube matters.** In two turns of index 5 with $5^e\parallel b_0$ ($e>0$), $s_0=s_2$ and $S_{02}=26/43+43/78=3877/3354$ is a 5-unit. Thus $v_5(n_2-n_0)=2e$ by (3). Section 4's construction permits any $e$ by CRT. An arbitrarily large old power can therefore have a two-row return modulo its square with no increase of the ceiling or payment at that prime.

### 2.2 The full old denominator, even when primes are erased

[PROVED — PAPER] **Theorem 2.** In $t\ge2$ successive positive rows beginning at $u$, put $T=2^t a_u$. If
$$
 b_u>2t T^{t+3}, \tag{5}
$$
then **all $t$ choices are distinct modulo $b_u^3$**, with arbitrary fees. More precisely, for $u\le k<l<u+t$, set $A_i=G_{u,i}a_i$ with empty product 1 and $Q=\operatorname{lcm}(A_{k+1},\ldots,A_l)$. If $b_u^2>2T^2$, a cubic collision forces both
$$
 (a_k,d_k)=(a_l,d_l),\qquad b_u\mid A_k A_l\, Q S_{kl}. \tag{6}
$$
Here $Q$ clears the ratios $A_j/A_{j+1}=a_j/d_j$. No inversion of a paid prime is involved.

[PROVED — PAPER] **Proof.** Write $B=b_u$, $U_i=\prod_{u\le j<i} n_j$, $V=\prod_{k\le j<l}n_j$. Then $A_{i+1}=A_i n_i-BU_i$, $A_i\equiv a_u U_i\bmod B$. Expanding the recurrence just on $[k,l)$ gives $A_l=A_k V-BU_k\sum_{j=k}^{l-1}V/n_j$. Consequently
$$
 A_kA_l(n_l-n_k)=\Delta+B^2 W,\quad
 \Delta=A_k A_{l+1}-A_l A_{k+1},\quad W=U_k^2\sum_{j=k}^{l-1}V/n_j .
$$
The integral second-order coefficient satisfies
$$
 a_u^2 Q W\equiv A_k A_l\,Q S_{kl}\pmod B. \tag{7}
$$
Indeed in the $j$th summand write $U_k^2V/n_j=U_k U_j\prod_{j<r<l} n_r$. Replace the two initial products after multiplication by $a_u^2$; then use $Q=(Q/A_{j+1})A_{j+1}$ and $A_{j+1}\prod_{j<r<l}n_r\equiv A_l\bmod B$. This accounts for losses at **all** earlier cuts, including ties and reacquisitions.

[PROVED — PAPER] A cubic collision gives $B^2\mid\Delta$, while $|\Delta|<2T^2$ by (2). Thus $\Delta=0$, which gives equality of the reduced ratios, and $B\mid W$. Equation (7) proves (6). But $0<A_kA_l Q S_{kl}<tT^{t+3}$ since every $A_i\le T$, $Q\le T^{l-k}$ and $S_{kl}\le(l-k)T$. This proves (5).

[PROVED — PAPER] **Effective fixed-seed window.** Equation (1) gives $b_u\ge x_u\ge2(b_0/(2a_0))^{2^u}$ and $a_u\le2^u a_0$. Thus a sufficient test using only the seed and indices is
$$
 t(2^{t+u}a_0)^{t+3} < (b_0/(2a_0))^{2^u}.
$$
In particular $t=\lfloor c\,2^{u/2}\rfloor$ works at every sufficiently late cut for any $c>0$ with $c^2<\log_2(b_0/(2a_0))$: divide the base-two logarithms by $2^u$ and the left side tends to $c^2$. The displayed exact test, not an unspecified asymptotic constant, can be used at any cut. This does not invoke a density-one subsequence.

[PROVED — PAPER] **Why the test does not force a return.** Pigeonholing $t$ choices into $B^3$ residues cannot force a collision in (5), since $t<B^3$. In (3), when a ratio recurs, the second-order change is a positive weighted walk modulo $D$. It can keep moving rather than forcing a fee, as the finite examples in §4 illustrate.

## 3. Which finite data can influence a continuation?

[PROVED — PAPER] **Finite programming lemma.** Prescribe a finite positive head/fee word $W=(a_0,\ldots,a_m;g_0,\ldots,g_{m-1})$, with the row inequalities and odd fees. Put
$$
 M_W=2\prod_{i=0}^{m}a_i\prod_{i<m}g_i.
$$
For fresh starts $b>3a_0$ the exact set realizing the word is a union of residue classes modulo $M_W$. If two starts agree modulo $R M_W$, all their corresponding cuts and choices agree modulo $R$ whenever one realizes the word. To see this, propagate $n=(b+gc)/a$ and $b'=bn/g$, losing at most the factor $ag$ of precision. Before division test divisibility and oddness; after it test $(b',c)=1$. That last test is equivalent to exact cancellation once the prescribed divisions hold. The terminal head is included in $M_W$. The growth and row inequalities ensure freshness and minimality.

[PROVED — PAPER] **Splicing.** Suppose finitely many feasible words share an initial block. Fix any exterior modulus $R$ coprime to all their $M_W$. Any common starting residue modulo $R$ can be combined with each branch's own legal class by CRT. Hence the same outside prime acquisitions and finite-precision observations on the common block can accompany **every one** of those branches. After a marked prime enters, the later residues need not be the same on different branches: they follow (1) with the actual new gaps. No assertion of probabilistic independence, or freedom at a fixed integer start, is implicit here.

[PROVED — PAPER] **There are enough tags, without a prime-values conjecture.** Fix a witness and any finite set $S$ containing the primes of $M_W$. Preserve the valuations of all choices at $S$ by taking $R=\prod_{p\in S}p^{1+\max_i v_p(n_i)}$ and varying the seed by multiples of $R M_W$. All $n_i$ tend to infinity along that progression by the positive polynomial recurrence. Outside $S$ a prime dividing a choice divides neither the initial denominator nor any other positive-row choice, since a second use would divide a fee. Thus every slot simultaneously has an outside divisor $c_{i+1}$ with $n_i/c_{i+1}$ **constant** along the progression. Iterating with enlarged $S$ gives as many distinct prescribed-slot tags as desired; to reserve them for several branches, exclude the union of their modulus supports before choosing tags on the common prefix. This is a fixed-word, varying-seed statement, not R2's fixed-seed asymptotic.

[PROVED — PAPER] **Exact missing diagonal condition.** For an infinite specified word let $m_j$ be the least integer $b>3a_0$ in the legal classes for its first $j$ rows, or $+\infty$ if empty. These minima are computable by finite residue tests and nondecreasing by nesting. A single ordinary start exists **if and only if** $\sup_j m_j<\infty$: in that case the integer minima stabilize. Having no empty finite level only supplies compatible local starts (take an infinite branch in the finitely branching tree of compatible residues). The next construction retains even the size of the prime inventory in that local alternative.

## 4. A matched terminating start and an infinite local counter-profile

### 4.1 Two controllable last digits

[PROVED — PAPER] A turn of the reduced word $(26,43;1,3)$ from denominator $b$ has
$$
 n=(b+43)/26,\quad y=bn,\quad n'=(y+78)/43,\quad F(b)=y(y+78)/129.
$$
Use $b\equiv27\bmod36$ initially. The condition $b\equiv3\bmod4$ gives odd choices and $F(b)\equiv3\bmod4$ (odd $y$ gives $y(y+78)\equiv3\bmod4$). At 3, $9\mid b$ makes $n$ a unit and $v_3(n')=1$, so the valuation of $b$ is unchanged. At primes other than $2,3,13,43$ the divisions are by units and there is no head or fee factor to check.

[PROVED — PAPER] At 13 take inputs $b=9+13z$. Then $y=(9+13z)(4+z)/2$ and $F(b)\equiv-y^2\bmod13$. Require $y\equiv2$ to return to 9, or $y\equiv4$ to reach 10. Both choices specify a unique $z\bmod13$; the derivative of $F(9+13z)$ in $z$ is a unit on either class. At 43 take $b=37+43z$. Then $y\equiv8\bmod43$, and
$$
 F(37+43z)=\frac{y}{3}\frac{y+78}{43}
$$
is an integral local polynomial in $z$ with unit derivative modulo 43: $y$ is a unit and $(y+78)/43$ has linear coefficient $(2\cdot37+43)/26$ modulo 43. It can return to 37 or reach 1. All listed input, intermediate and output denominators are units at their respective primes.

[PROVED — PAPER] On each chosen branch, changing the input by a unit times $p^r$ for $r\ge2$ changes the output by a unit times $p^{r-1}$, by Taylor expansion in $z$. Thus after fixing $j$ turns, the next free base-$p$ digit ranges bijectively over the possible next input lifts at precision $p^2$. Starting with one digit, use $K+1$ digits to return for $K-1$ turns and select **10 at 13, 1 at 43** on the last one. CRT with 27 modulo 36 gives $b_*$ modulo $36\cdot559^{K+1}$; take a representative above 130. Equivalently the choices that always return (using $+2$ for $y$ at 13) define fixed points $\xi_{13},\xi_{43}$ in the respective local rings: the returning input classes are unique at each depth and nested, and their images have the same itinerary one turn shorter. Their reductions agree with $b_*$ modulo $p^K$, not modulo $p^{K+1}$.

[PROVED — PAPER] The ordinary seed $26/b_*$ makes exactly $K$ turns: the gap inequalities, divisions and reduced output checks above suffice. At the resulting 26-cut the denominator $B$ is $10\bmod13$, $3\bmod4$ and divisible by 9. Now $(B+3)/26$ is odd integral, with gap 3 and fee 3. The next head is 1; one further subtraction terminates. This is an actual exit, not a mere failure of the desired word. There are $2K+2$ subtractions.

### 4.2 All places at once, with finite valuation products

[PROVED — PAPER] **Theorem 3 (non-diagonal model).** Use the same $b_*$ at every prime except 13 and 43, and replace just those two coordinates by $\xi_{13},\xi_{43}$. In the product of the local integer rings iterate the prescribed turn forever. This means componentwise equations, not division by a nonunit in the product: the local divisions above are exact. The same ordinary heads and fees work at every place. For any finite depth and any finite precision list, the local coordinates can be matched by a genuine finite integer trajectory: take enough extra digits for the divisions as in §3 and apply CRT. This does **not** assert a common integer at all depths.

[PROVED — PAPER] For a tuple $w$ of nonzero local coordinates define its content $C(w)=\prod_p p^{v_p(w_p)}$ when finite. Write $B_i=C(\widehat b_i)$, $N_i=C(\widehat n_i)$. To compute them, iterate in positive rationals from $z_0=b_*$, with the prescribed, not reselected, gaps:
$$
 q_i=(z_i+d_i)/a_i,\qquad z_{i+1}=z_i q_i/g_i .
$$
At every place except 13 and 43 these are precisely the chosen local coordinates. At the two exceptional places the fixed-point trajectory has both choices and both denominators units. Until cut $2K$ the rational trajectory is the ordinary one, with the same unit property there. In particular the contents through that cut and the first $2K$ choices agree with the ordinary trajectory.

[PROVED — PAPER] Write $z_i=B_i/E_i$ in lowest terms, initially $E_{2K}=1$ at the switch. For $i\ge2K$ let $c_i=13$ at even $i$ and $43$ at odd $i$. Then exactly
$$
 q_i=\frac{N_i}{c_i E_i},\qquad E_{i+1}=c_i E_i^2,\qquad
 a_i N_i=c_i(B_i+d_i E_i),\qquad B_{i+1}=B_iN_i/g_i. \tag{8}
$$
In particular $B_i,N_i$ really are the ordinary numerators of these auxiliary rationals, and every content is finite.

[PROVED — PAPER] **Proof of (8).** At the switch $z\equiv10\bmod13$, so $z+43$ is a unit and the first choice acquires denominator 13. At 43, $z\equiv1$ gives $y\equiv5$ and $y+78\equiv40$, so the second choice acquires denominator 43 as well as retaining its 13-part. Once the valuation of $z$ at either exceptional prime is negative, adding a positive integer gap leaves that valuation unchanged; division by $a_i$ adds exactly the indicated denominator factor. No other denominator prime can occur by the local integral construction, including the exact 3-division. This proves the formulas by induction, and also shows that no exceptional prime occurs in the ordinary numerators after the switch.

[PROVED — PAPER] **What the model passes.** All $B_i,N_i$ are odd, $(a_i,B_i)=1$, and
$$
 \gcd(a_i N_i-B_i,B_iN_i)=g_i .
$$
Indeed outside 3, no prime can divide both $B_i,N_i$: in the local equations that would divide a gap, whose only possible bases are $2,3,13,43$. A prime dividing the displayed gcd must divide both inputs by reducedness. At 3 the even-index choice is a unit and the odd-index choice has valuation 1 against $v_3(B_i)\ge2$, yielding exactly the stated gcd. Thus $N_i/g_i$ is coprime to $B_i$ and to all other such factors, and remains in every later $B_j$. Their product with $B_0$ is exactly $B_j$ at cut $j$ (using indices $i<j$). Every positive-row use of an old base is at 3, with no loss of its level.

[PROVED — PAPER] **Scale is not the missing datum.** After the switch $z_i>130$ increases since $a_i g_i\le129$ and $z_{i+1}=z_i(z_i+d_i)/(a_i g_i)$. Thus $B_i/2<N_i<2B_i$ and $B_i^2/6<B_{i+1}<2B_i^2$. At offset $r$ this bounds $B_{2K+r}$ between $6(B_{2K}/6)^{2^r}$ and $(2B_{2K})^{2^r}/2$ (allow equality at $r=0$). In particular the permanent private part has logarithmic loss at most $\log3$ **on every row**, not just density one. The prescribed heads hit 43 infinitely often, and the prescribed raw scale triples per turn.

[PROVED — PAPER] **What it fails.** Content discards local units. At the first switched choice, $26N_{2K}=13(B_{2K}+43)$, not $B_{2K}+43$; the projected gap is $12B_{2K}+559$, not even in the greedy cell. At $K\ge9$, $5\mid B_{2K}$ by §6, so the projected $26N_{2K}$ is 4 modulo 5 instead of 3. The actual local choice at 5 still satisfies the exact equation. More generally every local identity obtained by expanding a finite reciprocal tail is valid componentwise in the local fields, while the reconstructed integer choices are not those local points. This is not a counterexample to (3) or (7), which require **the same integer** in the congruences and the size bounds.

[PROVED — PAPER] The model is provably non-diagonal even at the start: its 5-coordinate is the ordinary $b_*$, which identifies that integer uniquely if a diagonal integer exists, while its 13-coordinate differs modulo $13^{K+1}$. The obstruction demonstrated is narrow but global: local recurrences with all jets, finite content, correct multiplicative transport, gcd fees, private mass, and doubly exponential size **taken together** do not enforce diagonal compatibility. This does not rule out a proof using the actual integers' units or the sharp additive equation; it identifies exactly what such a proof must not discard.

### 4.3 A price for repeating the local branches on ordinary integers

[PROVED — PAPER] Write $X_j$ for the 26-denominator at turn $j$ of any genuine consecutive index-5 block and $Y_j=X_j(X_j+43)/26$. Mark a turn by $(Y_j\bmod13,X_j\bmod43)$. If two blocks of $L\ge1$ marks starting at $j$ and $j+r$ agree, $r>0$, and $9\mid X_j$, then
$$
 \frac{X_j^2}{3}\,13^{L+1}43^L\ \mid\ X_{j+r}-X_j,\qquad
 13\cdot559^L\le\frac{3(X_{j+r}-X_j)}{X_j^2}. \tag{9}
$$
The old mass and the cost of matching later division digits multiply; neither part is an estimate on the number of distinct primes.

[PROVED — PAPER] **Proof.** All legal inputs are $9\bmod13$ and satisfy $X^2\equiv-2028\bmod43$, hence $X\equiv\pm6\bmod43$. Equal 13-marks mean equal inputs modulo $13^2$ by §4.1; the 13-derivative in the divided coordinate is a unit because $Y$ is a unit (the return is reduced). Equal 43-marks give equal inputs modulo 43, and the divided map has nonzero linear reduction on either sign, since $2X+43$ and $Y$ are units there. Along each matched pair the order of the input difference drops by exactly one on applying $F$ at either prime. Thus $L$ matching marks cost $L+1$ digits at 13 and $L$ at 43. Separately,
$$
 F(X)-X=\frac{X^2(X^2+86X+3877)}{26^2\cdot129}.
$$
The $3$-order stays fixed and all other old prime powers persist, so each displacement from turn $j$ to $j+r$ is divisible by $X_j^2/3$. This factor is coprime to $13\cdot43$. Multiply and use strict growth. In particular an infinite ordinary index-5 path could not have eventually periodic marks, even at **one** of the two places: fixing $j,r$ would give unbounded divisibility of a fixed nonzero difference there. This argument does not make a nonperiodic branch itinerary impossible.

[PROVED — PAPER] The terminating family itself pays a diagonal cost. In $R(X)=X^2+86X+3877$ each local fixed point is a root. As $b_*\equiv\xi_p\bmod p^K$, the factorization $R(b_*)=(b_*-\xi_p)(b_*+\xi_p+86)$ gives $13^{K+1}43^K\mid R(b_*)$; at 13 the second factor is also zero modulo 13. This explicit lower bound on the seed size is **branch-specific**. It is not a bound for the minimum over all sign itineraries.

## 5. Unbounded heights: making an old prime fire

[PROVED — PAPER] **Theorem 4 (prescribed birth, delayed compulsory payment).** For any fixed row index $i\ge0$ there are arbitrarily large primes $p>i+3$ and genuine starts of head 2 for which the first choice divisible by $p$ is $n_i$. The heads climb by ones to $p-1$. The first fee at that prime is then exactly $p$, forcing the next head to be 1, not $p$. The prime is **not erased**. Other private tags can be placed simultaneously in any fixed finite initial block shorter than the climb. The assertion concerns different finite starts, not an infinite unbounded solution.

[PROVED — PAPER] **Forcing mechanism.** Take $b_0\equiv-1\bmod 2(p-1)!$, sufficiently large. At head $a$ maintain $2\prod_{h=a}^{p-1}h\mid b+1$. The least odd choice is
$$
 n=1+(b+1)/a,\qquad an-b=a+1.
$$
For $a<p-1$, $b\equiv-1$ and $n\equiv1\bmod (a+1)$, so the fee is 1. The identity $bn+1=(b+a)(b+1)/a$ carries the induction forward. At $a=p-1$ the gap is $p$. If $p$ entered earlier, it still divides $b$, hence $n$ too. The gcd is exactly $p$ and $v_p(bn/p)\ge1$. The trigger is the forced raw gap, not an assumption that the reduced head visits a forbidden multiple.

[PROVED — PAPER] **Programming the prime, not guessing prime values.** First produce the short fee-one block through row $i$, for example with $b_0\equiv-1\bmod 2(i+3)!$. By §3, excluding any finite list including primes $\le i+3$, one can find a witness $w$ with a prime $p$ outside that list dividing its $n_i$. It cannot divide the earlier denominator or choices. Now impose **both** the long factorial condition for this $p$ and $b_0\equiv w\bmod p$. They are coprime conditions. Through row $i$ all divisions of the short word are units at $p$, so the exact birth is preserved. Enlarging the excluded list proves unboundedness of the available trigger primes. To add co-tags choose $p$ beyond the desired block, then reserve primes $>p$ via §3 on that block and combine their residues by CRT. This argument neither assumes prime polynomial values nor asserts that every prime is available at a specified row.

[PROVED — PAPER] **How much common inventory can coexist with different endings?** Fix primes $5\le p<q<r$ and an integer $h\ge1$. For $P=p$ and $P=q$ separately impose
$$
 b_0\equiv-1\pmod{2(P-1)!},\qquad b_0\equiv-3\pmod P,\qquad
 b_0\equiv 2D-3\pmod{rD},\qquad D=r^h .
$$
Use the least positive representative, increasing it by one modulus if needed for freshness. Then $n_0=(b_0+3)/2$ contains $D$ exactly at $r$ and contains $P$. The $P$-payment ends the climb at $P-1$, while $D$ remains untouched on every later positive row. Since $n_0/D$ is bounded explicitly by $2(P-1)!\,P r+2$, the common prime power occupies a fraction tending to one of **both** first-choice logarithms. In the longer run, the shorter run's trigger $p$ is absent from the denominator through the head $p$: the unit climb actually reaches it. A smaller part, not the dominant isolated part, decides the earlier collapse. The two inputs are not the same integer.

### The two HighExclusion regimes

[PROVED — PAPER] **Bounded heads, arbitrarily late $\ge43$.** On any segment capped by $A$, every denominator prime $p>2A$ is permanently unavailable for payment **within that segment**. On an infinite capped tail it is permanently unavailable, even for nonperiodic words with cascading fees. For each $p\le2A$ there is at most one choice in the segment with $p^{v_p(n_i)}>2A$: an earlier denominator at that high level cannot tie or be overbid without a fee exceeding $2A$, and a first such choice otherwise installs the level. Consequently outside at most $\pi(2A)$ rows the small-base part divides $\operatorname{lcm}(1,\ldots,2A)$. This is an effective **count**, not a uniform time of the last exception. An argument requiring all long-lived large primes to be spent would in particular have to exclude this whole regime, not just analyze unbounded escape. Section 4 shows why the local version of such an exclusion fails.

[PROVED — PAPER] **$\limsup a_i=\infty$.** There is no global head cap to justify discarding primes above a fixed threshold. A prime in $b_u$ that ever divides a later head must first lose its full level, with the joint cost (2). For a fee, a mere raw-gap multiple can already suffice as in Theorem 4. Equation (6) instead restricts simultaneous returns of the choices even if the original powers no longer survive. None of these implications reverses: unboundedness alone does not specify which residue classes the heads or raw gaps visit. For example, the abstract increasing list $1+jt$ avoids every prime dividing $t$; this observation is about residue logic only, **not** a proposed orbit.

[OPEN] A sufficient additional input for this approach would be a fixed-seed forcing law producing, at some cut satisfying (5), a cubic return inside that window. A different one would be a quantitative covering law forcing enough old powers to meet heads by a cut violating (2). Neither follows from finite-word programmability. For the bounded alternative, proving divergence of the legal-class minima of §3 for every surviving high word would suffice. No such law is supplied here.

## 6. Adversarial checks and reproducibility

[EXACT COMPUTATION] Run from the lab root, with assertions enabled:

    python3 -B theory-exploration/round3/r3-O/verify_r3_o.py

[EXACT COMPUTATION] The verifier uses standard-library integers and fractions, no external files, network, floats or other scripts. For the small complete traces it checks the row equations, the change of seed by a full observation modulus, (2) and the cumulative gcd rules at all intervals, the integral identity and (7) on every $u\le k<l$, and (3)–(4) on the full prime-power part of $b_u$ outside the remaining fees. Its large replays carry the true denominator modulo $R M_W$ and discard $a_i g_i$ of precision per row. Terminal 1 means the following subtraction is exact. Finite checks do not certify the all-depth proofs.

### Index 5 and delayed exits

[EXACT COMPUTATION] Iterating the whole field under $F$ gives image sizes, including the input field and ending at $\{0\}$:

| Tier | Prime | Sizes |
|---|---:|---|
| [EXACT COMPUTATION] | 5 | 5, 2, 1 |
| [EXACT COMPUTATION] | 11 | 11, 5, 3, 2, 1 |
| [EXACT COMPUTATION] | 29 | 29, 11, 6, 5, 4, 3, 2, 1 |
| [EXACT COMPUTATION] | 41 | 41, 16, 12, 9, 6, 5, 4, 3, 2, 1 |

[PROVED — PAPER] For an arbitrary legal turn the second fee implies $3\mid y,n'$, so the output is a multiple of 3. Writing $b=3z$ gives $F(3z)/3\equiv z(z+1)\bmod3$, reaching zero within two more turns. Thus after nine turns $H=9\cdot5\cdot11\cdot29\cdot41=588555$ divides the 26-cut denominator. In any positive continuation first encountering all five bases in the heads collectively, (2) charges $H^2$; the last new base makes the landing at least 3, or 6 at even distance by parity. A simultaneous landing requires at least $H/3$, doubled at even distance. These arguments are the R2 red-team strengthening, not new bounds.

[EXACT COMPUTATION] With $H^2=346396988025$, the first distances $\ell$ allowing $26\cdot2^\ell>H^2$ times the respective landing minima are **37** and **53**. Neither is asserted attainable. The constructed stop immediately after nine turns meets neither antecedent: a 3-fee landing on 1 is not a 3-head hit.

[EXACT COMPUTATION] The selected starts $b_*$ at $K=1,2,3,9$ are respectively $3855159$, $1113371775$, $1279823121495$, $105159082494399505107392401047$. Full replays for the first three include five switched rational rows each; modular replay also checks $K=9,32,64$ and integer siblings lasting two more turns. A five-turn control uses the opposite pair of marks $(11,6)$ for four turns, testing (9) through a three-mark overlap. A separate $5^{60}\parallel b_0$ start gives $v_5(n_2-n_0)=120$. In a three-turn stop and a ten-turn stop the following common tags are acquired on rows 0 through 5, respectively, and not paid: $(47,53),(61,67),(59,83),(101,137),(89,107),(197,251)$. These are witnesses for the splice, not independently drawn samples.

### High cascades and armed climbs

[EXACT COMPUTATION] The head lists include the initial numerator and the final 1; fees exclude the subtraction to zero. The last two controls came from testing multiples of 9 near the lower denominator boundary of a chosen odd cell. No extremality claim is made.

| Tier | Seed | Positive heads | Fees |
|---|---|---|---|
| [EXACT COMPUTATION] | $395/3719$ | 395, 626, 1033, 1712, 1117, 2078, 2587, 5024, 2927, 1018, 283, 2, 1 | 1, 1, 1, 3, 1, 1, 1, 3, 5, 7, 25, 1 |
| [EXACT COMPUTATION] | $157/1137$ | 157, 92, 59, 28, 47, 4, 7, 2, 1 | 3, 3, 3, 1, 15, 1, 3, 3 |
| [EXACT COMPUTATION] | $3751/71289$ | 3751, 2494, 757, 464, 163, 46, 11, 2, 1 | 3, 3, 3, 3, 7, 5, 7, 3 |
| [EXACT COMPUTATION] | $19636/373095$ | 19636, 13087, 6274, 731, 452, 157, 58, 31, 2, 1 | 3, 3, 9, 3, 3, 3, 3, 15, 3 |

[EXACT COMPUTATION] The last control has **nine consecutive nonunit fees**. All four pass the cleared-coefficient tests without assuming clean denominators. For Theorem 4 the triples $(p,\text{birth head},b_0\bmod p)$ checked are $(11,4,3),(13,3,3),(19,12,4),(101,46,14)$. In the last, a prime born at head 46 first gets paid at 100. The pair $P=11,47$ with $D=53^{512}$ satisfies $n_0^9<D^{10}$ in both runs. Neither long survival nor the eventual payment is inferred by extrapolation.

### Terminating shadows and concentrated inventory

[LEAN VERIFIED] Reference scope only: the authorized odd archive's `updates/2026-12-19/creative-D-shadows/proofs/Shadows.lean` defines Shift, Match, Tracks and EndAt and proves the odd replacement and odd_shadow results. No Lean build was run here.

[PROVED — PAPER] At a positive cut with remainder $t/B$, replace it by $\sum_{j=1}^{t}1/(B h_j^2)$. Use $m=8\cdot3^4\cdot5\cdot11\cdot13\cdot29\cdot41\cdot43$, $L=2m$ times the lcm of the reduced denominators through the cut, $h_j=1+L\prod_{k<j}h_k^2$, $U=\prod h_j$. These odd factors are pairwise coprime and coprime to the old denominators. For the decrease $\delta$, $U^2\delta=(tU^2-\sum_j(U/h_j)^2)/B$ is divisible by $m$ and coprime to $U$ by reducing at each factor. On a matched prefix the new reduced denominators are the old ones times $U^2$, so fees agree although literal heads need not. The greedy inequalities must still be checked for an explicit replacement.

[EXACT COMPUTATION] The verifier checks those inequalities, exact tail lengths, shifts and all matched coordinates at cut 6 of $26/22149592695$ and cut 7 of $157/1137$, both with $t=2$. It audits the original and the different terminating seed separately. These are not identical-head counterexamples to the return theorem.

[PROVED — PAPER] For the sum of reciprocals of $9,9^2,\ldots,9^{2^m}$, the tail after $n$ is at most $1/(n^2-1)<2/(n(n-2))$, inside the odd greedy cell. Every positive suffix has reduced denominator $9^{2^m}$: on clearing that denominator its numerator is 1 modulo 3. Each positive-row fee is the entire digit. Thus there is just one base and $a_0>9^{2^m}/9$ for $m\ge1$. Thus fixing $n_0=9$ does not fix the numerator term in §2 or give a uniform many-base conclusion.

[EXACT COMPUTATION] Replays for $m=1,2,5,9$ pass the full paid-prime identity. The clean detector may have $D=1$ here and then says nothing. The bound on exceptional small powers in §5 uses the actual cap, not a common constant across these inputs.

[PROVED — PAPER] **Anti-fallacy summary.** Distinct bases count stored resources, not required visits. The delayed payment in §5 separates finite isolation from permanence. The all-cut estimates in §2 do not discard exceptional indices; no density-one assertion is used to control them. All branching arguments use exact residue classes, not random independence of future heads. CRT families, shadows and the towers change the seed. The infinite model has explicitly incompatible local coordinates.

## 7. Academic value assessment

[PROVED — PAPER] **(a) Specific to #282.** The index-5 exit lifts, the two-place content construction, and the prescribed-birth trigger use the exact odd cells, local division rules and reduced fees. The forced field primes and 37/53 delay calculation are controls from R2-O and the O audit, not advances claimed here. The distinction between a carried payment and an erasure also appears in the authorized December 22 carried-fee notes.

[PROVED — PAPER] **(b) Independent content.** The cleared congruence (7) is an integer identity for chains $A_{j+1}=A_j n_j-BU_j$, $U_{j+1}=U_j n_j$, $U_u=1$, with nonzero positive terms; it needs neither oddness nor greedy selection. The positive rational sum gives a noncollision criterion when sizes are controlled. Its utility outside such chains has not been established. The finite splicing argument itself is elementary CRT.

[PROVED — PAPER] **(c) Literature overlap, limited check.** Jukka Pihko's [2001 paper, §2](https://www.fq.math.ca/Scanned/39-3/pihko.pdf) treats the reduced gap, parity and cancellation cases; [his 2010 paper, Corollary 3.6](https://www.fq.math.ca/Papers1/48-3/Pihko.pdf) already supplies factorial families with heads $a,a+1,\ldots,p-1,1$. The long climb and terminal head pattern are therefore not the contribution of §5; the extra statement specifies the earlier acquisition and later use of the triggering prime and the simultaneous private tags. The papers' possible initial repeat is irrelevant on our fresh suffix. The authorized creative-A notes already use variable initial labels, polynomial gap dynamics and local expansion to obstruct periodic residue itineraries; R2-O already gives a periodic local return clock. This comparison is not an exhaustive search or a priority claim.

[OPEN] **(d) Remaining gap.** For bounded high corridors, neither the size nor the permanence of the invisible inventory proves divergence of the least legal seeds. For genuinely unbounded trajectories no forcing law is known here that compels the required raw-gap multiples, sufficiently rapid collective erasure, or a forbidden cubic return. The non-diagonal model is not an infinite ordinary orbit. No claim of priority, publication readiness or resolution follows from the internal checks.
