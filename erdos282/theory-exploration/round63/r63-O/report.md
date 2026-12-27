SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R63-O | The two possible early resets after the first exponent loss

## 1. A local alternative on the original fresh suffix

Assume infinite survival with all subsequent numerator rises at most three. At a reduced state $4/B$ with $3\mid B$, the following is necessary. Start by rising by threes, with no cancellations. The first departure **through input 193** is confined to the following table. Each entry after an arrow is the new numerator; the arrow label is the cancellation.
$$
 \boxed{\begin{array}{c|c}
 \text{first departure}&\text{required continuation}\\\hline
 67&67\xrightarrow{1}50\xrightarrow{1}13\xrightarrow{9}2\\
 193&193\xrightarrow{3}98\xrightarrow{1}85\xrightarrow{81}2
 \end{array}} \tag{1}
$$
If neither occurs, the first 64 rises are all +3 and reach 196. In particular **every case reaches 67 by 21 successive rises of three**. The first row requires $v_3(B)=1$, and the second $v_3(B)\le2$. Thus $27\mid B$ forces all 64 rises. This is a finite necessary-condition result; neither reset is asserted to be realizable on a surviving trajectory.

Indeed a rise of three on these heights preserves $v_3(b)$ since $a\equiv1\bmod3$ and $ad=b+a+3$ force $d\equiv1\bmod3$. At 2 the only surviving move is to 3 and the denominator must be prime to three. The last cancellation in either row therefore erases 3. By the [exact step laws](../../../../math-sprint-20261215/sync-erdos282-odd-greedy-notes/docs/THEORY_REPORT.md) the input 3-orders are respectively one and two there. Across a unit cancellation they cannot decrease, and across cancellation 3 a positive 3-order cannot decrease either. In the second row the initial cancellation 3 could raise the order; do not infer equality to two at the entrance.

## 2. Finite certificate for (1)

Use the [choice-residue transfer](../r63-redteam/choices.py) with the [full rejection driver](../r63-redteam/escape.py). The driver extends the prime list to all primes through 251, with moduli $128,243,125,49$ at $2,3,5,7$ and the prime elsewhere. It starts with all odd residues at 2, all multiples of three at 3 and unrestricted sets elsewhere. The state holds the previous height x, current height a, previous cancellation h, and the possible current denominator residues separately at each prime. Mixing different lifts can only **add** possibilities.

Try all $2\le y\le a+3$ coprime to a of opposite parity, and odd g coprime to a with $gy<2a$. With a predecessor require some odd r satisfying
$$ (ha-x)r^2\equiv h(gy-a)\bmod 2a . $$
This follows from $x r-b_{\rm old}=ha$, $hb=b_{\rm old}r$ and $ad=b+gy$ by oddness of r and d. At each prime p, with modulus m and $s=p^{v_p(g)}$, enumerate every choice d modulo ms, odd at 2. Require $b=ad-gy$ to be in the old residue set modulo m and locally coprime to a. Require $s\mid d^2$, with $ps\nmid d^2$ if $p\mid y$. Indeed $\gcd(gy,d^2)=g$ since $\gcd(a,gy)=1$ and the cancellation is $\gcd(gy,b^2)$. Retain $bd/s$ times the modular inverse of $g/s$ modulo m, locally coprime to y. These tests are well-defined on the enumerated choices. Empty sets kill a branch. Every actual trajectory is represented, including when 3 disappears.

At each of the 64 inputs on the +3 path, save that path's next state separately and explore all departures for up to 41 steps including departure. Flag every departure except a prefix of the row specified in (1), flagging also any subsequent mismatch within its three arrows. The flag stays in the deduplication key. At the horizon **no flagged state remains**. There were four unflagged projected states at each of the two displayed departures, none elsewhere. The procedure does not prune loops by a no-revisit assumption. [A second implementation](force.py) lifts b rather than d using [local.py](local.py); it separately proves the first 21 rises with fewer primes. Its reach is not used to certify 193. The [short probe](landing.py) alone does not prove (1).

## 3. The original two-prime obstruction

Assume additionally unbounded numerators. As in [G8 §4](../../../../math-sprint-20261215/sync-erdos282-odd-greedy-notes/docs/R2_GROWTH.md), take sufficiently large primes $a_n<P<Q$ and $P^h Q\mid b_n$ for $h\ge1$, and put $H=P^{h+1}$. Let z be the G8 short obstruction. Suppose
$$ 2H<z\le 5H/2 . $$
This includes all $Q\le(5/2)P^h$ under these hypotheses since $z\le PQ$. In particular it includes [R62's narrow sector](../../round62/r62-O/report.md). There, when $h=1$, with $y=Qv-e$ and $\delta v=mP+2e-1$, this endpoint is $z=PQ+y$ for $y\le0$, $z=PQ-2-2y$ otherwise.

The G8 forbidden crossing forces a first loss below z of one of the specified powers, at some input a with previous heights from n also below z. Losing Q costs at least $Q^2>PQ$, so $H\mid g<a<5H/2$ and oddness forces $g=H$. On the last stretch above $2H/3$ up to a, entry is at most $2H/3+3$ and every earlier internal step has cancellation below $2(5H/2)/(2H/3)<9$. Thus no prime disappears there. As in G8, the multiple of P near $3H/4$ congruent to 7 modulo 15 forces 3 into the denominator via two successive +3 crossings ([R49 §2](../../round49/r49-O/report.md)). The prime 3 survives the loss since $g=H$. The new numerator is below 5; 3 and 2 are impossible by reducedness and the required next step from 2. So it is 4 and
$$ \boxed{2H<a<z,\qquad g=H,\qquad B=(a/H)d^2-4d,\qquad 3\mid B.} $$
Here d is the actual odd loss choice and B the reduced denominator on landing. In particular the loss is followed by (1). No assertion of monotone approach to a has been used.

## 4. A residue obstruction on the input a

Put $c=a/H$ at primes outside H. Since $4\to7$ forces $B\equiv5\bmod8$, we get $c\equiv1\bmod8$. Also $3\nmid a$. For each prime p in the following table the forced prefix through 67 gives $B\equiv-3$ or $-4\bmod p$. The excluded values are for c, not a.

|p|forbidden c modulo p|
|---|---|
|5|4|
|7|2,5|
|13|3,8,12|
|17|6,8,11,15|
|19|5,7,8,10,17|
|31|2,3,6,8,15,17,20,21|

For the [table computation](reset.py), stop at the first input $Y\in\{4,7,\ldots,64\}$ divisible by p. There $b_Y=-3\bmod p$ is required for the next rise. Pull this set back to 4 by $b_{x+3}=b_x(b_x+x+3)/x$; every division before Y is by a unit. Test $c d^2-4d$ for membership over all d, or equivalently test whether $4+cB$ is a square (zero allowed; at $c=0$ use the linear equation). For fixed H the fraction of all integer residue classes retained by **just these tests**, the condition modulo eight and $3\nmid a$, is $460/30039$ by CRT. This is not a probability along an orbit, nor does a positive fraction of classes prove existence. No argument here excludes the remaining loss inputs, or covers unbounded rises or the bounded-numerator cycle question.
