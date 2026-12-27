SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R85-O | A reverse Jacobi sign at negative time

**Theorem (paper).** Consider an unbounded fresh odd greedy tail without cancellations. At consecutive odd, even and odd heads write
$$
 X_i\longrightarrow Y_i\longrightarrow X_{i+1},\qquad
 Y_i=2^{e_i}X_i-d_i,\qquad X_{i+1}=2Y_i-v_i.
$$
Suppose $(e_i,d_i,v_i)$ is periodic, with $e_i\in\{0,1\}$ and positive integer deficits. There are no bounds on their sizes, the period, or any prime support.

1. The indices with $e_i=0$ have density at most $1/2$, and there cannot be three consecutive such indices. In particular the entire alternating regime $X_i\to X_i-d_i\to2(X_i-d_i)-v_i$ with arbitrary positive periodic drops and deficits is **impossible**. Growth in any regime under the hypotheses must have exponential rate at least $2^{3/4}$ per row.
2. If every $e_i=1$, so both individual row deficits from twice the old head are periodic, the sequence $v_i\bmod8$ cycles through all four odd classes in four pairs, in particular $v_{i+2}=v_i+4\bmod8$. Every deficit period in **rows** is a multiple of eight. Among the even heads at least half have exact 2-order one, and **none has exact 2-order three**. Those with exact order two have a common odd part modulo four. Further restrictions at a distinguished phase are in §4.

The obstruction uses the original single-integer equations. It neither assumes an open set of initial denominators nor rules out all unbounded or bounded trajectories.

## 1. Positive and negative clocks

Index individual rows by j starting at an odd head, $a_{2i}=X_i,\ a_{2i+1}=Y_i$. Define
$$
  a_{j+1}=2^{k_j}a_j-\delta_j,\quad
  (k_{2i},\delta_{2i})=(e_i,d_i),\quad
  (k_{2i+1},\delta_{2i+1})=(1,v_i).
$$
Extend these periodic coefficients to all integers. Write $F_0=0,\ F_{j+1}=F_j+k_j$. There is a unique periodic rational solution $C_j$ of this affine recursion. Indeed a full period is $x\mapsto 2^b x-c$ with $b>0,c>0$, so its fixed point $c/(2^b-1)$ is positive with odd denominator at every phase. Therefore on extending the actual heads backwards as positive rationals one has
$$
 a_j=C_j+2^{F_j}\Delta,\qquad \Delta=a_0-C_0>0.
$$
A zero difference gives boundedness and a negative one eventual negativity. Put $r=v_2(\Delta)$ and $H=2^{-r}\Delta$, an odd rational unit at two. Congruences of such rationals use odd denominator inverses.

At each ordinary row the digit equation in [R82-O, §1](../../round82/r82-O/report.md) gives $-a_{j-1}a_{j+1}$ a unit square modulo all odd primes of $a_j$. At an even head it also gives $-X_i X_{i+1}=1\bmod\gcd(8,2Y_i)$. The forward signs
$$
 S_i=(v_{i-1}/X_i)=(2Y_{i-1}/X_i)=(-Y_i/2\,/\,X_i)
$$
are Jacobi symbols (the last numerator is the integer $-Y_i/2$). As in [R84-O, §1](../../round84/r84-O/report.md),
$$
 X_{i+1}=-X_i\bmod4,\qquad
 S_{i+1}=(-1/X_i)S_i,\qquad S_{i+2}=-S_i .                         \tag{1}
$$
These signs are taken at interior positive indices. In particular the forward sign cannot be constant two pairs apart.

For the reverse calculation put
$$
 s_j=(F_j+1-r)\bmod2\in\{0,1\},\qquad w_j=2^{s_j}\delta_j.
$$
At each odd prime dividing the head $a_j$, the product
$$
 w_{j-1}w_j\equiv-2^{s_{j-1}+s_j+k_{j-1}}a_{j-1}a_{j+1}
$$
is a unit square because the exponent is even. This local condition holds as well at **negative** j, on every odd prime dividing the numerator of $a_j$. To see this, reduce the affine maps modulo that prime. They are permutations since their slopes are powers of two. Returning to the same phase after a full period is again a permutation of a finite set, so the negative local triple recurs arbitrarily late modulo that prime. The same argument works over every fixed odd modulus. No negative-time greedy trajectory is assumed.

At all sufficiently negative indices the numbers
$$
       B_j=2^{-F_j-r}a_j=H+2^{-F_j-r}C_j
$$
are positive odd **integers** congruent to H modulo eight. Indeed clearing the backwards affine divisions by $2^{-F_j}$ gives an integer and the displayed sum shows that its exact 2-order is r for these indices. The extended local tests imply
$$
       (w_{j-1}/B_j)=(w_j/B_j).
$$
But $B_j-B_{j+1}=2^{-F_{j+1}-r}\delta_j$, divisible by $8w_j$ for sufficiently negative j. Reciprocity thus gives $(w_j/B_j)=(w_j/B_{j+1})$. It follows that there is a **single constant sign J** with
$$
                (w_{j-1}/B_j)=(w_j/B_j)=J
                \quad (j\text{ sufficiently negative}).            \tag{2}
$$
The two directions are different: the positive signs rotate every four pairs, whereas clearing the backwards powers of two locks all the negative signs together.

## 2. Comparing the clocks

For an odd z write $\epsilon(z)=(z-1)/2\bmod2$ and $\lambda(z)=(2/z)$ (the latter depends only on the unit class modulo eight). Fix positive $j=2i$ and $v=v_{i-1}$. Let $t_i=(F_j-r)\bmod2$. Choose an arbitrarily negative index l in the same phase with $a_l=a_j\bmod v$ and $F_l=F_j\bmod2$. Such choices exist by the permutation argument, doubling the period if needed for the parity. Here $s_{l-1}=t_i$, so (2) is $J=\lambda(H)^{t_i}(v/B_l)$. Also
$$
        (B_l/v)=\lambda(v)^{t_i}(X_i/v).
$$
Since $v=-X_i\bmod4$, reciprocity yields the exact rule
$$
 S_i=J\,(\lambda(H)\lambda(v))^{t_i}
              (-1)^{\epsilon(v)\epsilon(H)}.                         \tag{3}
$$
The case $v=1$ uses the Jacobi symbol with denominator one.

If $t_i=0$, the right side depends only on $X_i\bmod4$. Thus among the even i only one residue class modulo four can have zero bits, and the same is true of the odd i by (1). These two possible classes are neighbors on the four-cycle. Two adjacent classes are therefore forced to have bit one. From the second forced one to the second forced one four positions later the bits can change at most twice (only the two intermediate free positions can differ from one). Yet
$$
            t_{i+1}-t_i=1+e_i\bmod2.
$$
This proves the density bound. Three consecutive changes would give either 0101 or 1010, forbidden by (1),(3). At least three of every four individual rows on average have slope two. Since $a_j=C_j+2^{F_j}\Delta$, this proves the growth assertion, meaning $\lim a_j^{1/j}\ge2^{3/4}$.

## 3. When both slopes are two

Now $F_j=j$. Even r would give all bits zero, hence r is odd. Put $\eta=\epsilon(H)$, $T=J\lambda(H)$ and $m_i=Y_i/2$. Equation (3) becomes
$$
 S_i=T\,\lambda(v_{i-1})(-1)^{\eta\epsilon(v_{i-1})}.
 \tag{4}
$$
The class $v_{i-1}\bmod4$ is determined by $X_i\bmod4$, while (1) and (4) force $\lambda(v_{i+1})=-\lambda(v_{i-1})$. Thus the four residue and period claims follow (row deficits alternate parity).

If $m_i$ is even, $v_i=X_i\bmod8$ by the turn condition at the even head. Also $v_{i-1}=4m_{i-1}-X_i$. Substituting these into (4) and using (1) gives
$$
             m_{i-1}=\epsilon(X_i)+\eta\bmod2.                         \tag{5}
$$
In particular, for every i with $\epsilon(X_i)+\eta=1\bmod2$, at least one of $m_{i-1},m_i$ is odd. These are disjoint pairs covering the tail up to an endpoint, proving the half-density claim.

For $m_i$ even use the additional odd number $u=X_i-m_i$. In the reverse calculation $s_{2i}=0$ and $w_{2i}=2u$, so the same comparison with $(w_l/B_l)$ in place of $(w_{l-1}/B_l)$ gives
$$
 S_i=(u/X_i)=T\lambda(u)(-1)^{\epsilon(u)(\epsilon(X_i)+\eta)} .
$$
Combining this identity with (1),(4) at $i+1$ and $v_i=X_i\bmod8$ yields
$$
 \lambda(uX_i)=(-1)^{(\epsilon(X_i)+\eta)(\epsilon(u)+\epsilon(X_i))}.
 \tag{6}
$$
When $m_i=4\bmod8$ the left side is negative and the right side positive, impossible. When $m_i=2\bmod4$, $uX_i=1-2X_i(m_i/2)\bmod8$, so the left side is $(-1)^{\epsilon(X_i)+\epsilon(m_i/2)}$ and the right side $(-1)^{\epsilon(X_i)+\eta}$. Thus $m_i/2=H\bmod4$, as asserted.

## 4. A gate at the dyadic crossing

Continue to assume both slopes are two. Among the periodic phases, distinguish the two odd-head positions with individual row indices
$$
                 j=-r-1,\qquad j=-r+1.
$$
For each of these two phases let $X=C_j,\ m=C_{j+1}/2,\ u=X-m,\ v=4m-C_{j+2},\ v_-=\delta_{j-1}$. The quantities X and m here are **centers**, not necessarily integers, but are integral at two with X odd. Indeed they agree modulo every fixed power of two with the corresponding heads or half-heads arbitrarily late in the positive tail. The deficits $u=d_{j/2}/2,v,v_-$ are ordinary positive integers. Then
$$
                 \boxed{\ m=2H\bmod8\quad\text{or}\quad u=2H\bmod8\ } . \tag{7}
$$
These alternatives are exclusive since $m+u$ is odd.

At j use $D=v_-u$ and at $j+1$ use $D=uv$. Each D is a unit square at every odd prime of the corresponding virtual head by §1 (the product of the two w's differs by a square). In particular its Jacobi symbol against the odd part of the head is +1. Odd parts of positive dyadic rationals are obtained by dividing by the exact power of two and are ordinary positive odd integers.

Write $D=2^h D'$ with $D'$ odd. For $j=-r-1$ compare the virtual head with an arbitrarily negative head of the same phase, matching modulo $D'$ by the permutation argument. At j the odd part is $2X+H$ and at the comparison position it has residue H modulo eight. Their ratio modulo $D'$ is a square because the removed two-orders differ by an even period multiple. For $j=-r+1$ instead compare with an arbitrarily late positive head of the same phase matching modulo $D'$. The odd parts have residues $X+2H$ and X, and both removed two-orders are zero. If m is odd, exactly the same comparisons at $j+1$ work with m in place of X: the near odd parts are $2m+H$ and $m+2H$, with removed orders zero and one respectively, as required.

In each comparison with residues $A+2B$ versus A, where A and B are odd, reciprocity therefore gives
$$
            \epsilon(D')=h(1+\epsilon(A)+\epsilon(B))\bmod2 .        \tag{8}
$$
Indeed the two Jacobi symbols of D are +1, the odd-part symbols in the reciprocal direction agree, the two denominator epsilons differ, and the ratio of the two lambda signs is $(-1)^{1+\epsilon(A)+\epsilon(B)}$.

If m is even, u is odd. Equation (8) at j gives $\epsilon(v_-u)=0$. Since $v_-=-X\bmod4$ and $u=X-m$, this requires $m=2\bmod4$, hence $m=2H\bmod8$ by §3. If m is odd, write $u=2^h U$ with U odd and $h\ge1$. Equations (8) at the two consecutive rows give
$$
 \epsilon(v_- U)=h(1+\epsilon(X)+\epsilon(H)),\qquad
 \epsilon(v U)=h(1+\epsilon(m)+\epsilon(H))\pmod2.
$$
Subtracting and using $v=X\bmod4$ gives $1=h(\epsilon(X)+\epsilon(m))\bmod2$, forcing $h=1$ since $X-m=2^hU$. Substitution in the first equality gives $U=H\bmod4$, completing (7). This extra gate is **not** asserted at other phases.

## 5. Checks and limits

[audit.py](audit.py) checks the reciprocity comparisons and the residue implications, including (7), by direct tables. It also checks a formal surviving residue pattern. Take $u_i=2$ and $v_i=(7,25,11,5)$ repeated. The four odd-head centers are $(1577,2483,1517,1223)/255$. Starting at 247 gives $r=5,\ H=1919/255=1\bmod8$. All m are odd; $u_i=2H\bmod8$ always. The **predicted** signs from (4) with $T=-1$ coincide with $\lambda(X_i)$ and rotate as in (1). This claims no actual Jacobi equality for the virtual forward integers. Every finite positive length admits the formal dyadic digit equations alone: from odd b, take $n=(b+2m)/X$ at two, then $t=bn=-X\bmod4$ and $n'=(t+X_{\rm next})/(2m)$ is an odd 2-adic integer because $X_{\rm next}=-X\bmod4$ and m is odd.

The pattern fails the odd-prime condition: the return at the first phase is $X\mapsto256X-1577$, a nontrivial translation modulo three. Thus during the phase $v=25$ some m vanishes modulo three, where $uv=50$ is a nonsquare. Hence this is a limitation of the dyadic and sign *residue* rules, not an infinite trajectory. No step excludes all periodic deficits at both slopes two, let alone general nonperiodic or nonunit-fee tails.

