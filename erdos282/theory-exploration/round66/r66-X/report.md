SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R66-X | Exact terminating approximations with just two common returns, and their height cost

Take Q integral. Fix a start S in the [R63 ordinary sample](../../round63/r63-X/report.md) satisfying its conclusion through the cut at $Q^C$, with $S=t/(wnm)$. Keep any nonempty product D of selected primes. Write $S=P+U$ with P the sum of the actual prefix through that cut; $U>0$ since its order is $-2$ at each of these primes. Let $l\ge0$ be any integer.

There are infinitely many rational $S'=P+x^{-2}+y^{-2}$ satisfying all of the following simultaneously:

* $P<S'<S$, with the same greedy prefix followed by exactly x and y, then termination. The new roots can be made arbitrarily large.
* Each $p\mid D$ divides both roots exactly once, and $v_p(S'-S)\ge l$. In particular the reduced denominator $q'$ of $S'$ still has order one at every such p.
* One can require $\gcd(x,y)=D$, and that neither cofactor has any prime from the original prefix or the original denominator.

These are **different inputs**. In fact for *every* distinct $S'$ with the same prefix and $P<S'<S$, satisfying the indicated local precision (not necessarily two more terms), one has
$$
 q'>D^{l+2}/(qU),\qquad
 w'=\operatorname{den}(nmS')>D^{l+1}/(wnm U). \tag{1}
$$
Since the next root exceeds $Q^C$, we have $U<\lfloor Q^C\rfloor^{-2}\le Q^{-2}$; with $q\le Q$ even $C=1,l=0$ forces $q'>Q$. This directly distinguishes the fixed-height problem from unrestricted local consistency. There is no assertion that every possible continuation of the original input uses a common pair.

## Proof

At p let $c=p^2 U\bmod p$. By R63 it is the negative of a nonzero square, hence a nonsquare for $p\equiv3\bmod4$. The sets of squares (including zero) and c minus that set each have size $(p+1)/2$, so they meet. In the resulting $i^2+j^2=c$ neither term vanishes. Keep j fixed and lift i one digit at a time to solve $i^2+j^2=p^2U\bmod p^{l+2}$; the slope $2i$ is a unit. Prescribe
$$ x/D\equiv (i D/p)^{-1},\qquad y/D\equiv (j D/p)^{-1}\pmod{p^{l+2}} . $$
After multiplication by $p^2$ these give the desired congruence. Combine all primes by CRT. At the finitely many other forbidden primes prescribe cofactor 1. After choosing the first cofactor arbitrarily large, add its prime divisors to the forbidden set for the second. Choose $x>Q^C$, $2/x^2<U$, and $y>x^2$. Then $x^{-2}+y^{-2}<(x-1)^{-2}$ and the new two-step tail is greedy. All previous root inequalities persist because every new remainder is smaller than the old one but contains its own term and positive tail. Any $p\mid D$ has $v_p(S)=-1$, so the new start keeps that order.

For (1), $q q'(S-S')$ is a positive integer divisible by $D^{l+2}$. Also $ww'nm(S-S')$ is a positive integer divisible by $D^{l+1}$ since $D\mid n$. Both differences are strictly below U before scaling. This proves (1) without assumptions on other prime factors. Even for a larger input with the same prefix **and no additional roots through the cut**, the absolute difference is strictly below $\lfloor Q^C\rfloor^{-2}$, so $q'>D^{l+2}\lfloor Q^C\rfloor^2/q$ whenever the same precision holds. For the specific coprime construction every prime of either cofactor occurs in just one term, so $(xy/D^2)^2\mid q'$. That extra cost is not asserted for all tails.

## Sharpness for the unscaled norm

A separate construction hits the minimal positive integer norm residue of [R65](../../round65/r65-X/report.md) for $a=1$ with **five** common returns, uniformly for sufficiently large Q and all allowed D in the R64 range. Write $H_D$ for its least positive representative, $N=D H_D-1$. Then there are five integers $z_i$ coprime to D with $\sum z_i^2=N$.

Indeed [Jacobi's four-square identity](https://en.wikipedia.org/wiki/Jacobi%27s_four-square_theorem) gives $r_4(m)=8\sum_{d\mid m,4\nmid d}d$ for $m>0$, counting signs and order. It is at least $8m$ for odd m and at most $8m(1+\log m)$ in general. Vary the first coordinate up to $\sqrt{N/2}$ with parity making the remainder odd. There are $\gg N^{3/2}$ five-square representations. For a specified coordinate and $p\mid D$ at most $O((\sqrt N/p+1)N\log(2N))$ have that coordinate divisible by p (include $r_4(0)=1$). Their union is negligible because $\omega(D)\ll\log Q$, $\log N\ll\log Q$ and $N\ge D-1\ge P_0-1$ with $P_0=\exp((\log\log Q)^4)$. This proof is asymptotic: the [small tests](five.py) give exceptions at D=11,19.

Choose roots $x_i=D r_i$ with $r_i\equiv(n/D)/z_i\bmod D^2$, so the scaled sum including n gives exactly $D H_D\bmod D^2$. This gives $v_p(S'-S)\ge0$; to impose arbitrary l lift one unit inverse coordinate as above, retaining the initial two digits. Choose successive roots above the square of the previous one with $5/x_1^2<U$ and $x_1>Q^C$. For sufficiently large roots the four or fewer later terms together are below $4/x_i^4<(x_i-1)^{-2}-x_i^{-2}$. Thus the five-root construction is also greedy. The z are integer representatives of $n/x_i\bmod D^2$, not literal rational ratios. This proves that the natural $a=1$ cost **can be met at the least possible positive residue**, even with full prefix and arbitrary local precision. Height or other global data are indispensable to this test.
