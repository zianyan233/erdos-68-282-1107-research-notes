SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R108-O | Failed simultaneous stable-ball construction

**Direct goal.** A cyclic head word with a returning legal ball at each required prime would give an ordinary counterexample by the [R103 CRT argument](../../round103/r103-O/report.md). This attempt closes one complete head's odd part automatically, including arbitrarily large factors. It did not close all heads. Neither a prefix nor one active prime is a counterexample.

## Automatic return on one head

For a four-row word with fees one, try heads
$$X,\quad U,\quad V=2U-X,\quad W=mX-U$$
with m integral and $(X,U)=1$. Let $p^e\parallel X$ with p odd. At phase U prescribe $b/U=-1\bmod p^e$. This ball returns after four rows, irrespective of the size of p.

Indeed divide every head and denominator by U and put $t=X/U$. The four heads in order from this phase are $1,2-t,mt-1,t$. The input is $-1+O(t)$ (errors are in $t\mathbb Z_p$). Applying $b\mapsto b(b+A_{\rm next})/A$ three times gives successively
$$-1+t+O(t^2),\quad 1-(m+2)t/2+O(t^2),\quad -1+t+O(t^2).$$
The last row gives $b(b+1)/t=-1+O(t)$. All denominators along this calculation are p-units and the final division is legal. This includes $(S,S+C,S+2C,S+3C)$ rotated to $X=S+C$, with $m=2$. No such statement is implied at every other head.

[check.py](check.py) replays the p-adic divisions using integers modulo $p^{2e}$ (39,502 lifts, not claimed distinct), and compares two generators for eight-row signed walks. [build.py](build.py) tried a construction with the three other heads smooth over primes suggested by the first critical-hit equations, with a search cutoff and no success. These restrictions are not an exclusion theorem.

## How the search generalized the mechanism

Write one lap of reduced heads multiplied by the cumulative fees, so $A_n=G A_0$, $b_n$ is divided by G to restart, and G is the total fee. In this normalization all row maps have the fee-one form. The construction looks for a rational critical return at the formal divisor $A_0=0$, which would give the necessary p-adic ball at prime factors of a specialized $A_0$ away from the finitely many exceptional constants. At the divisor set $b_0=-A_1$, $\eta_i=b_i/b_{i+1}$, $t_i=-A_i/b_i$. Then
$$
 t_{i+1}=t_i+\eta_i,\quad \sum\eta_i=0,\quad\prod\eta_i=1/G,\quad
 A_i/A_1=t_i/\prod_{j<i}\eta_j .
$$
Use nonzero partial sums before the end and require $\eta_i=t_i$ at some interior row (the critical center). In affine coordinates $A_i=K_i U+\ell_i X$, $X=A_0,\ell_0=1$, the derivative $z_i$ of b with respect to X at the regular rows would have to satisfy
$$
 z_{i+1}=(1/\eta_i-1/t_i)z_i+(\ell_i/\eta_i-\ell_{i+1})/t_i .
$$
The critical row removes the unknown incoming derivative. The wrap imposes $\ell_n=G$ and $z_n=G(1/\eta_0-\ell_1)$ from the singular division. Thus one linear relation on the coefficients can be imposed before searching specializations.

The exploratory scripts [walk.py](walk.py), [excursion.py](excursion.py) and [sieve.py](sieve.py) tried signed excursions of length eight and rational excursions of length six with a single fee three. For each other linear head form they reduce modulo that form, where one of the critical-center trajectories must reach the next division at the required residue. This suggests small allowed prime lists from the resulting integer defects. The search then checks *actual* one-lap returns of critical-centered balls rather than accepting any residue list. These are sufficient-certificate searches only, not proofs of coverage.

With Python 3 and assertions enabled:
~~~
python3 -B check.py
python3 -B sieve.py 10000 1 8
python3 -B sieve.py 10000 0 8
python3 -B sieve.py 10000 1 6 4 36 0 3
python3 -B sieve.py 10000 0 6 4 36 0 3
~~~
The four trials generated 1,067, 26,082, 216 and 214 coefficient patterns. Only the second reached any complete integer lists (12, before testing actual odd-prime ball returns). None supplied all odd-prime balls. The construction fails before the remaining dyadic check. Further increases of these cutoffs alone would not address the gap.
