SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R69-X | A matched class is new in a near-minimal window

Use the actual finite-block notation of [R68-X](../../round68/r68-X/report.md), in particular $V_i=M_i^2R_i$, $c_i=[V_i]$ modulo rational squares, $X_i=\log n_i$, $b_i=\log M_i/X_i-1$, $e_i=X_{i+1}/X_i-3/2+(\log2)/X_i$.
For any integer $k\ge1$ put $\tau=10^{-8}100^{-k}$. Suppose steps $0,\ldots,k+1$ are strict, with a next choice at $k+2$, $X_0\ge1/\tau$, and
$$
 b_0,\ldots,b_{k+2},\ e_0,\ldots,e_{k+1}\le\tau .
$$
Then
$$
 c_k=c_{k+1}\ \Longrightarrow\
 c_k\notin\{c_0,\ldots,c_{k-1}\},\qquad u_k^3=u_{k+1}^2
$$
where both conclusions are under the displayed match. In particular even **one** earlier appearance is forbidden. This has extra growth hypotheses compared with [R16](../../round16/r16-X/report.md), but no infinite lookahead, no subspace theorem and no fixed field. The power identity is a finite-window version of an existing rigidity phenomenon.

## Norm bounds

Write $Z=X_{k+1}$, $T=X_k$, $L=X_0$. As in R68 §2,
$$
 M_{i+1}=M_i t_i=n_i s_i,\quad V_{i+1}=t_i^2 V_i-s_i^2,\quad
 u_i=(t_i\sqrt{V_i}+s_i)^2/V_{i+1}.
$$
We have $\log V_i\le3\tau X_i$ through $k+2$, $|\log s_i-X_i/2|\le4\tau X_i$, $|\log t_i-X_i/2|\le5\tau X_i$, $|\log u_i-X_i|\le20\tau X_i$ through $k+1$, by the same direct estimates (only $1/X_i\le\tau$ is needed). The used lifts through $k+1$ are nonsquares. Ratios of successive X differ from $3/2$ by at most $\tau$.

For $i<j\le k+1$ of equal class conjugation in the common quadratic field inverts both u's. Put $d=j-i,\ l=3^d,\ m=2^d$. In the algebraic integers,
$$
 V_{i+1}^l V_{j+1}^m(u_i^l+u_j^m)
$$
is nonzero and divisible by $J=(t_i,s_j)$: use $t_i\mid V_{i+1}(u_i+1)$, $s_j\mid V_{j+1}(u_j-1)$ and odd l. The norm gives
$$
 \log J\le l\log V_{i+1}+m\log V_{j+1}+\log2+
 \tfrac12|l\log u_i-m\log u_j|\le E,
 \quad E=100(k+2)3^{k+1}\tau Z .
$$
Indeed $|l X_i-m X_j|\le 2d\,3^d\tau Z$ by telescoping the d ratios after normalizing each by $3/2$ (use $(1+2\tau/3)^d-1\le 2d\tau$), and $X_{k+2}<2Z$. Since $Z\le2^{k+1}L$, $E<10^{-4}L$.

For a matched pair take $G=(s_k,s_{k+1})$. The **difference** of cleared powers is divisible by G for any positive exponents since both signs are now +1 modulo their respective s after clearing. With powers 1,1 it is nonzero by the log gap. The norm estimate, using $|2-w-1/w|\le \exp(|\log w|)$ for positive w, gives
$$
 \log G\le \tfrac14 T+100\tau Z .
$$

## Filling the old history

Let $S=s_{k+1}/(s_{k+1},t_k)$. Then $S\mid M_k$ since $s_{k+1}\mid M_k t_k$. Thus $U=\mathrm{lcm}(s_k,S)\mid M_k$, with
$$
 \log U\ge T/2+Z/2-8\tau Z-E-\log G\ge T-2E .
$$
If $c_i=c_k$ at any earlier position, $t_i\mid M_k$ and $\log(t_i,U)\le2E$ by the two plus norms (parentheses denote gcd). Consequently
$$
 (1+\tau)T\ge\log M_k\ge T-4E+(.5-5\tau)L ,
$$
impossible since $\tau T\le E$. Also $\log G\ge \log s_k+\log S-\log M_k\ge T/4-2E$. If $u_k^3\ne u_{k+1}^2$, the minus norm at 3,2 gives $\log G\le E$ by the same near-resonance estimate as for J, impossible.

## Counting consequence

In an m-step block with $X_0\ge\max(10^{18},1/\tau)$ and deficit B as in R68 (2), let a fixed collection of q classes be given. The number of matched edges among $c_0,\dots,c_{m-1}$ using those classes is at most
$$
 k+1+4(k+3)B/\tau+q\left\lceil m/(k+1)\right\rceil .
$$
Exclude the first k starts and those whose window of k previous positions through the required next lift contains a bad b or e. The entrance $b_0$ costs at most one further start, and R68 (2) bounds the rest by the displayed union bound. Two remaining matches of the same class have starting indices separated by more than k. In particular along blocks with $B=o(m)$ and $X_0\to\infty$, matches using any fixed number of classes have zero density by taking fixed k arbitrarily large. This does not bound matches in an unrestricted growing alphabet, or show that the actual orbit has small B.
