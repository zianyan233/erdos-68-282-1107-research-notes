SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R87-O | Five virtual heads and nonuniform returns

Use a fresh reduced odd greedy segment without cancellations. Group consecutive rows as
$$
 X_i\longrightarrow Y_i=X_i-d_i\longrightarrow X_{i+1}=2Y_i-v_i=2X_i-D_i,\qquad
 D_i=2d_i+v_i>0 .
$$
Here X is odd and Y even. The odd $v_i$ are positive; the odd $d_i$ may have either sign. The word is the sequence of **pairs** $(d_i,v_i)$, not the digits of the input. Write $A=X_0$.

**Results.**

1. If a finite segment has word $W^R$ (R copies of a nonempty finite block), set $E=\max_i\max(D_i,v_i)$. Then
$$
          R\ge A+16E+2\quad\Longrightarrow\quad X_{|W|}=A .
$$
The cutoff does not depend on the period length. This concerns the numerator; it is not a return of the denominator.
2. Suppose the one-sided infinite word is recurrent: every finite prefix returns arbitrarily late. Uniform bounds on the gaps are **not** assumed. If there is at least one return history (automatic for bounded coefficients), the word determines at most one ordinary starting numerator A even for an unbounded alphabet. In every preceding history obtained as a limit at returns, the affine inverse heads must all be positive integers. With bounded coefficients and unbounded heads, the real center $\sum_{i\ge0}D_i/2^{i+1}$ must be irrational. No preceding history can contain arbitrarily late-prefix matches arbitrarily far to the left, in the precise sense of §4.
3. For **every stationary law on coefficient words** on this countable alphabet, almost surely any infinite realization has each X returning to its exact value infinitely often. No moment bound is imposed. Thus words permitting $X_i\to\infty$ have probability zero under every such law, and for a bounded alphabet the same holds for unbounded heads. This is not a statement that the coefficient process from any distribution on ordinary greedy starts is stationary.

The key is a finite contradiction. In particular the first two results do not average over starts or over words.

## 1. A five-head certificate

Specify an auxiliary preceding word Q of L pairs indexed from $-L$ to $-1$. These are not assumed to be genuine past steps. Invert the affine equations over the dyadic rationals from A. Thus for $1\le m\le L$,
$$
 h_m=2^m X_{-m}=A+\sum_{j=1}^m 2^{j-1}D_{-j},\qquad
 Y_{-m}=(X_{-m+1}+v_{-m})/2 .
$$
All these numbers are positive by the hypothesis on D. Let $E_Q=\max_{-L\le i<0}\max(D_i,v_i)$ and $r=v_2(h_L)$. Suppose
$$
                             r\le L-5.                                \tag{1}
$$
Use subscripts q on coefficients below to mean position $-r-q$ in Q (write $\bar d_q=d_{-r-q},\ \bar v_q=v_{-r-q}$). The five numbers
$$
                x_4,\ y_4,\ x_3,\ y_3,\ x_2,\qquad
      x_q=2^q X_{-r-q},\quad y_q=2^q Y_{-r-q}
$$
are positive odd integers. Indeed $h_m=h_L\bmod2^m$, and $y_q=x_q-2^q\bar d_q$. Also
$$
     y_q-x_{q-1}=2^{q-1}\bar v_q,\qquad
     x_q,y_q\le 16E_Q+\lfloor A/2^r\rfloor .                           \tag{2}
$$
The bound follows by backward averaging: $X_{-m},Y_{-m}\le E_Q+2^{-m} A$.

Here are **sufficient matching conditions** for a contradiction. For each odd prime p dividing one of the first four numbers, require some positive cut $n\ge L$ immediately preceded by Q in the actual segment and with $X_n=A\bmod p$. Separately, for each of the moduli $\bar v_5,\bar v_3$, require such a cut matching modulo this modulus, with $n=0\bmod4$. The different matches need not be simultaneous. The prime tests refer to four integers, each of which can have many prime factors.

At an interior head a with neighbors b,c in the actual segment, $-bc$ is a unit square at every odd prime of a. This is the exact two-digit condition of [R82-O §1](../../round82/r82-O/report.md). For a matched prime the affine inverses are well defined modulo p, so the condition transfers to the corresponding virtual head. The following pairs of labels at the first four odd parts have product a unit square at every prime of the corresponding odd part:
$$
\begin{array}{c|cc}
 x_4 & \bar v_5&2\bar d_4\\
 y_4 & 2\bar d_4&2\bar v_4\\
 x_3 & 2\bar v_4&\bar d_3\\
 y_3 & \bar d_3&\bar v_3 .
\end{array}
$$
At a vanishing X the relevant product is $-4Y_{\rm prev}Y$; at a vanishing Y it is $-4XX_{\rm next}$ or $-XX_{\rm next}$. Consequently the two Jacobi symbols at each row of the table agree. Along a shared label, (2) and $x_q-y_q=2^q\bar d_q$ give the same symbol at the next odd part. Indeed a signed odd numerator t needs only a denominator modulo $4|t|$, and $2t$ needs at most $8|t|$. The last step from $y_3$ to $x_2$ uses only $4\bar v_3$. Hence
$$
                    (\bar v_5/x_4)=(\bar v_3/x_2)=\pm1.               \tag{3}
$$

On actual interior odd cuts let $S_i=(v_{i-1}/X_i)$. By [R84-O §1](../../round84/r84-O/report.md),
$$
             X_{i+1}=-X_i\bmod4,\qquad S_{i+2}=-S_i .
$$
Use the last two matches at cuts $n,n'$ respectively. Then the positive odd-head cut indices $i=n-r-4,\ i'=n'-r-2$ are two apart modulo four. Their X residues are equal modulo four, their signs S are opposite, and their preceding v's $\bar v_5,\bar v_3$ are equal modulo four since $v_{k-1}=-X_k\bmod4$. However $x_4=16 X_i\bmod\bar v_5$ and $x_2=4 X_{i'}\bmod\bar v_3$. These factors are squares; also $x_4=x_2\bmod4$ by (2). Reciprocity therefore gives the *same* ratio between the corresponding virtual and actual signs at both positions, contradicting (3). This proves the certificate.

## 2. Powers of a block

For a word $W^R$ of block length l, use as auxiliary history the periodic repetition of W to the left. Its real periodic center at phase zero is
$$
                   C=\frac{\sum_{j=0}^{l-1} 2^{l-1-j}D_j}{2^l-1}>0 .
$$
The center at every phase is a positive rational with odd denominator. If $A=C$, return already holds. Otherwise put $r=v_2(A-C)\ge0$. The virtual heads satisfy
$$
                   h_m=2^m C_{-m}+A-C .
$$
Thus any $L\ge r+5$ gives exactly the r of §1, with $E_Q=E$. Here Q can be arbitrarily long even compared to the available segment: we need to transport only the indicated five positions and their adjacent labels.

For any modulus p in the first test, the return after l pairs at each phase is a permutation modulo p. The virtual cut at that phase repeats in both directions with period at most p in **blocks**. Therefore one can match that cut at a positive index in $[1,lp]$, with adjacent labels available in the given segment. This argument matches the virtual position directly, without traversing the whole auxiliary history. For the sign comparisons modulo each $\bar v$ use a period at most $4\bar v$ blocks, by multiplying a residue period by four to preserve the index modulo four. The two positive indices then differ by two modulo four as required. The argument of §1 is unchanged. Since $p\le A+16E$ by (2) and $4\bar v\le4E$, the stated R suffices for every match. This proves result 1. The sharper cutoff $16E+\lfloor A/2^r\rfloor+2$ works in the nonreturn case as well.

## 3. Repeated prefixes, without syndetic returns

For any finite Q as in §1, consider positive cuts $n_1<\cdots<n_s$, all at least L, all preceded by Q. For each j require that the block starting at $n_j$ matches the initial word for at least $\sum_{i<j}n_i$ pairs. These are finite tests. Put $B=A+16E_Q$. Then
$$
               s\ge 4 B^2\quad\Longrightarrow\quad 2^{L-4}\mid h_L
                    \quad (L\ge5).                                    \tag{4}
$$

Indeed for each odd modulus $M\le B$ the updates on the starting residue are affine permutations modulo M. Track the length modulo four as well. Let $g_j$ denote the group element for the prefix through the cut $n_j$, acting on residues by the affine map and on the phase by adding $n_j$ modulo four. For any contiguous sublist from k through j, the product $g_k\circ\cdots\circ g_j$ is the element for the actual prefix of length $n_k+\cdots+n_j$, and the latter cut is preceded by Q. This follows inductively by reading first to $n_j$ and then using the indicated match of the initial word. The group has size at most $4M^2$. Two of the s+1 partial products, including the identity, coincide; the intervening product is the identity. Thus some actual cut preceded by Q matches the initial residue and phase for this M. Apply this separately to every modulus required by §1. If (4) failed, (1) would hold, contradicting the certificate.

Call a two-sided extension a **return history** if on every prescribed finite window around the origin it agrees with the word at arbitrarily late positive cuts. With a finite alphabet, recurrence of every prefix guarantees at least one such history by diagonal extraction. For an unbounded alphabet the existence of a history is an additional qualification; it is automatic almost surely under a stationary law, as below. For any return history, every one of its preceding words Q supplies arbitrarily many nested cuts as in (4). It follows that
$$
                  A=-\sum_{j\ge1}2^{j-1}D_{-j}\quad\text{in }\mathbb Z_2.  \tag{5}
$$
In particular $2^m\mid h_m$ for every m. The extension has positive integer X's, all odd by their incoming recurrence, and positive even Y's. The right side of (5) depends on the history only. Therefore if the word admits a history there can be at most one ordinary A for an infinite greedy realization, and all histories give the same A. No ordinary negative-time denominators are inferred.

## 4. The escape word has an isolated prefix on its left

Assume bounded coefficients and unbounded heads. The real centers
$$
                 C_i=\sum_{j\ge0} D_{i+j}/2^{j+1}
$$
are in $[1,E]$ on the entire extension, and
$$
                 X_i=C_i+2^i\Delta,\qquad \Delta=A-C_0>0.
$$
Every fixed negative $C_{-m}$ is a limit of actual forward centers $C_{n-m}$ at return cuts n: the finite future determines C within a geometric error. If $C_0$ were rational, all forward centers would lie in a finite set by the recurrence $C_{i+1}=2C_i-D_i$ and the uniform bound. Thus so would the negative centers. But $X_{-m}$ is an integer and $X_{-m}-C_{-m}=2^{-m}\Delta$ is positive and tends to zero. This contradicts finiteness. Hence $C_0$ is irrational.

Put $\rho=\operatorname{dist}(C_0,\mathbb Z)>0$. Choose $l,m_0$ with $E2^{-l}<\rho/2$ and $\Delta 2^{-m_0}<\rho/2$. In **every** return history the length-l initial block is missing at every position $-m$ with $m\ge m_0$: a match would put $C_{-m}$ within $\rho/2$ of $C_0$ and also within $\rho/2$ of an integer. Equivalently, for every fixed $K\ge m_0$, all sufficiently accurate late prefix returns have no occurrence of the length-l prefix between $m_0$ and K pairs before them. Otherwise a diagonal subsequence would yield a forbidden return history. This is an asymmetric constraint on a recurrent word, not a uniform bound on the forward gaps. In particular even a single history with the initial prefixes recurring arbitrarily far to the left is impossible.

## 5. Stationary laws and a mixed-slope extension

Let the coefficient word have any stationary law. Use its two-sided stationary extension, obtained by assigning each finite interval the corresponding stationary block distribution. Each finite block at the origin recurs almost surely in the future: the set of visits to a fixed cylinder having no further return has disjoint iterates and hence measure zero, and there are countably many cylinders. Thus almost surely the realized past is a return history. The same reasoning applies to every shift.

For the displayed all-zero-slope-bit regime, (5) identifies A with a measurable dyadic function of the two-sided word. Apply the same recurrence argument to the countably many measurable sets where this function equals a given positive ordinary integer. The dyadic function evolves by the head recursion itself. Thus almost surely any realization has infinitely many exact returns to its initial X and likewise to every subsequent X. This conclusion needs no boundedness or integrability. For bounded coefficients, unbounded heads would mean $\Delta>0$ and hence $X_i\to\infty$, impossible. For an unbounded alphabet, excursions with returns are not excluded.

**Mixed version.** Allow instead $Y_i=2^{e_i}X_i-d_i$ with $e_i\in\{0,1\}$ and $D_i>0$ as before, over any countable alphabet. Under any stationary law on these triples, almost surely either the exact X returns above hold or the angular and bit restrictions of [R86-O §§3–4](../../round86/r86-O/report.md) hold on the actual interior cuts: in particular no three consecutive e's vanish and at most $N/2+O(1)$ vanish in each N pairs. In the all-doubling case the second alternative requires $v_{i+2}=v_i+4\bmod8$. We assert here only the local angular and bit restrictions, not the long-block position conclusion of R86-O §4 for a nonuniform alphabet.

To verify this, use the individual rows and F of R86-O. The dyadic series $Z_j$ there converges without a size bound since each pair has a doubling and the coefficients are integers. If $A=Z_0$ apply the preceding measurable-set argument. Otherwise the normalization by $r=v_2(A-Z_0)$ produces positive odd integers $B_j$ for all sufficiently negative j, with common residue H modulo eight. Positivity follows from backward averaging with $D_i,v_i>0$. For every fixed odd modulus M, extend the shift by the finite state $(a_{2i}\bmod M,F_{2i}\bmod2)$ with uniform fiber law. Its updates are permutations, so the joint law is invariant. Apply cylinder recurrence in both directions in this invertible extension. Outside a single null set this holds for **every** initial fiber state, since the fiber is finite with all point masses positive, and for all odd M and all positions by countability. This supplies every modular match used in R86-O §3. Its sign argument and density count apply unchanged. No real growth rate is inferred from F without a real-center hypothesis.

## 6. Checks and limits

[audit.py](audit.py) checks the five odd parts, the mutually exclusive local-sign and matching requirements, and the nested-cut calculation. It also checks the actual start $51/18796450763029845571124993$ by rational greedy subtraction. The eight unit-fee rows have heads
$$
            51,94,57,68,63,106,81,92,111,
$$
giving two copies of $W=((-43,131),(-11,73))$ with a different starting head on the second copy. A third copy would require $111,154,177$; the middle head is divisible by 11 but $-111\cdot177$ is a nonsquare there. [search.py](search.py) constructs the start by the R83-O inverse routine. This example concerns the need for some repetition length, not sharpness of the cutoff in §2.

An arbitrary infinite trajectory need not have a recurrent coefficient prefix or come from a stationary distribution on coefficients. The power test does not control sparse repetitions as its starting A grows. No unrestricted termination theorem follows.

