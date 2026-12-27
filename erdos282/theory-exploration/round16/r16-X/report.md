SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R16-X — An isolated match cannot keep buying the same class

**Paper claims, on the subpower branch of the original Square Greedy problem.** The first conclusion is rank-free. The second gives a necessary prime-distribution alternative at rank two, not rank-three independence.

Use a cleared fixed scale $D$, the true history $M_i=\mathrm{lcm}(D,n_0,\ldots,n_{i-1})$, residual $R_i$, $V_i=M_i^2R_i$ integral. On the strict suffix of a putative infinite rational orbit write $c_i=[V_i]=[R_i]$ for the rational square class. As in [R15-X §§1–2](../../round15/r15-X/report.md),
$$
 x_i=M_i/\sqrt{V_i},\quad n_i-1<x_i<n_i,\quad
 g_i=(M_i,n_i),\quad t_i=n_i/g_i,\quad s_i=M_i/g_i,\quad
 M_{i+1}=M_i t_i,\quad V_{i+1}=t_i^2V_i-s_i^2 .
$$
Assume $M_i=n_i^{1+o(1)}$, equivalently $V_i=n_i^{o(1)}$. We use the internal paper results of R14 and R15, not their conditional branches.

## 1. Match rigidity

**For every fixed width, in every sufficiently late window, if $c_j=c_{j+1}=A$, then there is at most one earlier occurrence of $A$ in that window.** If there is such an $h$, then $c_{h+1}=c_{j+2}\ne A$ and
$$
 u_j=u_h^{2q},\qquad u_{j+1}=u_h^{3q},\qquad
 u_i=(n_i+x_i)/(n_i-x_i)
$$
for an odd positive integer $q$ bounded in terms of the width. In particular, **at most one match per class** occurs within the window; consecutive equal pairs of the same class would give either a triple or two earlier occurrences. The look-ahead is on the actual infinite tail. This does not bound the gaps between occurrences from above.

### 1.1 Saturation of the history

Suppose violations occur arbitrarily late. Pass to a sequence of fixed-width windows, fixing positions and the pattern of equalities, not the fields. Use $L=\log n_0$ at the start of each window and denote subsequential limiting normalized logarithms by $|\cdot|$ (so $|m|=\lim\log m/L$ on positive integer sequences). Take all needed limits together. All compared log heights are of order $L$ by R15-X (1). Put $r_i=|M_i|$, $a_i=|s_i|=|t_i|$. Then $r_{i+1}=r_i+a_i$, $r_i/2\le a_i\le r_i$, $r_0=1$. All used classes are eventually nontrivial.

By [R14-X §3.1](../../round14/r14-X/report.md), only Row S can occur for a sufficiently late match on this infinite tail. Thus $u_j^3=u_{j+1}^2$, $a_j=r_j/2$, $a_{j+1}=3r_j/4$ and $j+1$ changes. By (13) of that report with $k=2,l=3$, or the common-order formula in R15-X applied to the underlying coprime powers,
$$
 |(s_j,s_{j+1})|=r_j/4 .
$$
Indeed (13) first gives this for $s_jt_j$ and $s_{j+1}$, and the directional exclusion R15-X (2) removes $t_j$.

Let $P=\prod_{h<j,c_h=A}t_h$ in the window. It divides $M_j$ **as a product**. Both $P$ and $t_j$ have subpower overlap with $s_{j+1}$ by R15-X (2). Now $E=\mathrm{lcm}(P,s_j)$ divides $M_j$, so $Et_j\mid M_{j+1}$, and
$$
 |E|+a_j+a_{j+1}-r_j/4\le r_{j+1}.
$$
Here $(Et_j,s_{j+1})$ costs at most $r_j/4$ in normalized logs. Consequently $|E|\le r_j/2=|s_j|$, or
$$
                  |P/(P,s_j)|=0.                                      \tag{1}
$$
Thus the *product* of all older purchases from the same class has to fit inside the current debit, up to subpower loss. Merely showing this for each purchase separately would not suffice.

### 1.2 Why two older purchases cannot fit

For any one $h$ in the product, $|(t_h,s_j)|=a_h>0$. The common-order argument R15-X §2 (before the parity step, with $X=u_h^2,Y=u_j$) gives $u_h=\gamma^k,u_j=\gamma^l$ with bounded coprime positive integers and $\gamma>1$ in the common quadratic field, conjugate $1/\gamma$. Take exponents fixed along a subsequence. At places where $u_h+1$ and $u_j-1$ are both small, their common order is bounded by $v(2)$ if $l$ is odd, by $u_h^l=u_j^k$. So $l$ is even and $k$ odd. The common positive order is then exactly that of $\gamma+1$: apply Bézout to $(-\gamma)^k,(-\gamma)^l$ at units. Its weighted sum divided by $L$ tends to $a_h/k$, since finite poles cost $o(L)$ and the two real logs average $\frac12\log\gamma+\log(1+1/\gamma)$. This equals $|(t_h,s_j)|$ by
$$
 (u_i+1)^2/u_i=4t_i^2 V_i/V_{i+1},\qquad
 (u_i-1)^2/u_i=4s_i^2/V_{i+1}.
$$
In these identities the positive finite orders of the two signs differ from those of $t_i,s_i$ by total weighted absolute error $o(L)$, including at poles, since $V_i,V_{i+1}$ are subpower. Thus $k=1$ and $l=2q$. The S relation gives $u_{j+1}=u_h^{3q}$ by positivity. An even power makes $(u_{j+1}+1)^2/u_{j+1}$ a rational square by taking a half-power and its conjugate. This contradicts the change. Hence $q$ is odd. For odd powers this expression preserves square class: $(v^m+1)/(v+1)$ divided by $v^{(m-1)/2}$ is invariant under inversion. This proves the asserted target equality. The size bound follows from $q=a_j/(2a_h)$ in the limits and fixed-width growth.

Suppose now there are two old indices $h,f$. Then $u_h^{q_h}=u_f^{q_f}$ with both exponents odd and bounded. After cancelling their gcd, Bézout gives $u_h=\beta^b,u_f=\beta^c$ with coprime odd $b,c$. As above, the common positive order of their plus signs is that of $\beta+1$; hence $|(t_h,t_f)|=a_h/b>0$.

At a common prime, the current minus sign cannot pay twice. More precisely at every finite place where $v(u_h+1)>0$,
$$
 v(u_j-1)=v(u_h+1)+v(2q_h)
$$
except possibly at bounded depth over primes dividing $2q_h$. For the needed upper bound one must handle even those exceptional places: a shallow input can acquire large order there. Let $m=v^+(u_h+1)$ and $n=v^+(u_f+1)$ with $v^+=\max(v,0)$. If $m>v(2q_h)$ the equality follows by binomial expansion at $-1$; otherwise $\min(m,n)\le v(2q_h)$. In either case
$$
 \max(0,m+n-v^+(u_j-1))\ge\min(m,n)-v(2q_h).
$$
Summing, using the same $o(L)$ order errors and $\log(2q_h)=O(1)$, shows
$|t_ht_f/(t_ht_f,s_j)|\ge |(t_h,t_f)|>0$, contradicting (1). This also covers high powers of a single repeatedly used prime. All arguments are by subsequence exclusion, so no uniform field or explicit onset is required.

## 2. Moving rank two: local split or signed split

**Every sufficiently late 19-residual window of rank at most two contains a consecutive distinct triple $A,B,C$ with $ABC=1$.** The classes are nontrivial, hence at most three choices. First, a hand bound of 56: by §1 at most three edges are matches. Deleting those edges from 55 leaves some run of at least 13 consecutive changes. In its first 14 residuals all three classes occur by R15-X, so there is a consecutive distinct triple.

For 19, enumerate [prefixes](words.py) on three letters. Reject a triple with one distinct letter (R13-X) or three (the target), a 14-block missing a letter (R15-X), a match with two earlier occurrences, or a match with one earlier occurrence and unequal successors (§1, check when both successors exist). This leaves, at lengths 1 through 19:
$$
 3,9,18,36,60,84,102,108,108,108,108,108,108,54,36,18,12,6,0 .
$$
Every test is necessary, and any genuine window would survive every prefix. The abstract length-18 survivor ABBCCAABABABABABAB is not asserted realizable.

At such a triple starting at $i$ let $F$ be the full part of $M_{i+1}$ on primes where **all** three classes are local squares. Then
$$
 F\cdot \prod_{p^e\parallel (t_i,s_{i+1}),\ p=2\ {\rm or}\ p\equiv3\ (4),\ -B,-C\text{ local squares}}p^e
                    \ \ge\ n_i^{1/4-o(1)} .                       \tag{2}
$$
Use [R14-F §2.3](../../round14/r14-closeout/revised_F.md): the compatible part of $(s_it_i,s_{i+1})$ has this lower bound. A retained prime on $s_i$ makes $BC,AC$ square and hence all three square. One on $t_i$ makes $BC,-C$ square, giving either full splitting or the signed alternative. The product condition is $(p=2\text{ or }p\equiv3\bmod4)$ **and** both signed tests. The dyadic exception is essential to the argument: $-1$ is nonsquare there too.

### 2.1 A stronger full-split price for a cycle

For a block $A,B,C,A$ of rank two (distinct $A,B,C$), take $F$ on $M_2$ in local numbering. Then
$$
                  F\ge n_0^{1/16-o(1)}.                              \tag{3}
$$
At any debit $s_i$ the part where $c_ic_{i+1}$ is not a local square has squared size dividing $4V_{i+1}$ by the one-step congruence in R14-F §2.3. Hence intersections of two debits with different unordered edges can only cost full-split mass plus $o(L)$: two distinct nonzero products span the rank-two space. For the three debits in this block the product divided by their lcm is at most $F^2\exp(o(L))$, by removing each bad part first and then counting at most two excess copies at a prime. Their lcm divides $M_2$. Thus
$$
 2|F|\ge a_0+a_1+a_2-r_2=a_2-1\ge 1/8.
$$
Unlike (2), no signed exception is allowed in (3).

### 2.2 A stronger full-split price for a repeated star

For $A B A C A B A C A B$ of rank two ($h=4$), take $F$ on $M_{h+4}$. Then $F\ge n_0^{1/14-o(1)}$. For $A B A C A B A C A B A C$ ($h=6$) the exponent improves to $25/56$. Put $f=|F|$ and for even $v$ put $H_v=\sum_{0\le u<v,\ u\text{ even}}a_u$. Distinct unordered edges have debit overlap at most $f$ by the same argument as in §2.1.

Set $i=h+2$. Since $s_{i-1},s_{i+1}$ have different edges, $a_{i+1}\le r_i+a_i-a_{i-1}+f$. Apply R15-X (5) to $i$ and $i+2$ (same source, different targets, overlap at most $f$). Since $a_{i+2}\ge r_{i+2}/2$,
$$
 2H_i+4a_i\le r_i+a_i+a_{i+1}+2f,\qquad
 2H_i\le r_{i-1}+3f .
$$
Thus $2H_h-r_h/2\le3f$, using $H_i=H_h+a_h$ and $a_h\ge r_h/2$. At the earlier pair of different leaf starts $h-3,h-1$, $a_{h-1}\le r_{h-1}-a_{h-3}+f$. Hence
$$
\begin{aligned}
2H_h-r_h/2
&=2H_{h-2}+3a_{h-2}/2-(r_{h-2}+a_{h-1})/2\\
&\ge 2H_{h-2}+a_{h-2}-r_{h-2}+a_{h-3}/2-f/2\\
&\ge 2H_{h-2}-r_{h-3}/2-f/2\\
&\ge 2H_{h-4}+r_{h-4}/4-f/2 .
\end{aligned}
$$
For $h=4$ the first two terms on the last line give $1/4$; for $h=6$ they give at least $1+(3/2)^2/4=25/16$. This proves both bounds. The exponents refer to **the first root**, not the much larger final root. This uses the LCM product charge rather than adding overlapping pairwise sieve bounds.

**Scope.** These are actual necessary conditions for the low-growth branch. They do not force a deficiency of fully split primes or rule out a sequence of three or more changing classes. They do not construct an infinite example. In particular rank two itself is not excluded.
