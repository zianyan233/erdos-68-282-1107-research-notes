SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R80-O | Sparse ordinary seeds for arbitrary bounded turning returns

This result on the original fresh odd greedy iteration needs **neither a bound on global rises or cancellation nor retention of 3 or 5**. It counts ordinary initial integers, not paths in a residue graph. The key observation is a sign test for *every layer* of a many-step inverse equation.

Fix integers $W\ge1,\ K\ge2,\ H>5W$. Start at the reduced remainder $H/b$. Prescribe only the following behavior, not a particular pattern:

1. The next L successive returns to H have gaps at most K. All intermediate numerators lie in $[H-W,H+W]$.
2. Each return is a strict local extremum, i.e. its immediate predecessor and successor are both above H or both below H. Include the step after the last return and require its numerator in the band.

Let $N_H(B,L)$ count admissible b in an arbitrary real interval of length $B\ge1$. For $L=0$ require just a departure into the band. Write $\omega(H)$ for the number of distinct prime divisors of H. There is an explicit finite $C=C(W,K)$, independent of H and L, such that
$$
 N_H(B,L)\ \le\ 2W\left(C\,2^{(K-1)\omega(H)}\right)^L
                   (1+B/H^{L+1}).                                      \tag{1}
$$
In particular the number of b allowing this behavior indefinitely is at most
$$
 4W\,B^{\alpha(H)},\qquad
 \alpha(H)=\frac{\log C+(K-1)\omega(H)\log2}{\log H}
     =O_{W,K}(1/\log\log H).                                             \tag{2}
$$
This covers unrestricted mixtures of the six [60-cell words](cell.md) starting at $H=T+53$, with $W=14,K=8$. It also applies at a recurring minimum or maximum with bounded return times, without the other extremum returning. In the special case of rises at most 3 and return gaps at most K, one can take $W=3K$ between returns by looking forward from and backward to H. The estimate permits a nonempty sparse set.

## 1. A monic eliminant with no repeated root

Within the band every step has cancellation one by $3(H-W)>2(H+W)$ and odd cancellation. As usual from x to y with denominator v the next denominator u satisfies $xu=v(v+y)$. Adjacent heights differ by odd integers, so a return has at least two steps.

In one return write the successive offsets from H as $0,c_1,\ldots,c_j,0$ and the next offset r. Thus $1\le j<K$, the $c_i,r$ are nonzero of absolute value $\le W$, and $c_jr>0$. Put $c_{j+1}=0$. If the terminal denominator at H is Z, then
$$
 Z\equiv-r\pmod H .
$$
Start with $P(U)=U-Z$ and for $i=j,\ldots,1$ replace P, of current degree d, by
$$
 (H+c_i)^d P\left(\frac{U(U+H+c_{i+1})}{H+c_i}\right).                 \tag{3}
$$
The result $P_{H,Z}$ is monic of degree $2^j$ with coefficients integral polynomials in H and Z. The denominator immediately **after** departing H must be a root. This is an elimination, not division modulo a prime: it is necessary even at primes dividing intermediate heights.

Let $P_*=P_{0,-r}$. Its discriminant is nonzero. Indeed the specialized rational composition uses the maps
$$
 t\longmapsto t(t+c_{i+1})/c_i .
$$
A repeated root would give an input whose intermediate value equals $-c_{i+1}/2$ at some row by the chain rule. The value from there on is real, even if the first input was complex. At the last row its image is a real square divided by $c_j$, which cannot be $-r$ since $c_j r>0$. All leading scalings in (3) are nonzero at the specialization.

The sign condition is substantial. At relative offsets $1,2,-1,0$ followed by $+1$ the first input $-1$ is critical, and its successive images are $-1,1,-1$. The specialized eliminant really has a multiple root. This is a polynomial example, not a claim of a greedy trajectory.

## 2. Uniform bad-prime accounting

Put $D=2^{K-1}$ and let $\Delta$ be the product of the absolute discriminants of $P_*$ over the finite list of all allowed $(c_1,\ldots,c_j;r)$ above, without requiring actual realizability. Write $a_p=v_p(\Delta)$.

Fix $p^e\parallel H$ with $e>a_p$. Whenever $Z\equiv-r\bmod p^e$, coefficient specialization in (3) shows that the actual discriminant has p-order at most $a_p$. At **every** precision $p^\nu$ with $\nu\ge e$ the number of roots is at most
$$
 D\,p^{3a_p}.                                                            \tag{4}
$$
For $a_p=0$ this is the simple-root bound. Otherwise the resultant identity for P and $P'$ shows that at a root modulo $p^\nu$ the derivative has order $\le a_p$. Two roots equal modulo $p^{a_p+1}$ are equal modulo $p^{\nu-a_p}$: divide their difference of polynomial values by their input difference, and compare the secant with the derivative. Thus at most $p^{a_p}$ roots occur per class modulo $p^{a_p+1}$, enough for (4). This uses $\nu>a_p$, including when $\nu$ is small relative to $2a_p$.

Given the denominator u after leaving H modulo $p^\nu$, solve for the denominator v at H:
$$
 v(v+H+c_1)=H u,\qquad v\equiv-c_1\bmod p^e .
$$
If $p\mid c_1$ no reduced solution exists. Otherwise the derivative is nonzero modulo p, giving a unique lift modulo $p^{\nu+e}$ by successive linear congruences. Thus one complete inverse return gains e digits while branching by at most (4).

Start at the last return with its residue modulo $p^e$, and iterate through L returns to obtain at most $(D p^{3a_p})^L$ initial classes modulo $p^{(L+1)e}$. For a prime with $e\le a_p$ simply keep every class consistent with the **first** departure modulo $p^e$: there are at most $p^{eL}\le p^{a_p L}$. Hence even arbitrarily high powers of bad primes are covered, and no hypothesis that H has a large prime factor is needed.

## 3. Counting and variable widths

For one itinerary CRT gives at most $(D^{\omega(H)}\Delta^3)^L$ classes modulo $H^{L+1}$. At most $2W$ choices of the final departure and $\left(\sum_{j=1}^{K-1}(2W)^j\right)^L$ lists of intermediate offsets suffice; each other departure is determined. This proves (1) with
$$
 C=\Delta^3\sum_{j=1}^{K-1}(2W)^j .
$$
For $B>H$ take $L=\lceil\log B/\log H\rceil-1$, otherwise take zero. Then $L\le\log B/\log H$ and $B\le H^{L+1}$. This proves (2), using $H\ge\omega(H)!$ for the elementary estimate on $\omega(H)$.

In fact $\alpha(H)=o(1)$ still holds if $K\log(2W)=o(\log\log H)$, with the prefactor $4W$ retained. For degree $d=2^j$ the coefficient 1-norm of $P_*$ is $\le (W+1)^d$ by induction in (3). The Sylvester determinant is at most $d^d(W+1)^{d(2d-1)}$ by row norms. There are at most $2W\sum_{j=1}^{K-1}(2W)^j$ discriminants. Hence $\log C\le \exp(O(K\log(2W)))=(\log H)^{o(1)}$, while $K=o(\log\log H)$ handles the other term of the exponent.

[Finite audit](return_check.py) checks 680 signed turning patterns, the non-turn singularity, the six degree-128 cell eliminants and 588 direct identities including nonunit rows. The sign proof and estimate are uniform and do not rely on these samples.

**Boundary.** There is no claim that an infinite greedy orbit must have bounded gaps between its extremal returns. Even in that case a count growing as a small power of B does not give nonexistence. The explicit [finite seeds](lift.md) give a reason not to substitute impossibility for sparsity.
