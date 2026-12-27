SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Joint congruences across the first sparse cell

This is a paper extension of the [R38 progression lemma](../../round38/r38-X/lifting.md), using its notation and proofs of the derivative and translation estimates. We need congruences of the actual integer roots, not just the real offsets. Throughout, $Q\to\infty$, $L=\log\log Q$, $\eta=\exp(-\log Q/\sqrt L)$, and $D$ is an integer with
$$1\le D\le \exp(B\log Q/L)$$
for a fixed B. All iteration counts here are fixed.

## 1. Local extension

Assume R38 part I (1) for X on N points: $A>b>0$, $A/b$ nonintegral, $N=Q^{b+o(1)}$ and $|X^{(i)}|=Q^{A-ib+o(1)}$ uniformly for each fixed i. Use the actual recurrence $m=\lceil X\rceil$, $\theta=m-X$, next phase $(X^{-2}-m^{-2})^{-1/2}$ at $\theta>0$. Pad absent roots by zero. For every fixed k and any set of residue vectors $\mathcal B\subseteq(\mathbb Z/D)^k$, their first k roots have proportion
$$ |\mathcal B|/D^k+O_{A,b,k,B}(D^k\eta). \tag{1}$$
Termination by these k steps costs $O(\eta)$ by R38's offset lemma. In fact for a single specified vector we prove the **upper bound** $D^{-k}+O(\eta)$; sum over a set and its complement for (1).

For $k=1$, R38 §2 applied to $X/D$ gives power-small arc discrepancy since $D=Q^{o(1)}$. A ceiling with residue r is exactly the arc $((r-1)/D,r/D]$ modulo one, with the obvious interpretation for $D=1$. For the induction step, use $d=\lfloor A/b\rfloor$, $\alpha_i=X^{(i)}/i!$. Use the derivative and mean-square bounds of R38 §2 **for $X/D$**; they apply uniformly for our varying D since the derivative exponents do not change. Take $\mu,\lambda,H_0,R$ as in R38 (3)–(4) and write $\ell=\lfloor R\eta^2\rfloor$ for the progression length.

Mark $(a,h)$ by requiring each $h^i\alpha_i(a)$ near a multiple of D, with errors $c_i$ satisfying
$$ R^{-1}\le c_1\le2R^{-1},\qquad |c_i|\le R^{-2i}\quad(2\le i\le d). $$
Thus the box for the divided coordinates has volume $V_D=2^{d-1}R^{-(1+\sum_{i=2}^d2i)}D^{-d}$. Enlarge it on each side by $\eta R^{-w_i}/D$, where $w_1=1,w_i=2i$ thereafter. The power saving $Q^{-\sigma}$ of R38 still satisfies $Q^{-\sigma}=o(\eta V_D)$ by (4). Outside a power-small exceptional set each base has $H_0V_D(1+O_d(\eta))$ marks for either box. Even all shifts at exceptional bases are negligible on this scale.

On translating a by $jh$ for $|j|\le\ell$, the terms removed from the coefficients remain multiples of D by the integer binomial coefficients. The errors are exactly the **undivided** errors of R38 (5), so an inner mark still gives an outer mark. At a translated base w with offset in $[\eta/2,1-\eta/2]$, for every integer $1\le j\le\ell$ in the forward progression the actual ceiling is
$$ \lceil X(w)\rceil+\sum_{i=1}^d\big(h^i\alpha_i(w)-c_i\big) j^i
 \equiv \lceil X(w)\rceil\pmod D . $$
Here the errors are those at w. The Taylor remainder and offset displacement $O(\eta^2)$ are as in R38 (6). We have used division by D **only to count marks**. The next smooth phase is the one for X itself, of exponents $3A/2,\lambda$ by R38 (7). This point matters: the transform of $X/D$ would be a different dynamical system.

For a target vector, drop $O(\eta N)$ endpoints, exceptional bases, and first offsets outside $[\eta,1-\eta]$. Each remaining target a gives $(1+O_d(\eta))H_0 V_D\ell$ triples $(w=a-jh,h,j)$ with w outer marked, having the correct first residue and an admissible forward progression. There are at most $N(D^{-1}+O(\eta))$ eligible w by the one-step estimate, hence at most $NH_0V_D(D^{-1}+O_d(\eta))$ such outer pairs including exceptional w. For each, induction gives at most $\ell(D^{1-k}+O(\eta))$ admissible indices. Divide these bounds as in R38 §5 to get $D^{-k}+O(\eta)$. Constants are uniform along sequences with fixed limiting exponents by the subsequence argument there.

## 2. Transfer including the original numerator

Set $Q=q$. Use the retained crossing cells of [R38 part II §§1–3](../../round38/r38-X/report.md): fix a large initial deletion parameter K and small removed exponent length $\xi$, then fix the corresponding compact nonresonant exponent set. Each cell fixes the entire prefix **strictly before** the first root $>q^{1/3}$ and a dyadic band $[M,2M)$ of the inverse square root $X(a)=(a/q-C_0)^{-1/2}$ there. Here a is the original numerator, $C_0$ includes a possible first subtraction of 1. Put $T=q/M^2$; the cell contains an interval of N consecutive integer numerators with $N\le T+1$. In each band there are $O_K(M^2/\log M)$ cells, so $\sum T=O_K(q)$ over all retained cells, and T is at least a fixed positive power of q. The omitted fraction has limiting upper bound $O(1/K)+O_K(\xi)$.

For $(D,q)=1$, denote by $N_*$ the number of reduced starts in the cell. Let $m_1,\ldots,m_k$ be the roots starting with the crossing, padded by zeros if necessary. For every set of residue vectors of $(a,m_1,\ldots,m_k)\bmod D$ the difference between the actual **count** on this reduced grid and $N_*$ times its uniform-model probability is at most
$$ O_{K,\xi,k,B}\big(D^{k+1}\tau(q)(\eta T+1)\big). \tag{2}$$
Dependence on the chosen retained compact set is understood. In particular the estimate is absolute, not a relative assertion on very short cells. Sets and D may vary from cell to cell.

Indeed, in the inclusion-exclusion term $l\mid q$ require $a\equiv0\bmod l$ and a specified residue modulo D. The interval becomes a progression of step $lD$ by CRT. For $l\le\eta^{-1}$ and length at least $\eta T$, the reindexed phase has derivative sizes $\asymp_i M(lD/T)^i$ and satisfies the local hypotheses along any sequence of exponents converging in the retained compact set. The limiting exponents are $A=\lim\log_q M$ and $b=1-2A$, unchanged by $lD=q^{o(1)}$. A violating sequence proves uniformity by contradiction. Shorter progressions and $l>\eta^{-1}$ cost $O(\eta T+1)$ trivially. For a fixed numerator residue, (1) therefore replaces its remaining k coordinates by the uniform law at cost $O(D^k(\eta T+1))$ per l. Its progression length differs by at most one from $1/D$ times the count of multiples of l in the cell. Sum over D numerator residues and over l with Möbius weights. This proves (2) without assuming the reduced points are consecutive.

In particular the right side is $O(T\exp(-\tfrac12\log q/\sqrt L))$ for large q, since $\tau(q)\le\exp(O(\log q/L))$ by R38 and the powers of D are fixed. This remains negligible after summing any $\exp(O(\log q/L))$ tests per cell and then summing over cells, relative to $\varphi(q)$. Here $\varphi(q)\gg q/\sqrt{\log q}$ as in [R37 §1](../../round37/r37-X/report.md). No independence across different cells or increasing k is asserted.
