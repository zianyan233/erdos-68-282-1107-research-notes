SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R37-O | A multirow obstruction to simultaneous CRT concentration

Take the necessary chain in [R35](../../round35/r35-O/report.md) for the original odd greedy rule under its hypotheses (unbounded reduced numerators, rises eventually at most three and $\limsup g_i^{3/2}/a_i\le4.55$ as $a_i\to\infty$). Write $A_j=a_{k+j}$, $\Delta_j=A_j-A_{j+1}$, $d_{k+j}=u_j p_j$ and $H=P^3$ as there. Throughout the initial part used below $A_j\in[H/5,H]$ for large H and all cancellations from $j=2$ on are one. The $u_j$, $j\ge2$, are pairwise coprime, odd, larger than three and prime to 3. From $u_0=1,\ u_{j+1}<25u_j^2$,
$$ \log u_j\le(2^j-1)\log25 .$$
Let
$$ L=\left\lfloor\log_2\frac{\log H}{1000\log\log H}\right\rfloor .$$
R35 gives the chain through at least L, with $p_j$ larger than every fixed power of H (the prime choices start far beyond the initial horizon; see R35 §§2–3). Hence $u_j=H^{o(1)}$ uniformly through L.

**Claim.** For any fixed integer $K\ge3$, put $R_K=25^{2^{K+2}}$. In **every** block of $R_K+2$ successive jumps from indices $K+2$ through $L-1$, at least one of the following holds:

* A drop exceeds K.
* Three consecutive jumps starting at i in the block have a change of sign between the last two. Put $p=p_i,\ q=p_{i+1},\ U=u_i u_{i+1}$ and choose $j$ with $qj\equiv-1\bmod p$. Simultaneously for all integers
$$
 1\le t\le\frac{H^{1/4}}{10\, U K^{5/4}}
 \qquad\text{one has}\qquad
 \boxed{\quad \|t j/p\|\ge \frac1{20 H^{3/4}K^{1/4}} .\quad} \tag{1}
$$
In particular $1-h(p,q)/(pq)\gg H^{-3/4}K^{-1/4}$ for the reflected obstruction. The first alternative is about **downward** jumps, because rises are already bounded by three.

The constants also allow $K=\lfloor\log_2(\log L/(8\log25))\rfloor$ for sufficiently large H. Then $R_K\le\sqrt L$, so among disjoint blocks either at least a constant times $\sqrt L$ drops exceed this growing threshold, or at least a constant times $\sqrt L$ different consecutive pairs pass (1). For fixed K use a positive proportion depending on K instead. This does not contradict R35: the test is necessary, not impossible, and saturation to relative $o(1)$ need not violate a power-law lower bound.

## 1. Avoiding a long monotone stretch

Choose one prime divisor from each of $u_2,\ldots,u_{K+1}$. All K primes are distinct and divide the denominators at every index from $K+2$ through L, by the no-cancellation hypothesis there. Their product M is at most $R_K$ by the displayed cofactor bound. By CRT there is a block of K consecutive integers in every period M of forbidden heights: assign its offsets to the K distinct primes. A reduced numerator cannot equal any of these integers. A monotone run of M or more nonzero jumps of magnitude at most K would meet or cross such a forbidden block in one of the two directions. It cannot jump from one side to the other in one step of size K. More explicitly, in the increasing case take the first block start strictly above the first height, at distance at most M; its first crossing must land in the block. Reverse the run in the decreasing case.

If the first alternative fails, even after omitting the first jump of the chosen block there must therefore be a sign change. The omission supplies the extra preceding jump required below. This argument replaces any fixed finite graph enumeration and works for slowly growing K.

## 2. A simultaneous four-head identity

Abbreviate the four heads by $A,B,C,D$ and the three signed drops by $\alpha,\beta,\gamma$. Let the first two choices be $up,vq$ and put $U=uv$. Let b be the first denominator. The second denominator $T=up(Aup-B)$ satisfies
$$ Bvq=T+C,\qquad T^2\equiv-BD\bmod C $$
by the next two subtractions with cancellation one. For each positive t choose the least absolute representative $e\equiv tj\bmod p$. Then
$$ f=(eC+tvB)/p\in\mathbb Z $$
since $Bvq\equiv C\bmod p$. In particular $up f\equiv tU B\bmod C$. Multiply the congruence for $T^2$ by $f^4$, cancel the unit B, and substitute $A\equiv\alpha+\beta,\ B\equiv\beta,\ D\equiv-\gamma\bmod C$ to get
$$ E=(tU)^2\beta^3(tU(\alpha+\beta)-f)^2-\gamma f^4\equiv0\bmod C .\tag{2}$$

For the range (1), $tv<C$ and $(B,C)=1$, so $f\ne0$. At the sign change $\beta\gamma<0$, the two terms cannot cancel, whence $|E|\ge C\ge H/5$. If $|f|\le H^{1/4}/(10K^{1/4})$, the right side of the defining expression for E has absolute value at most $(9+1)H/10^4$, a contradiction. Thus
$$ \|tj/p\|=|e|/p\ge (|f|-tvB/p)/C $$
gives (1). The estimate for the relative CRT deficit follows by the orientation inequality in [R36 §1](../../round36/r36-O/report.md) at $t=1$. No choice of CRT representative depending on t weakens the nearest-integer inequality.

## 3. Why not use only the equality graph?

Where $E=0$ for $t=1$ and $f\ne0$, $g=f/U$ satisfies $\beta^3(\alpha+\beta-g)^2=\gamma g^4$. It follows that $\beta,\gamma$ have the same signed square class. If three consecutive drops have common class $\lambda$ and are $\lambda(a^2,b^2,c^2)$ for positive odd a,b,c, then $g/\lambda$ satisfies a quadratic requiring $b^6\pm4b^3 c(a^2+b^2)$ square. The [first graph](triples.py) through 159 leaves 38 off-diagonal vertices after trimming. [Return testing](turns.py) finds none on cycles; being on a bridge is not recurrence. No global conclusion about the graph for unbounded factors is used. The direct CRT obstruction plus the sign test makes even an unknown nonconstant cycle insufficient to defeat the stated result.

[Internal audit](../r37-redteam/audit_o.py). Gaps left: neither frequent drops above K nor rotation coefficients satisfying (1) are excluded. In particular this is not a proof of boundedness or termination.
