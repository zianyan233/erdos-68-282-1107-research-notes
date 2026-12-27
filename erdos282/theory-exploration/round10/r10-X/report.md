SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R10-X · Which histories can come from one rational seed?

## 1. Executive summary

**[OPEN]** I do not decide Square Greedy. No infinite rational orbit is constructed. The following results are unconditional; a theorem about all putative infinite orbits is a necessary condition, not an existence claim. Each tag covers the assertions, formulas and proof steps in its paragraph or table row, including continuations after displays.

* **[PROVED — PAPER] A1.** On every infinite rational orbit, layers of past roots which occur above every competing order force a square divisor and a quadratic residue test at the current cut. Their log mass, divided by the current log root, is at least $1/4-o(1)$ somewhere in **each adjacent pair** and at least $1/3-o(1)$ on long late averages. Low-mass exceptions have small numerator times denominator squarefree part. This gives an exhaustive alternative, with no class or growth-band assumption.
* **[PROVED — PAPER] A2.** For a real greedy word, a test using the past product and only three current/future roots has a sharp threshold: a scaled distance with limsup below one forces a rational total. Every finite limsup is an integer. There are genuine irrational greedy words attaining one. This replaces the unknown numerator by a local test, not by a free choice of lifts.
* **[PROVED — PAPER] B.** The corrected rate $1/9216$ is attained asymptotically by genuine **local** pairs at $H=1,Q=4$. One infinite integer history can simultaneously satisfy the two log expansions, the **unit** cubic gap, the skipped Jacobi laws including every old split prime, and exact denominator transport. It even matches genuine local pairs with relative error smaller than the loss. Its real sum can be made irrational. The matching is not equality of the signed factors with the historical lifts.
* **[PROVED — PAPER] C.** For all reduced denominators up to $Y$, in a fixed small interval, the number of seeds terminating with last root at most $X=Y^\beta$, $0<\beta<3/2$, is at most $Y^{1+2\beta/3+o(1)}$. Length is unrestricted. An inverse-denominator sum for the last two roots pays for their common scale using the actual sum-of-squares numerator.
* **[OPEN]** The residual possibilities include changing classes on large exposed layers, widely separated true square pairs, and terminations at arbitrarily large final height. The results do not remove any of these by an assumption about typical orbits.

## 2. Common setup

**[PROVED — PAPER]** The question concerns all rational seeds in $[0,\pi^2/6-1)\cup[1,\pi^2/6)$. At positive remainder $r_i$ take the least unused affordable root $n_i$ and subtract $1/n_i^2$; zero persists. Earlier skipped roots remain unaffordable, so $n_i=\max(n_{i-1}+1,\lceil r_i^{-1/2}\rceil)$, with $n_{-1}=0$. Subtract 1 first in the upper interval. In the lower interval using every root from 2 would overspend. A last omitted root $m\ge2$ would leave less than $m^{-2}$ but require at least $\int_{m+1}^\infty u^{-2}du=1/(m+1)$, impossible. Thus an infinite orbit reaches an ordinary ceiling after a late skip. At $n=n_i\ge4$ in an ordinary cell,
$$
 0<r_{i+1}<\Delta(n)=(n-1)^{-2}-n^{-2}<\min(n^{-2},4n^{-3})
$$
on positive continuation, so ordinary cells persist. An infinite word has $r_i=\sum_{j\ge i}n_j^{-2}$ since the positive remainders tend to zero. We can restart at an ordinary cut with $n_0\ge8$.

**[PROVED — PAPER]** Put $L_i=\log n_i$. Then $L_{i+1}-\log4\ge(3/2)(L_i-\log4)$ and
$$
 \sum_{j<i}L_j\le 2L_i+O(i),\qquad i=O(\log L_i).
 \tag{1}
$$
These follow by summing the backwards geometric bound. For positive reduced rationals $r_i=A_i/B_i$, put
$$
 G_i=\gcd(A_i n_i^2-B_i,B_i n_i^2),\quad
 G_i A_{i+1}=A_i n_i^2-B_i,\qquad G_iB_{i+1}=B_i n_i^2.
 \tag{2}
$$
In particular $B_i>(n_i-1)^2$. Write $B_i=T_i b_i^2$, $A_i=S_i^{\rm sf}a_i^2$ with squarefree parts, and $C_i=S_i^{\rm sf}T_i$. The integer $b_i$ uses **floors** of half-orders; the least square clearer $T_i b_i$ uses ceilings.

## 3. Direction A · Arbitrary rational orbits

### A1. Exposed prime powers and an exhaustive alternative

**[PROVED — PAPER]** Form the list $\mathcal H_i=(B_0,n_0,\ldots,n_{i-1})$, its lcm $M_i$ and product $P_i$. Keep the initial denominator as a competitor, not as a root. Define
$$
 E_i=\prod_{j<i}\frac{n_j}{\gcd(n_j,\operatorname{lcm}(\mathcal H_i\text{ with position }j\text{ removed}))},
 \quad u_i=\frac{\log E_i}{L_i}.
$$
Here removal refers to the occurrence of $n_j$. At a prime, $E_i$ records the excess of the largest order over the runner-up if the unique leader is a root, and zero otherwise. Repeated uses at smaller orders are allowed.

**[PROVED — PAPER]** At every cut,
$$
 E_i^2\mid B_i,\quad -C_i\ \text{is a unit square modulo }E_i^2,\quad
 B_i T_i\le M_i^2\le B_0 P_i E_i,\quad E_{i+1}\ge M_{i+1}/M_i .
 \tag{3}
$$
Indeed if $p^e$ leads at $n_j$ and the next order is $f<e$, multiply $r_i=r_0-\sum_{h<i}n_h^{-2}$ by $p^{2e}$. Only $-(p^e/n_j)^2$ survives modulo $p^{2(e-f)}$, with denominators interpreted as units. Thus $v_p(B_i)=2e$ and the local square class is that of $-1$. Removing the square part of $p^{2e}r_i$ gives the asserted test, including at 2. Combine by CRT. Also $B_i\mid M_i^2$ implies $B_i T_i\mid M_i^2$. Twice the top order is at most the sum of all orders plus the exposed excess, charging one additional copy of $v_p(B_0)$ if the seed leads. This proves the middle bound. Every increase of the lcm is a new exposed layer, proving the last.

**[PROVED — PAPER]** Consequently
$$
 A_i T_i\le n_i^{u_i+o(1)},\qquad
 u_i L_i+2u_{i+1}L_{i+1}\ge 2L_{i+1}-2L_i-O(i+1).
 \tag{4}
$$
For the first, multiply the middle bound by $r_i<(n_i-1)^{-2}$ and use (1). For the second use $B_0P_i E_i E_{i+1}^2\ge M_{i+1}^2\ge B_{i+1}$. Thus $\max(u_i,u_{i+1})\ge1/4-o(1)$, by minimizing $2(g-1)/(1+2g)$ over $g=L_{i+1}/L_i\ge3/2-o(1)$.

**[PROVED — PAPER]** In long late intervals the mean of $u_i$ is at least $1/3-o(1)$. Indeed $w_i=\log M_i/L_i\in[1-o(1),2+o(1)]$ and $u_{i+1}\ge w_{i+1}-(2/3+o(1))w_i$. Sum, paying $O(1)$ for the two endpoints. All errors are uniform after a sufficiently late starting cut.

**[PROVED — PAPER] Exhaustion.** Fix any $0<\alpha<1/4$. Either every sufficiently late cut has $E_i\ge n_i^\alpha$, or there are infinitely many exceptions. In the latter case they are eventually isolated, with $A_iT_i\le n_i^{\alpha+o(1)}$ and $u_{i+1}\ge(1-\alpha)/3-o(1)$ by (4). Both neighbors have exposure at least $1/4-o(1)$ by the adjacent bound. Conversely this second branch requires infinitely many exceptions, so the alternatives are disjoint. They apply even when the roots repeatedly upgrade the same prime, since (3) counts layers, not just new primes.

**[PROVED — PAPER]** Inside either branch, either some class occurs infinitely often or $C_i\to\infty$: a bounded subsequence would repeat an integer. If the classes are unbounded but some recur, this belongs to the first class alternative, not to escape. If $u_i\to0$ on a subsequence, (4) gives $C_i\le A_i T_i=n_i^{o(1)}$ there, **not** boundedness. A putative split into recurrent classes versus classes of positive power size would miss subpower escape. Similarly, merely counting infinitely many cancellations would not give a positive fraction of the log height: even unit log costs at every step would total only $O(i)=o(L_i)$. These are logical cases, not assertions that an infinite rational example exists. No use of a finite class list or eventual absence of cancellation is implicit in (3).

**[OPEN]** Exposure tests a moving $-C_i$ at moving primes. It need not test $-1$, nor preserve a prime beyond its next tie. Neither branch yet yields a contradiction.

### A2. A sharp three-root test for one rational lift

**[PROVED — PAPER]** This test also applies to infinite ordinary **real** greedy words. Fix a positive integer $D$ and set
$$
 W_i=D\prod_{j<i}n_j^2,\quad
 Z_i=W_i\sum_{j=i}^{i+2}n_j^{-2},\quad
 U_i=\lfloor Z_i+1/2\rfloor,\quad
 \Phi_i=n_i^2|Z_i-U_i|.
$$
If $\limsup\Phi_i$ is finite it is an integer. It is zero exactly when the total $r_0$ is rational with denominator dividing some $W_i$. In particular
$$
 r_0\in\mathbb Q
 \quad\Longleftrightarrow\quad
 \exists D\ge1:\ \limsup_i\Phi_i<1 .
 \tag{5}
$$
For rational $r_0$ and a multiplier that never clears it, $\Phi_i\to\infty$.

**[PROVED — PAPER] Proof.** By (1), $n_i^2 W_i r_{i+3}\le n_i^{6-2(3/2)^3+o(1)}=o(1)$. Let $v_i=W_i r_i-U_i$. Bounded $\Phi_i$ implies $v_i=O(n_i^{-2})$. The integral defects
$$
 h_i=U_{i+1}-n_i^2 U_i+W_i=n_i^2v_i-v_{i+1}
$$
satisfy $\Phi_i=|h_i|+o(1)$. Bounded integer absolute values have integral limsup. Below one, eventually $h_i=0$ and then $v_{i+1}=n_i^2v_i$ forces $v_i=0$ there. Since $W_i$ clears the prefix, this clears the total. Conversely if the total is cleared, $W_i r_i$ is an integer thereafter and the truncation bound gives $\Phi_i\to0$. If a rational of denominator $q$ is never cleared, the distance of $W_i r_i$ from the integers is at least $1/q$, proving divergence. Even without assuming bounded $\Phi_i$, eventual $h_i=0$ forces $v_i=0$ eventually: rounding and truncation always give $|v_i|\le 1/2+o(1)$. This also explains why the numerator cannot be rounded independently at successive cuts.

**[PROVED — PAPER] Sharp boundary.** Start at $W_0=101,U_0=1$, now defining the integers forwards by
$$
 n_i=\left\lceil\sqrt{W_i/U_i}\right\rceil,\quad
 W_{i+1}=n_i^2W_i,\quad U_{i+1}=n_i^2U_i-W_i+1 .
 \tag{6}
$$
All $U_i$ stay positive. For $n=n_i\ge 11$, $W_i>(n-1)^2$ and $U_{i+1}/W_{i+1}<\Delta(n)+1/(n^2(n-1)^2)<5n^{-3}$, so the roots increase and tend to infinity. Telescoping gives the actual real tail
$$
 W_i r_i=U_i+\sum_{j\ge i} W_i/W_{j+1}.
$$
The correction is positive and at most $1/(n_i^2-1)$ by geometric comparison. The old distance to the upper cell boundary in these units is at least $1/(n_i-1)^2$ by integrality. Thus the real sum uses exactly these ordinary roots. The corrections tend to zero without vanishing, which is impossible for a rational of fixed denominator. The three-root rounding recovers the displayed $U_i$ eventually and $\Phi_i\to1$ for $D=101$. Multiplying $D$ by any fixed positive integer gives that integer as the limit. This is an irrational countermodel to weakening (5) to a non-strict bound, not a rational counterexample.

**[PROVED — PAPER]** In particular the rationality test and the exposure alternative are different: (5) tests a common lift, whereas (3) is a family of necessary divisibilities and characters. An infinite ordinary word starting at root at least 8 and passing (5) would itself disprove Square Greedy, since its total is in the lower allowed interval. Every counterexample has such a suffix.

## 4. Direction B · What the four constraints do together

### B1. Hypotheses and corrected normalization

**[PROVED — PAPER]** Here only, consider a fixed infinite rational orbit with $\mu_i=n_{i+1}/n_i^{5/3}\ge1$ eventually and recurrent starts of two rational squares. Put $Q_i=\sqrt{B_i}/n_i^{3/2}$, $\lambda_i=\log\mu_i$. The following derivation fixes the inputs from [revised R9-X, §B and (9)–(11)](../../round9/r9-X/report.md) and [the arithmetic audit](../../round9/r9-redteam/report_X.md). A prime denotes the next state; write $n,m,z$ for consecutive roots, $e=n-r^{-1/2}$. In ordinary cells
$$
 e=n[1-(1+n^2/(m-e')^2)^{-1/2}]
   =\frac{n^3}{2m^2}\big(1+O(n^2/m^2+1/m)\big).
 \tag{7}
$$
This follows by Taylor expansion for $m\gg n^{3/2}$ and $0<e'<1$. The relative error is $O(n^{-4/3})$ here.

**[PROVED — PAPER]** At a pair write $r=(a/b)^2$, $d=an-b$, $E=an+b$, $v=\sqrt{dE}$. This last root is integral since $r'$ is a rational square and $v=bn\sqrt{r'}$. Then
$$
 j=8ad m^2-4v E m+a^2 n^3+3b^2n,\qquad
 2j=a^2e\,[e^2+(4e'-e\sqrt{d/E})^2].
 \tag{8}
$$
To check, multiply the first expression by $2a$ to get $(4am\sqrt d-E^{3/2})^2+d^3$, and use $e'=m-bn/v$, $E^2-d^2=4abn$. Thus $j$ is a positive integer. By (7), $e\le(1/2+o(1))n^{-1/3}$, $e'=O(n^{-5/9})$, $a=Q_i\sqrt n/(1-e/n)$, giving $1\le j\le(1+o(1))Q_i^2/16$.

**[PROVED — PAPER]** From (2), $Q_{i+1}/Q_i=G_i^{-1/2}\mu_i^{-3/2}$. Recurrence and monotonicity imply $Q_i\to Q\ge4$, eventual $G_i=1$ and $\sum\lambda_i<\infty$ on a common suffix. Thus $\mu_i\to1$. Pull the square denominators back from later pairs: at **every** late cut $B_i=b_i^2$ and $b_{i+1}=b_i n_i$. No root shares a prime with its incoming denominator, else (2) would cancel. Late roots are pairwise coprime. Modulo each used root squared a later square numerator is minus a unit square by (2), excluding even roots and every odd prime not $1\bmod4$. Call the remaining odd primes split.

**[PROVED — PAPER]** On these pairs $an$ is odd (otherwise the square difference is $3\bmod4$); $H=\gcd(d,E)$ is 1 for even $b$, 2 for odd $b$, constant on the suffix. Coprime factorization gives
$$
 d=Hx^2,\ E=Hy^2,\quad a'=Hxy,\qquad
 k=4axm/H-y^3=(4ax/H)e'-x^4/y,\quad
 s_i=j/H^2=H(k^2+x^6)/(2a).
$$
The equality for $k$ uses $4abn=H^2(y^4-x^4)$, and (8) gives the last identity. For $H=2$ integrality follows since $a$ is odd and divides $4(k^2+x^6)$; for $H=1$ it is immediate. By (7)–(8), $s_i\to Q^2/(16H^2)$, so $s_i=s$ eventually **on the pairs**. Also $x^2\sim Q n^{1/6}/(2H)$, $x/y\sim n^{-2/3}/2$, $k^3/x\to D_*=4Q^4/H^4=1024s^2$ by substitution.

**[PROVED — PAPER]** Put $S_i=\sum_{j\ge i}\lambda_j=(2/3)\log(Q_i/Q)$ and $\delta=n^{-4/9}$. Since $e'/e\sim n^{-2/9}$,
$$
 (4e'/e-x/y)^2=(16+o(1))\delta,\qquad
 V_0=ex/(4e'y)=(1/8+o(1))\delta .
$$
Taking logs of (8) with $j=Q^2/16$ gives $0=3S_i-6\lambda_i+16\delta+o(\delta)$. Moreover $k^3/x=64a^4 e(e')^3(1-V_0)^3/H^4$. In that product $n^{2-1/3}/m=\mu_i^{-1}$, in addition to $\mu_i^{-2}$ from $e$. Hence
$$
 \begin{aligned}
  \lambda_i-S_{i+1}&=(16/3+o(1))\delta,\\
  \log\frac{k^3}{D_*x}
    &=6S_i-3\lambda_i-6\lambda_{i+1}-\tfrac38\delta+o(\delta)\\
    &=3\lambda_i+6S_{i+2}-\tfrac38\delta+o(\delta).
 \end{aligned} \tag{9}
$$
The first line makes the last line positive eventually. Thus $k^3-D_*x\ge1$. Since $S_{i+2}\le S_{i+1}<\lambda_i$, the upper slope is **9**, so comparison with $\log(1+1/(D_*x))$ gives
$$
 \liminf_{\rm starts} x_i\lambda_i\ge\frac1{9D_*}
       =\frac1{9216}\quad\text{in the case }H=1,\ Q=4
 \tag{10}
$$
where only the numerical equality is specialized. In particular the **excess** over half the budget is $(8/3+o(1))\delta$, not the size of the loss.

**[PROVED — PAPER]** For two starts $i<t$, set $R=\prod_{i<j<t}n_j$, $U=n_iR$, $V=Rn_t$. With Jacobi symbols the historical conditions are
$$
 \left(\frac{b_i}{V}\right)=\left(\frac2U\right)\left(\frac H V\right),
 \qquad \left(\frac Vp\right)=\left(\frac{\epsilon_p}p\right)
 \quad(p\text{ odd},\ p\mid b_i).
 \tag{11}
$$
Indeed
$$
 a_t^2=a_i^2 U^2-\sum_{i\le j<t}(b_t/n_j)^2,\qquad b_t=b_iU .
 \tag{12}
$$
Modulo $p^{2v_p(b_i)}$ the two square roots differ by a sign $\epsilon_p$, independently at each odd prime (the roots are units). Divide the characters of $a_t n_t$ and $a_i n_i$, both those of $H$, to get the second identity. Thus $V$ is a square to every precision at old split primes, by lifting a unit root one digit at a time.

**[PROVED — PAPER]** At $p\mid n_j$, $i\le j<t$, (12) gives $a_t^2\equiv-(b_t/n_j)^2\bmod p$. A square root of $-1$ has Legendre symbol $(-1)^{(p-1)/4}=(2/p)$. Therefore
$$
 (n_t/p)=(2H/p)((b_t/n_j)/p).
 \tag{13}
$$
Multiply over $U$ with multiplicities. The cross terms cancel in pairs by quadratic reciprocity for disjoint split roots, giving $(n_t/U)=(2H/U)(b_i/U)$. At either start $(b_j/n_j)=(H/n_j)$ from $b_j\equiv-Hx_j^2\bmod n_j$. Thus $(b_i/V)=(b_i/R)(H/n_t)(n_t/U)$, yielding (11). No square assumption is imposed inside a skipped interval.

### B2. Genuine local pairs saturating the corrected bound

**[PROVED — PAPER]** This is a varying-entry theorem. Choose $c\to\infty$ with $c\equiv1025\bmod2048$, and put
$$
 k=c^3,\quad x=(k^3-1)/1024,\quad a=(k^2+x^6)/2,\quad
 g=\log(1+1/(1024x)),\quad
 \sigma=(2/9+c^{-3})g .
$$
Here $x,a$ are odd, $(k,x)=1$, $(kx,a)=1$. Choose $y$ nearest $x^9\exp(-3\sigma/2)/8$ subject to
$$
 y\equiv-c\bmod x,\qquad y\equiv4-c\bmod8,\qquad
 ky\equiv-x^4\bmod a.
$$
The moduli are coprime and the absolute cost is $O(ax)=O(x^7)$. Set
$$
 b^*=(y^2-x^2)/2,\quad n^*=(y^2+x^2)/(2a),\quad
 m^*=(y^3+k)/(4ax),\quad r^*=(a/b^*)^2 .
 \tag{14}
$$

**[PROVED — PAPER]** Modulo $a$, $k^2=-x^6$ gives $y^2=-x^2$, $y^3=-k$. Thus $n^*$ is integral and $m^*$ is integral and odd by the congruences at $x,8$. We have $(x,y)=1$, $(a,b^*)=1$ by $b^*=an^*-x^2$, and $(n^*,b^*)=1$ since $n^*$ is odd and any common odd prime divides $x,y$. Hence
$$
 r^*-(n^*)^{-2}=(xy/(b^*n^*))^2
$$
is reduced. The first ceiling error is $x^2/a\in(0,1)$; the second is $(ky+x^4)/(4axy)>0$ by $4ab^*n^*=y^4-x^4$, and tends to zero. These are ordinary roots. Let $z^*$ be the ceiling of the inverse square root after the two subtractions. This establishes an actual pair, not just modular squareness.

**[PROVED — PAPER]** Omitting stars temporarily, $y\sim x^9/8$, $n\sim x^{12}/64$, $m\sim x^{20}/1024$, and $e'\sim k/(4ax)\sim m^{-1/3}/2$. Since $r''=(m-e')^{-2}-m^{-2}\sim2e'/m^3$, both growth ratios tend to 1. Define the local height coordinate $T=(2/3)\log(b/(4n^{3/2}))$, **not** an infinite budget. By (14),
$$
 b/n^{3/2}=\sqrt2\,a^{3/2}y^{-1}(1+O(x^2/y^2))
          =4\exp(3\sigma/2)(1+O(x^{-2})),
 \qquad T=\sigma+O(x^{-2}).
$$
The identities used for the first line and the first form of the logarithm in (9) require only $j=1$, the two ratios tending to 1 and $Q=4$ as reference; here $j=(k^2+x^6)/(2a)=1$. They give, with $\lambda=\log(m/n^{5/3})$, $\nu=\log(z/m^{5/3})$,
$$
 2\lambda-T=(16/3+o(1))\delta,\qquad
 g=6T-3\lambda-6\nu-\tfrac38\delta+o(\delta).
 \tag{15}
$$
Thus $\lambda\sim g/9$, $\nu\sim3g/(4c^3)>0$ since $\delta\asymp x^{-16/3}$ and $x^{-2}=o(g/c^3)$. In particular $x\lambda\to1/9216$, with positive residual $T-\lambda-\nu\sim g/9$. Also $4\mid b$ and reducing the polynomial for $j$ in (8) modulo 8 gives $1\equiv n-4\bmod8$, so $n\equiv5\bmod8$. This sharpness is local, not sharpness among recurrent orbits.

### B3. A single infinite integer projection with prescribed sparse markers

**[PROVED — PAPER] Statement.** Prescribe any infinite increasing sequence of indices starting at 1 with successive gaps at least 20. There is one sequence of integer roots and denominators, $b_0=2^{2h}$ for a sufficiently large fixed $h$, $b_{j+1}=b_j n_j$, with the following simultaneous properties.

* **[PROVED — PAPER]** All roots have disjoint split support, $\mu_j>1$, $Q_j=b_j/n_j^{3/2}\to4$, and the infinite real word is greedy. At each marker $i$ there are integers $k_i,x_i$ from B2 with $k_i^3-1024x_i=1$. Both expansions in (9) hold with the actual remaining log sums, and $x_i\lambda_i\to1/9216$.
* **[PROVED — PAPER]** At each marker the four entries $(b_i,n_i,n_{i+1},n_{i+2})$ match the B2 tuple $(b^*,n^*,m^*,z^*)$ for those labels to relative error $O((n^*)^{-2/15})=o(g/c^3)$. They are not required to equal the B2 tuple.
* **[PROVED — PAPER]** All marker pairs satisfy (11), and (13) holds separately at every earlier root prime. A single positive integer numerator sequence, formal as regards the ceilings, obeys the entire subtraction recursion and has signed-factor square roots locally to arbitrary precision at every incoming denominator prime at the markers. It is not a greedy lift of the word. The real sum can be chosen irrational.

**[PROVED — PAPER] Elementary selection bound.** We repeatedly avoid at most two residues at each odd prime in a product of size $X^{O(1)}$, working in a fixed progression of step coprime to these primes. In the progression parameter every interval of length $X^\varepsilon$ suffices eventually for any fixed $\varepsilon>0$. Indeed inclusion-exclusion counts length times $\prod(1-r_p/p)$ with error at most $\prod(1+r_p)$, $r_p\le2$. Both the inverse density and error are at most $3^{\omega}=X^{o(1)}$, since $\omega$ distinct primes have product at least $\prod_{d=1}^{\omega}d$. Thus rounding a target $X$ to $(u^2+1)^d$ for fixed $d$, while avoiding all previous primes and prescribing $u\bmod4$, costs relative $X^{-1/(2d)+o(1)}$. There are multiple choices with the same bounds. Even $u$ gives only split odd factors; $u\equiv0,2\bmod4$ gives respectively $1,5\bmod8$ before powering.

**[PROVED — PAPER] Budget coordinates.** In B2–B4 the letter $T$ denotes a log coordinate, not the squarefree part from A. During the construction set
$$
 T_j=(2/3)\log(b_j/4)-\log n_j,\qquad T_j-T_{j+1}=\lambda_j .
 \tag{16}
$$
With $b_j$ fixed, a target $T$ requests root $(b_j/4)^{2/3}\exp(-T)$. We keep $T_j$ positive and strictly decreasing. All roots are $1\bmod8$ except a marker and its immediate successor, both $5\bmod8$. We describe the bridge rule first and then check that it is feasible also at the interface with the next marker.

**[PROVED — PAPER] Ordinary bridges.** After marker $i$ and its next two roots, up to and including two positions before the next marker, target $T_j=T_{j-1}/2$. Round by the selection bound, with $d=1$ through $i+5$ and $d=64$ from $i+6$ onward, $u\equiv0\bmod4$. Require the realized $T_j$ between $0.4T_{j-1}$ and $0.6T_{j-1}$. At $i+3$ in block number $s$ (starting at 1), reserve $s+1$ distinct choices for the two-root test in B5. This costs only a subpower factor: $s=O(\log\log n_i)$ by (1), or directly by the $5/3$ growth in the construction.

**[PROVED — PAPER] Preparing a marker $i$.** Write $J=i-1$. At the first preparation target $T_J=1/10$; later target $T_J=T_{J-1}/2$. Call its requested root $P$ and put $N=(b_J P/4)^{2/3}$. Choose the nearest admissible $c$ to the solution of
$$
 ((c^9-1)/1024)^{12}/64=N
$$
and construct (14). Then $n^*/N=1+O(N^{-1/108})$ and $b^*/(b_J P)=1+O(N^{-1/108})$: the relative rounding of $c$ is $O(1/c)$, and the other corrections in (14) are smaller. Round $b^*/b_J$ to $n_J=(u^2+1)^2$ with $u$ even, avoiding the old primes. Since $P\asymp N^{3/5}$ the relative error is $N^{-3/20+o(1)}$. Hence $b_i/b^*=1+O(N^{-2/15})$, and $T_J$ differs from its target by $O(N^{-1/108})$.

**[PROVED — PAPER] The marker CRT.** For $p\mid n_j$, $j<i$, prescribe
$$
 \left(\frac{n_i}{p}\right)=\left(\frac{2(b_i/n_j)}p\right).
 \tag{17}
$$
Use $n_i=t^2+1$, $t\equiv2\bmod4$. Each character can be chosen with nonzero residue. Indeed $t=0$ gives the positive sign; $\sum_{t\bmod p}( (t^2+1)/p)=-1$ by counting $(v-t)(v+t)=1$ in $p-1$ ways, so a negative sign exists. CRT costs at most four times the odd radical of $b_i$ in the variable $t$.

**[PROVED — PAPER]** That radical is $\le N^{0.32}$ for large entry. The preparation contributes at most $N^{0.3+o(1)}$. Before it, the powers from index $l+6$ onwards, where $l$ is the previous marker, contribute at most $b_J^{1/64}$, and the earlier part is bounded by $b_{l+6}$. Since $i-l\ge20$, $\log b_{l+6}\le( (3/2)(3/5)^{14}+o(1))\log N$ by increasing roots at exponent $5/3$ and (16); also $\log b_J=(9/10+o(1))\log N$. The comparison to the prospective $N$ uses the target half-step at $J$ and target zero at $i$. For the first marker there is no earlier odd part. Now $0.3+0.9/64+(3/2)(3/5)^{14}<0.32$. Rounding $t$ near $\sqrt{n^*-1}$ therefore gives relative root error $O(N^{-0.18})$. In particular
$$
 T_i=\sigma+O(N^{-2/15}),\qquad N^{-2/15}=o(g/c^3)
$$
because $g/c^3\asymp N^{-1/9}$. The new root is prime to the history.

**[PROVED — PAPER] Fitting the next two roots.** Use $\delta=n_i^{-4/9}$. Target the next loss at $(T_i+(16/3)\delta)/2$ by rounding $n_i^{5/3}$ times its exponential to $u^2+1$, $u\equiv2\bmod4$. Call the realized loss $\lambda_i$. Target the following loss at
$$
 (6T_i-3\lambda_i-g-(3/8)\delta)/6
$$
by the same procedure from $n_{i+1}$ with $u\equiv0\bmod4$. Both roundings avoid the full history and cost $o(\delta)$ in logs, since their roots have orders $N^{5/3}$ and $N^{25/9}$. Exactly as in (15), $\lambda_i\sim g/9$, $\lambda_{i+1}\sim3g/(4c^3)$ and $T_{i+2}\sim g/9$. The two prescribed losses and (15) give the claimed relative matching of $m^*,z^*$ by taking logs. All these coordinates are positive and strictly decreasing in $T$.

**[PROVED — PAPER] Uniform slack check.** Following a marker, $T_{i+2}\asymp n_i^{-1/12}$. At offset $d'$ the available half-step slack is bounded below by a constant times $0.4^{d'}n_i^{-1/12}$, as long as the preceding bridge bounds hold. The requested root is at least $n_i^{(5/3)^{d'}}$ by (16). For $3\le d'\le5$ the rounding exponent in units of $\log n_i$ is at least $(5/3)^3/2-o(1)$; thereafter it is $(5/3)^{d'}(1/128-o(1))$, already larger than $1/12$ at 6. At the next marker distance $D'\ge20$, the preparation error has exponent at least $(5/3)^{D'}/108$, also larger. These exponential-in-offset exponents dominate the linear cost $d'\log(1/0.4)$ uniformly for sufficiently large initial $h$. This proves the bridge bounds by induction, including $T_J>T_i$; at the first preparation the fixed target suffices. The same estimates allow all the reserved bridge choices. The parameter $h$ is chosen once, not increased between blocks.

**[PROVED — PAPER]** Now $T_j\downarrow0$ by the marker subsequence. Thus (16) gives actual $S_j=T_j$ and both expansions in (9), not merely independently assigned losses. Since every next root is at least the previous one to the $5/3$, the sum after root $n$ is $O(n^{-10/3})<\Delta(n)$ for large $n$ by geometric comparison. The infinite real word is greedy regardless of the reserved choices.

### B4. Historical verification and the missing equality

**[PROVED — PAPER]** Use $F_0=(2^h+3)^2$, $F_{j+1}=F_j n_j^2-b_j^2$. They are units at all incoming denominator primes by induction, using disjoint support. This is even a positive rational subtraction path: $F_0/b_0^2\sim b_0^{-1}$ exceeds the entire real word of size $\asymp b_0^{-4/3}$ for large $h$. It is **not greedy** for that rational, since even the first requested root is of order $b_0^{2/3}$ instead of $b_0^{1/2}$. At $p\mid n_j$, $j<t$, they satisfy $F_t\equiv-(b_t/n_j)^2\bmod p^{2v_p(n_j)}$. Hence at every marker $t$ a local square root $\alpha$ exists to all precisions, and (17) gives $(\alpha n_t/p)=1$. Thus $\alpha n_t\pm b_t$ are unit squares there. At 2, $F_t n_t^2\equiv1\bmod16$: $F_0\equiv9\bmod16$, each completed marker block contributes two factors $9$ modulo 16, the current marker one more. Choose the sign of $\alpha$ with $\alpha n_t\equiv1\bmod8$; $8\mid b_t$ suffices. Odd unit roots lift by adding a multiple of $p^k$ at precision $p^k$, and at 2 the bit $2^{k-1}$ toggles the next square bit for $k\ge3$. The signed roots give a local successor square by multiplication. These are tests at incoming primes, not a demand that the small global label $x_t$ equals a chosen local root.

**[PROVED — PAPER]** For $p\mid n_j$, $j<i<t$, dividing (17) at $t$ by (17) at $i$ gives $(V/p)=1$ since $b_t/b_i=U$ and $Un_t/n_i=V$. All old odd primes are split. Also $(b_t/n_t)=1$: by reciprocity multiply (17) over the previous roots, cancel their cross terms and use that $b_0$ is square and the previous product is $1\bmod8$. For (11) directly, $(b_i/V)=1$ by reciprocity and the old-prime test, and $U\equiv1\bmod8$. Thus all skipped intervals work on **the same history**. The formal numerator transport is (12) with $F$ in place of the two squared numerators; its old-prime signs are compatible with the second symbol in (11).

**[OPEN]** To realize the projection globally one needs a common positive lifted numerator, not separate square roots in local rings. In particular at each marker one needs $a_i^2=A_i$, $a_i n_i-b_i=x_i^2$, $a_i n_i+b_i=y_i^2$ and $4a_i x_i n_{i+1}=y_i^3+k_i$ on that very history, with (12) as an equality of the actual squares. The choice below rules this out for the constructed word. It does not rule it out for other histories. Neither geometric loss of the remaining budget nor the four projected constraints together suffice.

### B5. A two-root constraint that the joint projection can miss

**[PROVED — PAPER]** On the critical suffix of B1, and also for the real word of B3 with its assigned $b_j$, write $p=n_j$, $q=n_{j+1}$ (here $p$ is a root, not necessarily prime). Define
$
 Z_j^{(2)}=b_j^2(p^{-2}+q^{-2}).
$
Since $b_j^2\sim Q^2 p^3$ and $n_{j+2}\sim p^{25/9}$, one has
$
 b_j^2r_j-Z_j^{(2)}=(Q^2+o(1))p^{-23/9}.
$
For B3, or whenever $Q=4$, the coefficient is $16$. On a true B1 history this is exactly the positive gap to the next integer for late $j$. In particular the three-root test of A2 can use just two roots here: after multiplication by $p^2$ the truncation error is $O(p^{-5/9})$. For fixed positive integer $d$, the gap for $d Z_j^{(2)}$ is $d$ times this gap, namely $(dQ^2+o(1))p^{-23/9}$, still below one for late $j$.

**[PROVED — PAPER]** At $j=i+2$ in block $s$ of B3, keep everything through $p$ fixed. The $s+1$ possible roots $q=u^2+1$ are all asymptotic to $p^{5/3}$ and are separated by $\gg p^{5/6}$. For any integer $1\le d\le s$, the values of $dZ_j^{(2)}$ have diameter $O(sp^{-1/3})=o(1)$, since only the second summand varies. They are pairwise separated by $\gg d p^{-2}p^{5/6}$ by the derivative of $d b_j^2/q^2$ in absolute value. Thus at most one choice per $d$ can have distance $\le p^{-3/2}$ to an integer: only one integer is in range and the separation exceeds $2p^{-3/2}$. Take a remaining choice. For every fixed $d$, eventually on these bridges,
$
 p^2\,\operatorname{dist}(d Z_j^{(2)},\mathbb Z)>p^{1/2}.
$
A rational total of denominator $d$ would make $d b_j^2 r_j$ integral since $b_j$ contains every previous root, contradicting the truncation estimate. This proves irrationality and exhibits specific late cuts failing a common-lift condition, not merely a wrong entry value. This diagonal choice is optional; nothing shows that all ways to fit (9)–(11) must fail this test.

## 5. Direction C · Full entry height, summed over all lengths

### C1. A shifted two-root estimate

**[PROVED — PAPER] Gate.** The capability used here is the full-order, single-lift denominator test of [R7-X §1](../../round7/r7-X/report.md), combined with the odd-order accounting of [R6-X §5](../../round6/r6-X/report.md). The change from [R3-S §3](../../round3/r3-S/report.md) and [R4-S §4](../../round4/r4-S/report.md) is to freeze a prefix of *any* length and sum the reciprocal **floor** square part of the resulting ordinary denominator. We do not assign independent probabilities to different cuts or multiply a divisor loss at every step. The full numerator, not just the lcm, makes the common-scale sum below harmonic. Here is a direct proof.

**[PROVED — PAPER]** Let $f(B)=\prod p^{\lfloor v_p(B)/2\rfloor}$. For any fixed $K$ and any rational shift $r$ of reduced denominator $S\le X^K$, uniformly,
$$
 \sum_{1\le l<N\le X}
 \frac1{f(\operatorname{den}(r+l^{-2}+N^{-2}))}
 \ \le\ X^{o(1)} .
 \tag{18}
$$
Use $\operatorname{den}(0)=1$. Write $l=da,N=db$, $(a,b)=1$. The reduced denominator of the last pair alone is
$$
 B=\frac{(dab)^2}{c},\qquad c=(d^2,a^2+b^2),\qquad
 f(B)=ab\,d/M(c),\qquad M(c)=\prod p^{\lceil v_p(c)/2\rceil}.
 \tag{19}
$$
Indeed $a^2+b^2$ is prime to $ab$, and subtracting the order of $c$ from an even order gives the floor formula. In particular $M(c)\mid d$.

**[PROVED — PAPER]** Write $u^\circ$ for $u$ with all primes of $S$ removed. Outside those primes a positive denominator order in the pair cannot be cancelled by the shift. Thus the denominator weight in (18) is at most $1/(a^\circ b^\circ h^\circ)$ for $h=d/M(c)$. For fixed $a,b$, first choose $c\mid a^2+b^2$, then $h\le X$; these determine $d$. Crucially, the available $c$ do not range over all divisors of an unknown $d^2$ independently of $a,b$. Dropping the remaining conditions costs at most
$$
 \max_{v\le2X^2}\tau(v)
 \left(\sum_{u\le X}1/u^\circ\right)^3=X^{o(1)}.
$$
To see this, the sum is at most $(1+\log X)$ times the number of $S$-supported integers $\le X$. For fixed $\epsilon>0$ that count is at most $X^\epsilon\prod_{p\mid S}(1-p^{-\epsilon})^{-1}=X^{\epsilon+o(1)}$ by the distinct-prime product bound on $\omega(S)$. Also $\tau(v)\ll_\epsilon v^\epsilon$: for large primes $j+1\le2^j\le p^{\epsilon j}$, and for each remaining prime the maximum of $(j+1)p^{-\epsilon j}$ is finite. Let $\epsilon$ decrease. This proves (18) uniformly, even when the prefix has many different denominators.

### C2. A height consequence and its cutoff

**[PROVED — PAPER]** Let $I$ be any fixed positive-length interval contained in $(0,1/49)$. Count reduced rational seeds in $I$ of denominator at most $Y$ which terminate with last root at most $X=Y^\beta$, $0<\beta<3/2$. All their cells are ordinary, including the first ($n_0\ge8$). Then
$$
 \#\{\text{such seeds}\}\le Y^{\,1+2\beta/3+o(1)} .
 \tag{20}
$$
In fact, summing $1/f(B_0)$ over **all** terminating seeds in $I$ with last root at most $X$, without any entry-height cap, costs at most $X^{4/3+o(1)}$.

**[PROVED — PAPER] Proof.** A word with last root $n_t\le X$ has length $O(\log\log X)$ by (1). At distance $j$ from the end its root is at most $4X^{(2/3)^j}$. With the last two roots left free the number of possible prefixes, summed over all lengths, is at most
$$
 X^{\sum_{j\ge2}(2/3)^j+o(1)}=X^{4/3+o(1)}.
$$
The factors $4^{O(\log\log X)}$ and the number of lengths are subpower. The denominator of each exact prefix sum divides the product of its roots squared, hence is $\le X^{8/3+o(1)}$. Apply (18) once per prefix with, for example, $K=4$, dropping the remaining cell conditions for an upper bound. A one-root termination contributes at most the harmonic sum $\sum_{N\le X}1/N$. The full word fixes its seed. This proves the weighted bound.

**[PROVED — PAPER]** For $f(B_0)\le Z$ the count is at most $Z X^{4/3+o(1)}$. For $f(B_0)>Z$, sum over square divisors $d^2$ with $d>Z$: at most $O(Y\sum_{d>Z}Y/d^2)=O(Y^2/Z)$ seeds, even before testing greediness. Take $Z=Y^{1-2\beta/3}$ to prove (20). There are $\gg_I Y^2$ reduced seeds in $I$: before imposing coprimality there are $|I|Y^2/2+O_I(Y)$, and deleting all common factors $d\ge2$ by a union bound costs at most $|I|Y^2\sum_{d\ge2}d^{-2}/2+O_I(Y\log Y)$, with the series strictly below one. Thus (20) gives a zero fraction for every fixed $\beta<3/2$.

**[OPEN] Gate closure.** This is full **entry** height and arbitrary word length, not an unrestricted sum over final heights. The two prices balance without saving at $\beta=3/2$. Even a family of much larger finite cutoffs would not exclude eventual termination of every rational unless the quantifiers were controlled. There is no bound here on the last root of a terminating orbit in terms of its entry height.

### C3. Existence test using the defect identity

**[PROVED — PAPER]** The additional capability over finite backward shooting is the integer defect from A2, using the full past product of (2) and three real digits. In (6) replace $+1$ by $+\eta_i$, where $\eta_i=1$ exactly if $n_i^2U_i=W_i$, zero otherwise. Start with any positive rational $U_0/W_0$ of ordinary root at least 11. The argument for (6) still applies, with correction $\sum_{j\ge i}\eta_j W_i/W_{j+1}$. Either there are finitely many repairs, and the positive tail after the last one is a genuine nonterminating rational orbit, or infinitely many, and the constructed total is irrational because these corrections are then strictly positive and tend to zero. At a repair the next state is $1/W_{i+1}$, so only the first case supplies a counterexample.

**[PROVED — PAPER]** Infinite repairs really occur: start at $1/q^2$, $q\ge11$. Each step has $U_i=1$, $W_i$ a square, $n_i^2=W_i$, and $W_{i+1}=W_i^2$. The original seed terminates immediately. Arbitrarily good positive approximations with this defect do not prove nontermination of the original seed.

**[OPEN]** I have no mechanism forcing a final repair for any start. After a last repair the construction asks for a genuine infinite unit-fraction start, not an infinite cascade of unit remainders. This route stops at the distinction.

## 6. Literature and priority

**[PROVED — PAPER]** The target and the unused-denominator rule agree with [Formal Conjectures, Erdős 282, variant sq](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/282.lean). [Graham's problem slides](https://www.renyi.hu/conferences/erdos100/slides/graham.pdf#page=78) distinguish representation by distinct reciprocal squares from the greedy question. The proofs here use no external conclusion about termination. The square-pair normalizations are inherited from [R7-X §5](../../round7/r7-X/report.md) through revised R9-X; the comparison in C is to the indicated laboratory reports.

**[OPEN]** External priority for the estimates and constructions here is unverified. The source check is not a comprehensive literature survey. Neither a source declaration nor the finite verifier constitutes independent proof certification.

## 7. Seven-point rigor ledger

|Result|1. Logical strength|2. Exact scope|3. Infinite statement|4. Proof status|5. Gap|6. Direct bearing|7. Novelty caveat|
|---|---|---|---|---|---|---|---|
|A1|[PROVED — PAPER] necessary dichotomy|All fixed rational seeds, ordinary suffix|Adjacent and mean bounds, isolated low cuts|Valuations and log sums|[OPEN] moving classes|Applies without recurrence|[OPEN] priority unchecked|
|A2|[PROVED — PAPER] equivalence and sharp threshold|All infinite ordinary real words, fixed multiplier|Finite limsup integral, threshold one attained|Exact defects, explicit construction|[OPEN] find a zero-defect word|One such word suffices|[OPEN] priority unchecked|
|B1–B2|[PROVED — PAPER] necessary rate and local attainment|Recurrent starts under eventual $\mu\ge1$ versus varying entries|Local family unbounded, not a fixed orbit|Identities, CRT and asymptotics|[OPEN] repeated exact matching|Limits a rate-only exclusion|[PROVED — PAPER] rate inherited; [OPEN] attainment priority unchecked|
|B3–B5|[PROVED — PAPER] joint projection countermodel|One denominator history, $H=1,Q=4$, prescribed gaps at least 20|All markers and all old split places at once|Induction and local lifts|[OPEN] common positive numerator|Separates four tests from sufficiency|[OPEN] priority unchecked|
|C1–C2|[PROVED — PAPER] uniform upper bound|Fixed small interval, all entry denominators up to $Y$|All lengths, final root capped|Harmonic summation|[OPEN] uncontrolled last height|Quantifies finite termination cost|[OPEN] priority unchecked|
|C3|[PROVED — PAPER] exhaustive repair alternative|Positive ordinary starts with first root at least 11|Infinite repairs possible|Telescoping|[OPEN] finite repairs for some start|Would give a rational suffix|[OPEN] priority unchecked|

## 8. Stop decisions and the missing theorem

* **[PROVED — PAPER] STOP** replacing the all-orbit question by recurrence of one square class. A1 leaves both large exposed histories with changing classes and isolated low-exposure cuts.
* **[PROVED — PAPER] STOP** inferring finiteness from loss of over half the remaining budget, even supplemented only by the cubic gap, (11), and denominator products. B3 realizes their conjunction. Do not identify nearby B2 labels with exact global lifts.
* **[PROVED — PAPER] STOP** extending (20) to unbounded last roots by summing its growing upper bound. Do not substitute a moving finite-height exception for one fixed seed.
* **[PROVED — PAPER] STOP** treating a bounded integer defect, or continuing through exact hits by unit repairs, as evidence of a rational infinite sum. The sharp countermodel has defect one.

**[OPEN] Single missing theorem, counterexample direction.** Prove existence of one infinite ordinary greedy word with $n_0\ge8$ and one fixed positive integer $D$ such that $\limsup\Phi_i<1$ in (5). Equivalently, force eventual vanishing of the integral defects with the indicated nearest lifts. This is a precise reformulation, not a claimed reduction in difficulty. It would give one genuine nonterminating rational; a proof that every such word fails the test for every $D$ would instead prove termination. The unresolved step is compatibility of the small real lift with the entire prior integer history.

## 9. Reproduction

**[EXACT COMPUTATION]** From the laboratory root, assertions enabled:

~~~sh
python3 -B theory-exploration/round10/r10-X/verify_r10_x.py
~~~

**[EXACT COMPUTATION]** Observed exit status **0**, final line `[EXACT COMPUTATION] R10-X PASS`. The verifier uses the Python standard library, integer arithmetic and rational fractions only. It checks 6,999 positive cuts, 4,250 class tests and eight three-root decodings per defect mode; derives the two log vectors and slope; and tests three genuine pairs and three distinct matched integer blocks. In `verify_r10_x.py` the following are finite proxy variants: flooring a linearized CRT target (not nearest rounding at $c=3073$), preparing the entry from $b^*$ rather than targeting $T_0=1/10$, and checking tolerances on point estimates without propagating interval margins. Finite log checks use the alternating series through degree seven with next-term error, and integer ninth-root bracketing for $\delta$. The three-marker small-prime CRT control is separate from those large blocks and does not test growth. The joined finite blocks use a power-of-four starting scale, a squared preparation and a marker congruent to 2 modulo the preparation base. They test the matching inequalities and, in each block, eight two-root bridge choices against seven multipliers, not the arbitrary-gap induction. There are 17,898 shifted-denominator tests and 1,950 two-root terminal controls. None of these computations proves the asymptotic claims, an infinite rational orbit, or universal termination.

## Audit Revision Log (Post R10-RT-X)

B5 originally used the special coefficient $16$ twice for general B1. Both occurrences now use $Q^2$, with the specialization and multiplier stated separately. At $c=3073$ the exact target lies $[0.836,0.837)$ of a CRT step above the sampled value, so the nearest $y$ is larger by $8ax$. The finite checks retain this witness and distinguish the alternative entry and proxy tolerances from the construction.
