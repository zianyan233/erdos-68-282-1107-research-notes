<!--
SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
-->
# R8-X · Three squares modulo 3 and a four-square integer gap

**[PROVED — PAPER]** Count **states**, not subtractions. In the uncancelled \(H=1\) system, three consecutive square states force
\[
                  J_i/2\equiv 5\pmod {12};\qquad\text{four force }J_i/2\equiv5\pmod {24}.
\]
In particular **\(J_i=2\) is impossible**. The obstruction already modulo 3 is independent of size and of \(J_{i+1}\). There is no three-state CRT family with the requested data.

**[PROVED — PAPER]** For a fixed infinite positive rational orbit, if
\[
 \liminf_{i\to\infty}\frac{\log n_{i+1}}{\log n_i}\ \ge\ \frac{208}{125},
 \tag{1}
\]
then only finitely many starts of **four consecutive rational squares** are possible. In particular this excludes every all-square tail with eventual \(\mu_i\ge1\), for **every** \(Q\), and even with \(n_{i+1}=n_i^{5/3+o(1)}\) approaching from below. The proof allows arbitrary cancellations, varying \(J\), and both parities. The proof is a signed difference of two integers: its relative size is asymptotic to a positive ceiling correction, but its absolute size tends to zero.

**[OPEN]** This does not exclude infinitely many isolated square pairs at critical growth, all-square tails at unrestricted slower growth, or all infinite rational orbits.

Labels apply to the indicated statements and proofs. No Lean certification is claimed. The background used is [R7-X §§5.1–5.5](../../round7/r7-X/report.md). All arguments here are unconditional.

## 1. [PROVED — PAPER] Exact windows and role changes

Use the ordinary late rule \(n_i=\lceil r_i^{-1/2}\rceil,\ r_{i+1}=r_i-n_i^{-2}>0\). For reduced \(r_i=A_i/B_i\), let \(G_i=\gcd(A_i n_i^2-B_i,B_i n_i^2)\). Then
\[
 G_i A_{i+1}=A_i n_i^2-B_i,\qquad G_i B_{i+1}=B_i n_i^2.
 \tag{2}
\]
On squares write \(A_i=a_i^2,\ B_i=b_i^2\), positive roots. As in R7-X let \(g=(n,b),\ H=\gcd(an/g-b/g,an/g+b/g),\ u=\sqrt G/g\) at a square pair; \(Q_i=\sqrt{B_i}/n_i^{3/2}\) and \(\mu_i=n_{i+1}/n_i^{5/3}\). In this section take \(g=u=H=1\) on every edge in use. Write the first four roots as \(n,m,z,w\), the successive factor pairs as \((x,y),(X,Y),(Z,W)\), and the divisions as \(K,L,M\). A prime on a variable advances one state. Set \(s_i=J_i/2\), without assuming stabilization. The full three-edge array is
\[
\begin{array}{c|c|c|c|c|c}
h & a_h & b_h & n_h & (a_h n_h-b_h,\ a_h n_h+b_h) & 2s_h a_h\\ \hline
0&a&b&n&(x^2,y^2)&K^2+x^6\\
1&xy&bn&m&(X^2,Y^2)&L^2+X^6\\
2&XY&bnm&z&(Z^2,W^2)&M^2+Z^6\\
3&ZW&bnmz&w&(d_3,E_3)&\text{not required}
\end{array}
\]
Here and below indices \(0,1,\ldots\) are relative to the start. One must also impose
\[
\begin{aligned}
 K &=4axm-y^3,& Ky&=4aX^2-x^4,\\
 L &=4xyXz-Y^3,& LY&=4xyZ^2-X^4,\\
 M &=4XYZw-W^3,& MW&=4XYd_3-Z^4.
\end{aligned} \tag{3}
\]
In particular \(D'_0=X^2,\ D'_1=Z^2\); **do not** impose a fifth square to define \(d_3=ZWw-bnmz\). For four edges append \((U,V)\) with \((d_3,E_3)=(U^2,V^2)\), \(a_4=UV,\ b_4=bnmzw\) and the shifted (3). For two edges stop at \(XY,bnm,z\) and replace \(Z^2\) in (3) by \(XYz-bnm\).

Here is an equivalent generator of the integer constraints, including the size tests. For each edge use positive coprime odd \(x<y\), reduced \((a,b)\), and require
\[
\begin{gathered}
 n=(x^2+y^2)/(2a),\quad b=(y^2-x^2)/2,\quad
 a'=xy,\quad b'=bn=(y^4-x^4)/(4a),\\
 m=(y^3+K)/(4ax),\quad D'=(Ky+x^4)/(4a)=a'm-b',\quad
 s=(K^2+x^6)/(2a),\\
 0<x^2<a,\quad 0<D'<a',\quad m>n,\quad (b,n)=1.
 \tag{4}
\end{gathered}
\]
All quotients must be integral. Repeat with the **same** \(a',b',m,D'\). The initial root must be ordinary as well. Necessity follows by factoring \((an-b)(an+b)=a'^2\): the factors are coprime since \(an\) is odd, \(b\) even and \((an,b)=1\). For sufficiency, (4) gives the exact reduced subtraction and ceilings, so induction recovers every cut. The outgoing fraction is reduced because \((xy,bn)=1\), as seen from the two signed factors. Thus (4) with the overlap rule is a finite necessary-and-sufficient test, not a list of independently selectable congruences.

### 1.1 Divisions and prime-power tests

In addition to (3)–(4) one has
\[
\begin{aligned}
 nK^2 &= s x^2-4x^4 D'+8a(D')^2,\\
 s &=8ax^2m^2-4xy\,y^2m+a^2 n^3+3b^2 n,\\
 2s_1xy&=X^6+L^2,\qquad
 X^2[4s_1 x(K^2+x^6)-s_0 K X^4]
 =2s_0s_1x^5+s_0K L^2 .
\end{aligned} \tag{5}
\]
Square \(Ky\) for the first formula, expand \(K^2\) for the second, and eliminate \(y\) using (3) for the last. The last line applies when the next division exists. For \(s_0=s_1=1\) this includes the requested \(2xy=X^6+L^2\). Shift (5) once or twice to retain the length-three and length-four couplings, including \(2s_2XY=Z^6+M^2\).

For clarity, a complete modular test can use **undivided** equations. At each \(p^k\), loop over the residues of the columns, including the quotient variables; impose the two signed gaps, \(a'=xy,\ b'=bn,\ K=4axm-y^3,\ Ky=4aD'-x^4,\ 2as=K^2+x^6\), and the unit tests in (4). Keep the shared columns identical, with the same procedure for every appended edge. This describes all solutions of the displayed system modulo the modulus, not necessarily liftable ones. For a quotient \(N/D\) with known nonzero integer denominator, the exact test for residue \(t\bmod p^k\) is \(N-Dt\equiv0\bmod p^{k+v_p(D)}\); in particular never divide by 2 or a nonunit at unchanged precision. For any pair of entries the common prime exponent is the minimum of their orders, tested by simultaneous zero residues through the powers of \(p\). A required square of order \(v<k\) needs even \(v\) and a unit square modulo \(p^{k-v}\): Legendre sign \(+1\) for odd \(p\), or \(1\bmod 2^{\min(3,k-v)}\) for \(p=2\). These rules generate the tests also at coincident supports; the following are useful explicit eliminations.

* \((x,y)=(xy,abn)=(K,ax)=(s,Kx)=1\). Indeed \(x,y\) are units at primes of \(an\) or \(b\); \(K\equiv-y^3\bmod 4ax\). Both \(a,n\) have only primes \(1\bmod4\) by \(x^2+y^2=2an\); \(s\) is odd with the same support restriction by \(K^2+x^6=2as\). At the next edge \(x,y\) themselves have only such primes, since \(a'=xy\). This last inference is not valid for an isolated edge.
* For every \(h<t\), \(b_t=b_h\prod_{h\le j<t}n_j\). Thus all roots used on uncancelled edges are pairwise coprime, and \((a_t,b_t)=1\) excludes all older root primes. Consecutive \(a\)'s are coprime, in particular \((xy,XY)=1\). One must **not** freely cancel \(a\) against \(n\) or a future root. In full precision
\[
 a_t^2=a_h^2\prod_{h\le j<t} n_j^2-
 \sum_{h\le k<t} b_k^2\prod_{k<j<t} n_j^2.
\]
Modulo \(b_h^2\) only the first term remains; modulo \(n_h^2\) only the negative term at \(h\) remains. This gives the older and fresh square tests even across skipped intermediate indices.
* The following residues hold through the full indicated divisor, not just its radical. Write \(D'=X^2\) where available. Modulo \(x\), \(K=-y^3,\ 4aX^2=-y^4\); modulo \(y\), \(4aX^2=x^4\). The direct formula is \(X^2=xy m-bn\), hence \(X^2\equiv-bn\bmod xy\), \(Y^2\equiv bn\bmod xy\). Modulo \(x\), \(s y\equiv2K X^2\); cubing gives
\[
                 s^3\equiv 8K^2 L^2\pmod x
\]
by \(X^6\equiv-L^2\bmod x\). In particular \((x,L)=1\).
* Modulo \(a\) or \(n\), \(y^2=-x^2\); modulo \(a\), \(K=-y^3,\ Ky=-x^4\), and \(X^2=xy m+ x^2 n\) in residues. Modulo \(n\), \(X^2=Y^2=xy m,\ Ky=4axy m-x^4\); \(m\) is a unit there on the next uncancelled edge. Modulo \(|K|\), \(4aX^2=x^4,\ 2as=x^6,\ y^3=4axm\); thus \((K,X)=1\), and \(a,2s\) are quadratic residues at every prime of \(K\). Also \(\gcd(K,y)=\gcd(m,y)\) and \(\gcd(K,m)=\gcd(y^3,m)\). At primes of \(s\), \(K/x^3\) squares to \(-1\). These assertions follow directly from (3)–(4); the \(K\)-tests using \(X\) require the second edge.
* In a triple, at each \(p\mid xy\), the formulas for \(4aX^2\) give \((a/p)=1\) since \((-1/p)=1\); \(2an=x^2+y^2\) gives \((2n/p)=1\) (the **2** matters). Consequently the Jacobi symbols satisfy \((a/xy)=1,\ (n/xy)=(2/xy)\). Use reciprocity: \((xy/a)=(2/a)\), since \(y/x\) is a square root of \(-1\) at each \(p\mid a\), of Legendre sign \((-1)^{(p-1)/4}=(2/p)\). Thus \(a\equiv1\bmod8\). The same computation gives \((2/n)=(xy/n)=(2/xy)\), hence \(n\equiv xy\bmod8\) as both are \(1\bmod4\).

### 1.2 The small moduli and the triple obstruction

For one edge \(x,y,a,n,K,a'\) are odd, \(a,n\equiv1\bmod4,\ 4\mid b\), and the 2-order of \(b\) is preserved. For a triple also \(m,xy\equiv1\bmod4\), so \(x\equiv y\bmod4\). More explicitly, through modulus 16,
\[
\begin{aligned}
 K&\equiv4xm-y^3,\quad K^2\equiv y^6+8m,\quad
 b\equiv (y^2-x^2)/2,\quad n\equiv a^{-1}(x^2+b),\\
 X^2&\equiv xy m-bn,\quad Y^2\equiv xy m+bn,\\
 s&\equiv 8ax^2m^2-4xy^3m+4a^2n^3-3(xy)^2 n .
\end{aligned}
\]
Use \(x,y\bmod32\) for the halving. Reducing gives \(s\equiv n-4m\bmod8\), hence \(s\equiv1\bmod4\). In a triple \(s\equiv n-4\bmod8\); in four states the shifted reciprocity conclusion gives \(xy\equiv1\bmod8\), so \(n\equiv1\bmod8,\ 8\mid b,\ s\equiv n+4\bmod16\). For the last congruence use \(a,xy,n\equiv1\bmod8,\ m\equiv1\bmod4\) in the displayed polynomial. The distinction between an isolated pair and a triple matters even in the term \(4xm\).

**Modulo 3.** In a triple \(a'=xy\) is a primitive hypotenuse factor, so \(3\nmid xy\). Hence \(x^2=y^2=1,\ b=0\bmod3\). Now \(X^2+Y^2=2a'm\) and \(Y^2-X^2=2bn\) give \(X^2=Y^2=1\bmod3\): they coincide and cannot both vanish. Thus
\[
  Ky\equiv a-1,\qquad 2sa\equiv (a-1)^2+1\equiv a\pmod3
\]
since \(3\nmid a\). This gives \(s\equiv2\bmod3\), proving the asserted combined congruences. In particular no extension of the R7-X sharp \(H=1,J=2\) construction can meet the requested second uncancelled edge. In an asymptotic family, \(a^2/n\to16,\ m^3/n^5\to1\) and the next critical jump give \(s\to1\) by R7-X (18), hence \(s=1\) eventually. Alternatively \(K^3/x\to1024\) makes \(K^2=o(x^6)\) when \(x\to\infty\), with the same conclusion from \(x^2\sim2n^{1/6}\).

The obstruction is not simply a universal incompatibility of the modular equations for every \(s\). For \(s=5\) the diagonal assignment \(a=n=x=y=1,\ b=0,\ K=3\) at every column satisfies all polynomial equalities, primitive unit tests and split-support restrictions at every modulus. It fails the strict real inequalities. It is **not** a greedy witness.

## 2. [PROVED — PAPER] An exact signed four-state identity

We now restore arbitrary cancellations and both parities. Let \(i=0,1,2,3\) denote four consecutive square states with ordinary positive successors. Use
\[
 d_i=a_i n_i-b_i,\quad E_i=a_i n_i+b_i,\quad
 c_i=\gcd(\sqrt{d_i E_i},b_i n_i)=\sqrt{G_i}\quad(i=0,1,2).
\]
For edges \(0,1,2\), \(c_i a_{i+1}=\sqrt{d_i E_i}\), \(c_i b_{i+1}=b_i n_i\). Suppress \(i\) and use a prime for its successor. Define
\[
 t=\frac{4ac d'-d^2}{\sqrt E}=4a m\sqrt d-E^{3/2},\qquad
 j=\frac{t^2+d^3}{2a}
 =8ad m^2-4c a'E m+a^2n^3+3b^2 n.
 \tag{6}
\]
The second expression for \(t\) follows from \(4abn=E^2-d^2\); expanding gives the polynomial for \(j\), a **positive integer**. In R7-X notation \(f=gH,\ d=fx^2,\ E=fy^2,\ k=K/H=4axm-fy^3\), so
\[
 t=\sqrt f\,k,\qquad j=gJ/(2H),\qquad
 d^{3/2}t=f^2x^3k,\qquad \sqrt d\,t^3=f^2xk^3 .
\]
In particular \(j=s\) in §1. The last two quantities are integers even without rationality of \(\sqrt f\).

Set
\[
 U_i=t_i^2/d_i^3,\qquad V_i=d_i^2/(4a_i c_i d_{i+1}),\qquad
 R_i=1+(2a_i c_i d_{i+1}-d_i^2)/E_i^2.
\]
Then \(E_{i+1}=E_i^2R_i/(2a_i c_i)\). The two integers to compare are
\[
 P=c_0^3\sqrt{d_1}\,t_1^3,\qquad
 T=64j_2 c_1^2 d_0^{3/2}t_0 .
\]
For \(t_0\ne0\) the **exact** identity is
\[
 \boxed{\displaystyle
 \frac PT=\frac{(1-V_1)^3}{(1+U_2)R_0(1-V_0)} .}
 \tag{7}
\]
Indeed insert \(t_1=4a_1 c_1d_2(1-V_1)/\sqrt{E_1}\) and \(2a_2 j_2=d_2^3(1+U_2)\). Using \(c_1a_2=\sqrt{d_1 E_1},\ c_0a_1=\sqrt{d_0 E_0}\) leaves the factor \(2E_0^{3/2}d_1/(E_1 t_0)\) multiplying \((1-V_1)^3/(1+U_2)\). This is exactly (7). No approximation to a square root by a nearby integer is used.

### 2.1 The critical window alone

Suppose along arbitrarily large four-state windows \(c_i=H_i=1\) on the three edges, \(a_0^2/n\to Q^2\in(0,\infty)\) and the four successive growth ratios tend to 1 (the last jump controls the **error** at state 3, not a fifth square). By (2) and the ordinary ceilings \(a_i\sim Q\sqrt{n_i}\). Put \(e_i=d_i/a_i\); then \(e_i\sim n_i^{-1/3}/2\). Thus
\[
 d_i\sim(Q/2)n_i^{1/6},\quad E_i\sim 2Q n_i^{3/2},
 \quad V_i\sim \tfrac18 n_i^{-4/9},\quad
 U_i=O(n_i^{-4/9}),\quad R_i-1=o(V_i).
\]
For \(V_i\), divide \(d_i^2\) by \(4a_i d_{i+1}\); for \(U_i\) use (6). In particular \(V_1+U_2+|R_0-1|=o(V_0)\). Both integers are positive eventually and \(P/T=1+V_0+o(V_0)\), whereas \(T\asymp n^{5/18}\) by \(j_2\to Q^2/16,\ t_0\asymp n^{1/36}\). Thus \(0<P-T\asymp n^{-1/6}<1\), impossible. In the variables of §1 this compares **\(L^3 X\) with \(64s_2 x^3 K\)**. Even equality of the two integers is excluded by parity in this case. The signed argument will also work without that parity shortcut.

In particular raising \(Q=4\sqrt r\) cannot restore a four-state asymptotic family. For a triple with the critical limits the congruence requires \(r\equiv5\bmod12\), supported on split primes, and in four states \(r\equiv5\bmod24\) before (7) rules them out. **[OPEN]** Existence of unbounded critical triples for surviving larger \(r\) is not decided by these congruences.

### 2.2 Growth below \(5/3\), without any stabilization

Here is the proof of (1). Let \(\lambda=208/125,\ h=1/(\lambda-1)-1=42/83,\ u=3/2+h/3=277/166\). All \(o(1)\)'s allow the liminf in (1). By (2),
\[
 B_i\le B_0\prod_{j<i}n_j^2\le n_i^{2/(\lambda-1)+o(1)},
 \qquad a_i\le n_i^{h+o(1)}\quad\text{at square states}.
\]
Indeed for any small fixed \(\epsilon>0\) sum the backward geometric bound on \(\log n_j\) with ratio \(1/(\lambda-\epsilon)\) past a fixed cutoff, then send \(\epsilon\) to zero. The ceiling gives \(a_i/b_i\sim1/n_i\).

For any ordinary late step, \(e=n-r_i^{-1/2}\sim n^3/(2m^2)\) by subtraction since \(r_{i+1}\sim m^{-2}\) and \(m/n\to\infty\). On square edges, (6) gives exactly
\[
 2j=a^2 e\big[e^2+(4e'-e\sqrt{d/E})^2\big].
 \tag{8}
\]
This follows by dividing \(t\) by \(a\sqrt d\). Now \(e'\le n^{-\lambda(2\lambda-3)+o(1)}\) and \(\lambda(2\lambda-3)>2h/3\). Since \(j\ge1\), (8) implies \(e\ge n^{-2h/3-o(1)}\) (bound the bracket by a constant times \(\max(e,e')^2\)). Hence on each of the three edges
\[
 n^{\lambda-o(1)}\le m\le n^{u+o(1)}.
 \tag{9}
\]
Only the lower growth bound is required after the last square.

For \(V_0,V_1\) use \(ca'\sim a n^2/m\) and \(d=a e\) to get \(V_0\sim n^4 z^2/(8m^6)\) and its shift. Therefore
\[
 n^{l-o(1)}\le V_0\le n^{q+o(1)},\quad V_1\le n^{\lambda q+o(1)},\quad
 l=4+u(2\lambda-6)=-4759/10375,\quad
 q=4+\lambda(2u-6)=-4468/10375 .
\]
Also \(U=(4e'/e-\sqrt{d/E})^2\), with \(\sqrt{d/E}=O(n/m)\), so \(U_2\le n^{2\lambda^2(2h/3-\lambda(2\lambda-3))+o(1)}\); here \(1-\lambda<2h/3-\lambda(2\lambda-3)<0\). Finally \(|R_0-1|\ll (n/m)^4(1+1/V_0)\), from \(d/E\asymp(n/m)^2\). All three errors \(V_1,U_2,|R_0-1|\) are \(o(V_0)\), since \(\lambda q,\ 2\lambda^2(2h/3-\lambda(2\lambda-3)),\ 4(1-\lambda)-l\) are below \(l\). Thus \(P>T>0\) and \(P-T\sim P V_0\).

To bound the absolute gap, \(t_1\ll (a_1m)^{3/2} z^2/w^2\) by (6), since \(c_1d_2\asymp a_1m^2 z^2/w^2,\ E_1\asymp a_1m\). Hence
\[
\begin{aligned}
 P &\ll c_0^3 a_1^5 m^6 z^5/w^6
    \ll a_0^5 n^{10} m z^5/(c_0^2 w^6),\\
 P V_0 &\ll a_0^5 n^{14}z^7/(m^5w^6)
 \le n^{5h+14-5\lambda+\lambda^2(7-6\lambda)+o(1)} .
\end{aligned}
\]
The exponent is \(-8472676/162109375<0\); use \(7-6\lambda<0\) when bounding \(z\) from below. This contradicts the positive integer gap, proving (1). The fixed seed enters only through the height estimate. Arbitrarily chosen entry heights are not covered by (1); §2.1 instead used a local height hypothesis.

## 3. [PROVED — PAPER] What transfers beyond squares

### 3.1 The real identity versus the integer lattice

For **any** positive reduced rational states put \(\alpha=\sqrt A,\ \beta=\sqrt B,\ c=\sqrt G,\ d=\alpha n-\beta,\ E=\alpha n+\beta\). Then \(c\alpha'=\sqrt{d E},\ c\beta'=\beta n\), so the **real** equations (6)–(8), including the ratio (7) when defined, remain valid with \(\alpha,\beta\) for \(a,b\). In particular \(j>0\) is an algebraic integer; more precisely
\[
 j=8Anm^2+An^3+3Bn
    -8m^2\sqrt{AB}-4mn\sqrt{GAA'}-4m\sqrt{GBA'} .
 \tag{10}
\]
There is an exact criterion:
\[
       j\in\mathbb Q\quad\Longleftrightarrow\quad
       r,\ r'\in\mathbb Q^{\times2}.
\]
Indeed the radical classes in order are \(r,rr',r'\), by \(GB'=Bn^2\). Distinct positive squarefree radicals, including 1, are linearly independent over \(\mathbb Q\) (project onto sign characters in the multiquadratic field generated by the prime square roots). All nonrational coefficients have the same negative sign, even if classes coincide. Thus no cancellation can remove a nontrivial class. This locates a specific failure of the R7-X lower bound: the inequality \(j\ge1\) by integrality, not the real ceiling analysis.

A weaker unconditional replacement is \(j\gg(Bm^2/n)^{-(D-1)}\), with \(D=[\mathbb Q(\sqrt r,\sqrt{r'}):\mathbb Q]\le4\). The nonzero norm is integral, and all conjugates are \(O(Bm^2/n)\) by \(A\asymp B/n^2,\ \sqrt{GA'}=\sqrt{An^2-B}\le\sqrt A n\), \(m>n\). This is not a constant lattice spacing. In particular a fixed nonsquare class gives degree 2, not degree 1. For example \(81/6272=2(9/112)^2\) goes at \(9\) to \(2(17/1008)^2\) with root \(42\); the coefficient of \(\sqrt2\) in \(j\) is \(-7272384\). This example tests failure of rationality, not failure of every conceivable height bound.

### 3.2 Fixed or varying classes and prime support

Write \(A_i=S_i a_i^2,\ B_i=T_i b_i^2\) with coprime squarefree \(S_i,T_i\). The class representative is \(C_i=S_iT_i\). Equation (2) always gives
\[
 [G_i]=[T_iT_{i+1}],\qquad
 S_i(a_i n_i)^2-T_i b_i^2=G_i S_{i+1}a_{i+1}^2 .
\]
Brackets denote rational square class. Finite class lists, varying squarefree representatives of bounded radical, and representatives supported on one fixed finite prime set all give a finite list of possible \(S_i,T_i\). These are statements about the **class**, not the radical of the full numerator. For \(G_i=1\) throughout a suffix, \(T_i=T\) is fixed there, \(b_{i+1}=b_i n_i\) and the roots are pairwise coprime. For a prime power \(p^e\parallel n_i\) and later state \(t\), (2) gives
\[
 S_t a_t^2\equiv -T\left(b_i\prod_{i<j<t}n_j\right)^2\pmod{p^{2e}} .
\]
All factors are units at \(p\); in particular \(-C_t\) must be a unit square modulo \(p^{2e}\). Thus a recurrent finite list requires the simultaneous signs \((-C/p)=1\) for every recurring class at every odd late root prime, and the corresponding 2-adic test of §1.1. This is stronger than choosing one favorable class per prime. It does not force \(p\equiv1\bmod4\) unless the signs imply it.

When \(T=S_i=1\) but the outgoing class is \(S_{i+1}=C\) and \(G_i=1\), the positive coprime factors \((an\pm b)/H\) split as \(C_- x^2,C_+ y^2\) with \(C_- C_+=C\) by unique factorization. Here \(H=(an-b,an+b)\in\{1,2\}\); one cannot infer the primitive hypotenuse parity from a nonsquare product. The next error now involves \(\sqrt C\). When the incoming class is nonsquare even the signed factors are generally not rational integers. The old polynomial quantization cannot just be divided by a class constant, by (10).

There is also a direct transfer of the **two sides** of (7), not just their ratio. Put \(F=4\alpha m,\ v=\sqrt{dE}=c\alpha'\). Then
\[
 d^{3/2}t=F d^2-dE v,\qquad
 \sqrt d\,t^3=F^3 d^2-3F^2 dE v+3F dE^3-E^4 v .
\]
Indeed \(t=F\sqrt d-E\sqrt E\). Thus \(P,T\) are algebraic integers without needing any new nested radicals. For a fixed finite prime set \(\mathcal S\) supporting the four squarefree classes, they lie in the fixed field \(\mathbb Q(\sqrt p:p\in\mathcal S)\): the supports of the squarefree parts of \(A_i,B_i,G_i\) on the three edges are contained in \(\mathcal S\) by (2). If \(\Delta=P-T\ne0\) in a field of degree \(D_*\) and the other conjugates have absolute value at most \(M\ge1\), one gets \(|\Delta|\ge M^{1-D_*}\) by the norm. The sign estimate from (7) is real, whereas this spacing depends on heights in **other** embeddings. Degree bounded independently of the window does not make \(M\) bounded. This explains why the final step \(0<P-T<1\) is special to the integer version.

**[OPEN]** Neither the sharp constant 16 nor the four-state exclusion is proved here for arbitrary finite nonsquare class lists. Without square classes the universal statements are (2), the real identities, the norm bound, and the height product below; no integer gap for general rational traces is claimed.

## 4. [PROVED — PAPER] Quantifiers for recurrent pairs

For every rational trace \(Q_i=\sqrt{B_i}/n_i^{3/2}\) obeys
\[
 Q_t=Q_s\prod_{s\le j<t}G_j^{-1/2}\mu_j^{-3/2},\qquad
 \mu_j=n_{j+1}/n_j^{5/3}.
\]
With eventual \(\mu_i\ge1\), infinitely many square pairs imply \(Q_i\ge4-o(1)\) along their starts by R7-X Theorem 3. Monotonicity then forces \(Q_i\to Q\ge4,\ G_i=1\) eventually and \(\sum\log\mu_i<\infty\) on that suffix. The same stabilization of \(G_i\) follows for general rational states if a positive lower bound on \(Q_i\) is independently available; finite classes alone have not supplied one. With recurrent squares, every earlier denominator on the uncancelled suffix is square, and §3.2 forces odd split roots in the recurrent-square case.

* For recurrent pairs with odd \(b_i\) the R7-X \(H=2\) spacing persists: \(A_{j+1}\equiv A_j-1\bmod8\) and starts have \(A_j\equiv1\bmod8\). In particular no late triple.
* For even \(b_i\), \(s_i\to Q^2/16\) **on the pairs** by (8); the integers stabilize. If this value is 1, or fails §1's triple conditions, there are only finitely many triples. If there are infinitely many triples, the value must be \(5\bmod12\) with split support. In all cases four-state starts are finite by §2. If \(3\mid b_i\) and \(s_i=1\) at a late pair, \(x^2=y^2=1\bmod3\) and the same modulo-3 proof excludes \(D'=1\bmod3\); since \(3\nmid m a'\), it forces \(D'=2\bmod3\). If \(3\nmid b_i\), (2) instead gives \(A_{j+1}=A_j-1\bmod3\), so starts lie in one residue class modulo 3 since \(3\nmid a\).
* A fixed multiplicative gain over \(n_i^{5/3}\) infinitely often under eventual \(\mu_i\ge1\) precludes recurrent pairs by the product. **[OPEN]** In the remaining critical regime, nonadjacent pairs need not provide the three linked divisions in (7). Their exclusion is unresolved. An unrestricted all-square tail would have to violate (1); the argument does not rule out such slower growth. No conclusion excluding all infinite rational orbits follows.

## 5. [EXACT COMPUTATION] Reproduction

From the lab root, with assertions enabled:

~~~sh
python3 -B theory-exploration/round8/r8-X/verify_r8_x.py
~~~

Exit 0. The scan uses odd \(3\le a<200,\ 4\le n<150,\ 1\le d<a,\ (a,d)=1\). It retains square successors with nonzero next error. It checks the divisions, the normalized \(H=2\) scaling in (6), and isolated-pair congruences, without assuming that the next root splits. There are **1,974 pairs, 33 with a third square**, and six observed types \((H,g>1,c>g)\); none of those 33 has two uncancelled \(H=1\) edges. These counts are not the proof of the triple obstruction. For the R7-X §5.3 \(H=1\) family, \(t=7,11,\ldots,199\), all **49** realized pairs have \(s=1\) and a nonsquare third state.

A positive control for the algebra of (7), **not** for critical growth, is the actual four-state run with square roots of remainders
\[
 \frac{421}{22680},\quad\frac{29}{22680},\quad
 \frac{41}{657720},\quad\frac{811}{5275572120}.
\]
The roots are \(54,783,16042,6505022\), cancellations \(c_0,c_1,c_2=54,27,2\), and \(P-T=-110772988083720\). The script checks (7) by rational equality. This sign is not the eventual sign in §2.2.

For the modular projection a vertex is \((a,b,n)\), an edge to \((A,bn,m)\) requires primitive input, unit \(n,m\), both signed gaps square at both ends, \(A^2=(an-b)(an+b)\), and the label \(s\) from (5). Here \(A\) is a temporary name for \(a'\), not the reduced numerator. At 2 impose \(a,A,n,m\equiv1\bmod4,\ b\equiv0\bmod4\) at available precision. Repeatedly remove vertices with no possible continuation of the **same label**. One, two and three graph edges test two, three and four consecutive factor columns, respectively. This is only a necessary projection (for odd \(p\), only on windows avoiding \(p\) in their roots); no lifting or global existence is inferred.

| modulus | one edge: \(s\) | two edges | three edges |
|---|---|---|---|
| 2 | 1 | 1 | 1 |
| 4 | 1 | 1 | 1 |
| 8 | 1,5 | 1,5 | 1,5 |
| 16 | 1,5,9,13 | 5,13 | 5,13 |
| 3 | 2 | 2 | 2 |
| 9 | 2,5,8 | 2,5,8 | 2,5,8 |
| 5 | 0,1,2,3,4 | 0,2,3 | 0,2,3 |
| 7 | 1–6 | 1–6 | 1–6 |

The remaining checks verify the class-2 calculation of §3 and the exact rational exponents in §2.2. They do not certify an asymptotic theorem by finite search.
