# 02 · Sublinear denominators and two different failures of A2

Labels apply throughout their sections. $B$ denotes the ordinary reduced
denominator, not the counting scale $\mathcal B$ of note 03.

## [PROVED] Conventions

A word of increasing integer roots $x_i\ge2$ with tails
$r_i=\sum_{m\ge i}x_m^{-2}$ is greedy exactly when
$x_i^{-2}\le r_i<(x_i-1)^{-2}$. The left equality is allowed and the
right equality is not. The available gap times $x_i^3$ tends to $2$.
For $r=a/B$ reduced, $M(r)=\prod_{p\mid B}p^{\lceil v_p(B)/2\rceil}$
is the least positive $m$ with $m^2r$ integral and divides every such
$m$. In particular $M\ge\sqrt B$. These are terminating inputs in
their own right; no reachability from a prescribed earlier input is assumed.

## [PROVED] Twice-cubic Chebyshev family

Start with $(t,u)=(5,1)$, iterate $(51t+260u,10t+51u)$, and set
\[
 d=4t^2+3,\quad z=td,\quad L=4z^2+3,\quad b=zL,\qquad
 g=2u(4t^2+1)(4z^2+1).
\]
Multiplication by $51+10\sqrt{26}$ of norm $1$ preserves
$t^2-26u^2=-1$ and strictly increases both positive coordinates.
Twice applying $[x(4x^2+3)]^2+1=(x^2+1)(4x^2+1)^2$ gives
$2(b^2+1)=13g^2$. For $(d,6z,g,gb)$ the last two terms sum to
$13/(2b^2)$, and the total is $P/(36b^2)$ with
\[
 P=(36t^2+1)L^2+234=(9d-26)L^2+234.
\]
Since $L\equiv3\bmod d^2$, $P\equiv81d\bmod d^2$. Also
$P\equiv243\bmod t$ and $P\equiv234\bmod L$. Consequently
\[
 d\mid\gcd(P,36b^2),\qquad
 \gcd(P,36b^2)\le36\cdot243^2\cdot81d\cdot234^2.
\]
Indeed $\gcd(P,d^2)=d\gcd(81,d)$, and
$\gcd(P,ab)\le\gcd(P,a)\gcd(P,b)$ and
$\gcd(P,a^2)\le\gcd(P,a)^2$ hold valuation by valuation.
No pairwise coprimality was used.

The root orders are $t^2,t^3,t^9,t^{18}$. For the first choice the
tail times $d^3$ tends to $1/9$ since $d^3/(36z^2)=d/(36t^2)$
and $d^3/b^2\to0$; the next two scaled tails tend to zero by the
orders above. In fact every member is greedy. For $x\ge2$ the scaled
gap $x(2x-1)/(x-1)^2$ exceeds two. Here $z\ge515$,
$g>b/3>6z$, $g<b$ and
\[
 (6z)^3r_3=1404z/L^2<88/z^3<1,\qquad
 d^3r_2<d/(36t^2)+1<2,\qquad g^3r_4=g/b^2<1.
\]
With $N=gb$ we obtain
\[
 B\asymp b^2/d\asymp N^{8/9},\qquad
 N^{4/9}\ll M_1\le6b\ll N^{1/2}.
\]
If $19^2\mid d$, then $19\mid b$ and $M_1\mid6b/19$, since
$P/19^2$ is integral. This refutes the exact formula $M_1=6b$,
not comparability by constant factors.

## [EXACT COMPUTATION] Witness (seed counted as member one)

After 28 recurrences, member 29 has
\[
 t=876768728709462987643125734145262226733982861942779707285,
 \qquad d\bmod361=0,\quad \gcd(P,36b^2)=d .
\]
The script verifies all four intervals for members 1–29, and directly
tests the smaller square multiplier. For member one $B=104335256760414300$.

## [PROVED] Quintic family and the corrected residue

For positive integer $s$ write
\[
 v=16s^4+12s^2+1,\quad f=16s^4+20s^2+5,\quad b=sf,\quad
 A=9s^4+9s^2+1 .
\]
Expanding the fifth power of $s+\sqrt{s^2+1}$ gives
$b+v\sqrt{s^2+1}$ of norm $-1$. Thus $b^2+1=(s^2+1)v^2$.
The word $(v,3sb,bv)$ has
\[
 r_2=\frac{v^2+9s^2}{(3sbv)^2},\qquad
 r_1=\frac{9s^2(b^2+1)+v^2}{(3sbv)^2}=\frac{A}{(3sb)^2}.
\]
We have $(v,b)=1$ by the identity, $(v,s)=1$, and
$v\equiv1+s^4\ne0\bmod3$. Also $(A,3s)=1$. If $p\mid(A,f)$,
put $x=s^2$. Then $9f-16A=36x+29$, so $p\nmid36$ and substitution
into $36^2 A$ gives $9\cdot29^2-9\cdot29\cdot36+36^2=-531=-9\cdot59$.
The forced class is **$x=50\bmod59$, not $30$**. It is not a square:
$50=2\cdot5^2$ and $50^{29}\equiv-1\bmod59$ (successive squaring,
or $2^{10}\equiv21,\ 2^{20}\equiv28,\ 2^9\equiv40\bmod59$).
Hence $(A,3sb)=1$. The second numerator is coprime to $3sv$
by $(v,3s)=1$, and to $b$ because it equals
$Av^2-(3sb)^2$. Thus $M_1=3sb$ and $M_2=3sbv$ exactly.
In the coordinates of note 03, $d_1=u_1=v_2=1$, $v_1=v$,
$d_2=b,\ u_2=3s,\ e_1=3sb,\ e_2=v$.

Successive ratios $x_{i+1}/x_i^{3/2}$ tend to $3/4$ and
$256/48^{3/2}$ respectively, both greater than $1/\sqrt2$.
Since $x_2/x_3\to0$, the scaled first tail tends to $(3/4)^{-2}<2$;
the second tends to $48^3/256^2<2$. In fact the roots increase for every
$s\ge1$ since $f>v$ and $v>3s$. Putting $x=s^2\ge1$, the two
strict scaled-tail tests $v^3r_2<2$ and $(3sb)^3r_3<2$ follow from
\[
\begin{aligned}
18x^2 f^2-v^3-9xv
 &=512x^6+2304x^5+2400x^4+576x^3-138x^2-45x-1>0,\\
2v^2-27x^2 f&=80x^4+228x^3+217x^2+48x+2>0.
\end{aligned}
\]
In the first line the positive cubic alone dominates all negative
terms. The exponents of $(x_1,x_2,N,M_1)$ are $(4,6,9,6)$.

## [PROVED] Coupled-$t$ A2: local loss versus summation loss

Use the step coordinates of note 03. Put $g=(d_1v_1,d_2u_2)$,
$\alpha=d_1v_1/g,\ \beta=d_2u_2/g$. The splice forces
$e_2=\alpha t,\ e_1=\beta t$. With $C=\beta^2v_2^2+\alpha^2u_1^2$,
\[
 v_2^2\mid\alpha^2t^2+u_2^2,\qquad
 v_1^2 v_2^2\mid Ct^2+u_1^2u_2^2.
\]
At a shared prime of $v_1,v_2$, $\alpha,u_1,u_2,t$ are units,
and so is $C$. The second relation keeps both valuations in full.
Even $v_2$ is impossible by reduction modulo four. At a prime of
$v_2$ alone use the first relation. At $p\mid v_1$, $p\nmid v_2$,
write $a=v_p(v_1)$ and $b=v_p(u_2)$; $t,u_1$ are units. If $b<a$,
$v_p(C)=2b$, so after dividing by $p^{2b}$ the new modulus is
$p^{2(a-b)}$ with unit bases; if $b\ge a$, no digits are guaranteed.
Thus $J=(v_1,u_2)$ costs a factor $J^2$ in the modulus, leaving
$(v_1v_2/J)^2$ and subpolynomially many classes by note 03.

For $(d_1,d_2,u_1,u_2,v_1,v_2)=(1,7,1,5,5,1)$ we have
$g=J=5,\alpha=1,\beta=7$, so $25\mid50t^2+25$ is automatic.
The roots are $(5,35,7t)$ and the first two numerators over the
candidate squares $(7t)^2,(35t)^2$ are $2t^2+1,t^2+25$.
This is a local degeneracy, not by itself a refutation of a bound
with an unspecified asymptotic constant.

## [EXACT COMPUTATION] Genuine cross-prime orbits

| $t$ | roots | $(A_1,M_1)$ | $(A_2,M_2)$ |
|---:|---|---|---|
|31|5,35,217|1923,217|986,1085|
|32|5,35,224|2049,224|1049,1120|
|33|5,35,231|2179,231|1114,1155|

All intervals and numerator–denominator coprimalities pass. The same
script checks $1\le s\le500$ for the quintic and enumerates the
common residue of the two polynomials modulo 59.

## [PROVED] A dyadic sum actually contradicts the old estimate

The proposed bound was
\[
 N^\epsilon\left(\frac{N U_1 U_2}{G V_1^2 V_2^2}
       +\frac{D_1D_2U_1U_2V_1V_2}{G^2}\right)
\]
up to a fixed constant, for $g\asymp G$. A fixed-$g$ saving $g^{-2}$
sums to order $G^{-1}$, not $G^{-2}$.

For abundance of primes one can use note 01 and the following elementary
upper bound. For integers $m$, every prime in $(m,2m]$ divides
$\binom{2m}m\le4^m$. Summing the log bound at powers of two gives
$\sum_{p\le x}\log p\le4x\log2$. Splitting at $\sqrt x$ yields
$\pi(x)\le\sqrt x+8x\log2/\log x$. Hence $(X,128X]$ contains
$\gg X/\log X$ primes for large $X$.

Take distinct ordered primes $c,k$ in this interval and integers
$X^2\le t<2X^2$ (integer $X$). Put
\[
 (x_1,x_2,N)=(c,ck,ckt),\quad d_1=c,\ d_2=ck,\quad
 u_1=u_2=v_1=v_2=1,\quad e_1=kt,\ e_2=t,\quad g=c .
\]
Both scaled tails are $O(X^{-1})$ or smaller, so greediness holds
uniformly eventually. Over the common square $(ckt)^2$ the numerators
are $A_2=t^2+1$ and $A_1=(k^2+1)t^2+1$. Both are coprime to $t$.
At each of $c,k$ exclude at most four classes for their zeros
(a vanishing leading coefficient leaves constant one). This removes
at most $8(X+1)$ integers per pair. The surviving denominators are
minimal and yield the stated coordinates. The roots recover $c,k,t$,
so we have $\gg X^4/(\log X)^2$ distinct words. All scales vary by
fixed factors; pigeonholing the bounded number of simultaneous dyadic
boxes retains this order in one box. There $N\asymp X^4$, $G\asymp X$,
$D_1\asymp X,D_2\asymp X^2$, so the proposed estimate is
$O(X^{3+4\epsilon})$, impossible for any fixed $0<\epsilon<1/4$.
Here $J=1$: repairing only the local loss cannot suffice.

## [EXACT COMPUTATION] Reproduction

Run `python3 -B scripts/verify_families.py`. The narrower finite sample
$c,k\in[16,32)$ gives 4,536 accepted words for $256\le t<512$.
