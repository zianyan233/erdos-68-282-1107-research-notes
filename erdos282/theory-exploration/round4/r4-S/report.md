<!-- SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude -->
<!-- Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved. -->

# R4-S · Which short representatives are occupied?

**[OPEN] Complete four-root verdict.** Neither a power saving nor an integer
counterfamily is proved for either requested profile. The obstruction below
is sharp for the *first transfer*, not for complete words. The sufficient
test below concerns a centered pair count for roots of minus one modulo
squares. I do not have its required cancellation. **No xhigh upgrade for
the full claim on this evidence.**

**[PROVED — PAPER]** Two different projections locate the gap. Counting
from the front costs $Y^{1-x+b+o(1)}$, and even squarefree second
numerators and exact minimal clearers saturate that price before imposing
termination. Counting from the back gives an area term strictly below
$Y$ on both profiles, **plus** an explicit fluctuation term. The latter
counts possible concentration at all the relevant rational directions at
once. It cannot be discarded on the basis of the area calculation.
Labels govern their paragraphs, displays and associated tables.

## 1. Scales and the exact object

**[PROVED — PAPER]** As in [R3-S §§1–4](../../round3/r3-S/report.md),
count words, not choices of prime roots or lifts. Use $Y$-exponents:
a quantity of log $r$ has size $Y^{r+o(1)}$; the estimates apply uniformly
to fixed-factor boxes, also with subpower changes in endpoints. A zero
log costs $Y^{o(1)}$ choices, not necessarily one. Write
\[
 s\in\{1/2,17/32\},\quad x=1-s,\quad h=1+x,\qquad
 (w,y,c,z)=\frac h{57347611}(45480882,65711170,2510153,54837458).
\]
These are the nonzero entries of the [R2-A §5](../../round2/r2-A/report.md)
vector $(0,45480882,65711170,0,0,0,2510153,0,0,54837458,0,0)$.
Put $\theta_*=57347611/166029510$, $p=w+z$, $n=h/\theta_*=p+y$,
$b=2(h-w)$. The root logs are $(x,w,c+y,n)$; the minimal clearer logs
are $(1,h,h+w,n)$ and the numerator logs $(2s,b,2(p-y),0)$.
In particular $3w=2(c+y)$; a scale comparison does not settle the strict
cell there.

**[PROVED — PAPER]** For $P=x_1$ and $N=x_4$ put
$L_0=\operatorname{lcm}(P,x_2,x_3)$, $T_0=(L_0,N)$ and $a=N/T_0$.
Require $Y\le a\le2Y$, $(a,L_0/T_0)=1$. At **each** cut use
\[
 r_i=\sum_{j\ge i}x_j^{-2}=A_i/M_i^2,\qquad
 x_i^{-2}\le r_i<(x_i-1)^{-2},\qquad
 \ell\mid M_i\Longrightarrow \ell^2\nmid A_i\quad(\ell\text{ prime}).
\]
Roots are strictly increasing integers at least two. For reconstruction
put $C_i=M_i/a$, $H_i=C_i^2\sum_{i\le j<4}x_j^{-2}=h_i/D_i$ reduced,
$J_i=(C_i/T_0)^2$. Require $C_i\mid L_0$, $C_4=T_0$,
$D_i=(T_0/(T_0,C_i))^2$, $(a,D_i)=1$, $D_iJ_i$ integral and
\[
 h_i a^2+D_iJ_i=0\bmod D_i,\qquad A_i=H_i a^2+J_i.
 \tag{1}
\]
At any prime where $N$ exceeds $L_0$ in order, the terminal alone
forces its order in every clearer. Else $a$ is a unit and the two
summands for $A_i$ must have matching denominator orders if nonintegral.
This gives the stated tests and $\operatorname{lcm}D_i=(N/\gcd_i M_i)^2$.
Conversely the rows evaluated on the very same integer, minimality and
the cells reconstruct the word by subtraction. No independent choice of
a residue representative at a later cut is permitted.

**[PROVED — PAPER]** In the notation of [03 §§1,4](../../../notes/03-double-transfer-bound.md)
write $M_i=d_ie_iu_i$, $M_{i+1}=d_ie_iv_i$, $x_i=d_iu_iv_i$,
$b_i=d_i u_i^2$. Here $u_i,v_i$ are the two clearers divided by their
gcd. The maximal valuation among the two clearers and the root occurs
at least twice by clearing the difference of the rationals. This yields
the integral factors, $(u_i,v_i)=(e_i,u_iv_i)=(A_{i+1},v_i)=1$ and
\[
 A_iv_i^2=e_i^2+A_{i+1}u_i^2,\quad b_iM_{i+1}=M_ix_i,\quad
 A_i x_i^4-b_i^2A_{i+1}(x_i^2+x_{i+1}^2)+(b_i b_{i+1})^2 A_{i+2}=0.
 \tag{2}
\]
The last equality eliminates $M_i^2$ using two consecutive steps.
It is not an additional independent congruence.

**[PROVED — PAPER]** An exact forward enumeration, important for the
meaning of our first bound, chooses $d_1,u_1,v_1,e_1,B=A_2$ subject to
(2) at cut one, hence fixes $M_2=d_1 e_1 v_1$ and $A_1$. For a positive
tail $A/M^2$ take $q=1+\lfloor\sqrt{(M^2-1)/A}\rfloor$ and replace
$(A,M)$ by $(Aq^2-M^2,Mq)$. This is the ceiling of $M/\sqrt A$
including exact equality. Stop only at zero; here require exactly three
further digits after $P$. Recompute minimal coordinates from the word,
compare with the proposed ones, and impose (1), (2), all sizes, units,
ordering and cells. These two directions give an exact test without a
precision tolerance. Projections used for upper bounds below may admit
extra points; they do not redefine the accepted set.

## 2. A sharp limit to first-cut counting

**[PROVED — PAPER] Proposition 1.** For any allowed set $\mathcal B$
of second numerators and any allowed set $\mathcal P$ of first roots,
\[
 \#\text{words}\ \le Y^{o(1)}|\mathcal P|\,|\mathcal B|
                   (1+Y^{1-2x}). \tag{3}
\]
Indeed, split each paid $P=d_1 u_1 v_1$ by divisors. For each $B$ the
unit congruence $e_1^2=-Bu_1^2\bmod v_1^2$ has at most
$4\cdot2^{\omega(v_1)}$ roots by odd-prime lifting and the at-most-four
unit roots at two. Count $e_1$ in its actual range and apply the
deterministic continuation above. All divisor powers of fixed order at
polynomial heights are $Y^{o(1)}$ (bound $j+1$ by $\ell^{\epsilon j}$
at large primes, treating the finitely many small primes separately).
Thus for the complete slice the upper exponent is
$\lambda=x+b+[1-2x]_+=1-x+b$. In particular the second profile pays
an extra $1/16$ for the length of the progression.

**[PROVED — PAPER] Sharpness before termination.** There are
$Y^{\lambda-o(1)}$ distinct first-transfer states with actual short
$M_1=a\in[Y,2Y]$, $P=KU$ with $(K,U)=1$ of logs $c,x-c$, all
primes of $P$ split in the sum-of-two-squares sense, $d_1=u_1=1$,
squarefree $B$, both minimal clearers, and the first strict choice.
Their next greedy root has log $w$. Here $a$ denotes the proposed
first clearer; its identification with the terminal multiplier is
**not** proved for these partial states.

**[PROVED — PAPER]** To see abundance of $P$, take $K$ and $U$ to
be norms $m^2+l^2$ of primitive pairs of opposite parity in fixed
positive rectangles of side comparable to the square root of the desired
scale. Choose size constants so $P^2\le Y/2$ also at $x=1/2$.
For $K$ take odd $m$ and even $l$ coprime to $m$; for $U$ require in
addition $(m,K)=1$, $(m^2+l^2,K)=1$. In the latter rectangle of side
scale $S$, inclusion-exclusion gives $\gg S Y^{-o(1)}$ choices of
odd $m$ coprime to $K$ (error $O(2^{\omega(K)})$). For each such
$m$, exclude zero at odd primes of $m$ and at most two classes at
each prime of $K$ for even $l$. The density is $\gg Y^{-o(1)}$,
since each odd-prime factor is at least $1/3$, and the error is
$O(3^{\omega(Km)})$ by CRT. The same proof with no exclusions from
$K$ constructs $K$ itself. Every prime of either odd norm admits a
square root of minus one by primitivity. A norm has at most $4\tau$
representations by factoring in the Euclidean Gaussian ring, and $P$
has divisor-many splits. This yields $Y^{x-o(1)}$ distinct $P$.

**[PROVED — PAPER]** For each such odd $P$, let $g_P(B)$ count the
unit roots of $r^2=-B\bmod P^2$. It is periodic in $B$ with period
**$P$**, since each unit root modulo $P$ has exactly one lift modulo
$P^2$ for every such right side. Its sum over a period is $\varphi(P)$
and its maximum is $Y^{o(1)}$. With $H=Y^b$, the weighted count of
squarefree $B\in[H,2H)$ is
\[
 \sum_B \mu^2(B)g_P(B)=
 H\frac{\varphi(P)}P\prod_{\ell\nmid P}(1-\ell^{-2})
 +O\big(Y^{o(1)}(P D+H/D)\big) \tag{4}
\]
for an integer $1\le D\le\sqrt H$. Expand by square divisors $r^2$.
Terms with $(r,P)>1$ vanish. For $r\le D$ coprime to $P$ the sequence
$g_P(r^2 j)$ has the same period sum, with incomplete-period error
$O(P Y^{o(1)})$. The tail is bounded by summing $2H/r^2$ times the
maximum weight; extending the main term costs $O(H/D)$. Take
$D=\lfloor(H/P)^{1/2}\rfloor$ since $b>x$ on both profiles. The
product is bounded below by a positive constant and
$\varphi(P)/P\ge2^{-\omega(P)}$. This proves a lower bound $H Y^{-o(1)}$.

**[PROVED — PAPER]** Each of these roots supplies $\gg Y/P^2$
values of $a$ in the interval. Set $A_1=(a^2+B)/P^2$, $M_2=aP$.
Squarefreeness of $B$ proves minimality at $M_2$; a prime of $a$
whose square divides $A_1$ would have square dividing $B$ as well.
The first tail after subtraction is $B/(aP)^2$ and its product with
$P^3$ is $PB/a^2=o(1)$, inside the strictly available scaled gap
$P(2P-1)/(P-1)^2>2$. The next ceiling has size $aP/\sqrt B$ up to
one. The count now matches (3) in exponent. Nothing here proves that
this ceiling has the required splice, much less that the next two
steps terminate. In particular (4) is not a lower bound for occupied
full-chain classes.

**[PROVED — PAPER] Variable-prefix saving.** Restrict only the squarefree
part $d$ in $B=dj^2$ to $d\le Y^{7/25}$. Summing
$O(Y^{b/2+o(1)}d^{-1/2})$ gives an exponent at most $(b+7/25)/2$
for $|\mathcal B|$. Thus (3) costs $1-x+(b+7/25)/2<49/50$
on both profiles, with *all* first roots paid. This does not cover
the squarefree $B$ of the lower construction.

## 3. A backward projection and a common-occupancy inequality

**[PROVED — PAPER]** Restart the splice on cuts 2 and 3, not 1 and 2.
Use $u=u_2$, $V=v_3$,
$J=(v_2,u_3)$, $R=(v_2/J,d_3)$, $H=(u_3/J,d_2)$,
$L=(d_2/H,d_3/R)$, so
\[
 v_2=JRW,\quad u_3=JHK,\quad d_2=HLD,\quad d_3=RLE,\qquad
 e_2=EKt,\quad e_3=DWt .
\]
Here $R$ is a factor. The last equalities follow from
$d_2e_2v_2=d_3e_3u_3$ after cancelling the gcd as in 03 §4.
Of the eleven splice factors $(J,W,V,R,D,E,K,u,H,t,L)$, only
$W,V,K,t$ have nonzero logs. In particular
\[
 X=DWt,\quad T=JHK,\quad X^2+T^2=A_3 V^2,\quad
 (X,T)=(XT,V)=1,\quad M_2=HLDEKtu. \tag{5}
\]
The $T$ here is not $T_0$ in (1). Also require the splice's unit sums
$J^2\mid(EKV)^2+(DuW)^2$, $W^2\mid(EtV)^2+(HuJ)^2$,
$(J,W)=(J,V)=(W,V)=1$ and $B(JRW)^2=(EKt)^2+u^2 A_3$.
They follow by the two transfers (03 (7)–(9)); the verifier tests
the units too.

**[PROVED — PAPER] No free prefix.** Each primitive triple $(V,X,T)$
in (5) costs only $Y^{o(1)}$ possible words: split $X,T$ by divisors,
enumerate $R,L,E,u$ at their actual subpower costs, then reconstruct
$M_2$ and the three suffix roots
\[
 HLDuJRW,\qquad RLEJHKV,\qquad RLEDWtV.
\]
Now **split $M_2=d_1e_1v_1$** by divisors, pay for $u_1$ at its
subpower scale, and recover $P,M_1,A_1$ using (2). Retain precisely the
checks in §1. This explains why a bound on (5) alone would suffice
here. For fixed $V$ and a unit root $i^2=-1\bmod V^2$, two primitive
pairs with $X\equiv iT\bmod V^2$ have determinant divisible by $V^2$.
Its magnitude is $<V^2$ at large height since $p+c<2y$.
They coincide. This only gives exponent $y>1$ without occupancy.
It **does** give $y/2<87/100$ if $V=m^2+1$ with freely varying $m$,
with no norm condition on $W$ or restriction on the prefix. This
special saving uses the elementary slope count, not the estimate below.

### 3.1 A general finite inequality

**[PROVED — PAPER] Proposition 2.** Take any multiset of $N_r$ points
$\alpha$ on $\mathbb R/\mathbb Z$ and a set of $R_c$ centers $f$ at
mutual circular distances $>2\rho$, $0<4\rho\le1/2$. Write
$L(t)=\#\{\alpha:\|\alpha-t\|\le2\rho\}$ and
\[
 \mathcal E_\rho=\frac1{2\rho}\int_0^1(L(t)-4\rho N_r)^2\,dt
 =\frac{\sum_{\alpha,\beta}(4\rho-\|\alpha-\beta\|)_+
            -(4\rho N_r)^2}{2\rho}. \tag{6}
\]
For every **common** translation $\xi$, the number $I(\xi)$
of incidences $\|\alpha-f-\xi\|\le\rho$ satisfies
\[
 I(\xi)\le 4\rho R_c N_r+\sqrt{R_c\mathcal E_\rho},\qquad
 \int_0^1 I(\xi)\,d\xi=2\rho R_c N_r . \tag{7}
\]
Indeed each hit is counted in $L(t)$ throughout the radius-$\rho$
interval around its translated center. These intervals are disjoint.
Integrate there, subtract the mean and use Cauchy–Schwarz on their
union of measure $2\rho R_c$. Expanding the square proves (6) by
overlap, and integrating a single indicator proves the mean in (7).
No randomness or independence of rows is assumed.

**[PROVED — PAPER]** Apply this with $M\le V<2M$, $D'\le T<2D'$,
$0<X\le Z$, where $M,D',Z$ have logs $y,c,p$ respectively. Take
\[
 \alpha=i/V^2\quad(0\le i<V^2,\ i^2=-1\bmod V^2),\qquad
 f=j/T\bmod1\quad((j,T)=1),\qquad
 \rho=Z/(D'M^2).
\]
The reduced centers are distinct modulo one with spacing at least
$1/(4D'^2)$; include zero for $T=1$. We have $8D'^2\rho<1$
eventually. In (5), $i=XT^{-1}\bmod V^2$ and $j=(iT-X)/V^2$
is coprime to $T$. Thus $\alpha-j/T=X/(TV^2)\le\rho$.
The root row and reduced center determine $T$ and then the unique
$0<X\le Z<V^2$ in the class. This proves an injection, not just a
test on real sizes. Now $N_r\le Y^{y+o(1)}$ by unit lifting and
$R_c\le2D'^2$. From reconstruction and (7),
\[
 \boxed{\quad \#\mathrm{words}\le
 Y^{o(1)}\big(Y^{p+c-y}+Y^c\sqrt{\mathcal E_\rho}\big).\quad} \tag{8}
\]
Subpower subdivisions can be summed using the largest corresponding
energy. This is an upper bound for the entire refined slice, including
variable nonunit losses. It uses a containing set that no longer needs
the other locks. A large energy for that set need not imply many words.

**[CONDITIONAL]** A sufficient single estimate, uniform for these
boxes, is $\mathcal E_\rho\le Y^{y+1/10+o(1)}$. Then both exponents
in (8) are strictly below $49/50$, so $\eta=1/50$ works asymptotically.
More generally any exponent strictly below $2-2c$ suffices.

**[PROVED — PAPER]** Conversely, if there are $Y^{1-o(1)}$ or more words along a sequence,
some box has energy at least $Y^{2-2c-o(1)}$. This last implication
uses the strict gap in the first term. The diagonal in (6) contributes
only $2N_r$ before centering; the issue is the off-diagonal excess
**after** subtracting the uniform term. An upper estimate of the right
order for the uncentered pair count with an unspecified constant does
not suffice.

**[EXACT COMPUTATION]** Rational margins in (3) and (8):

| $s$ | first-cut $\lambda$ | area $p+c-y$ | $(2-2c)-y$ |
|---|---:|---:|---:|
| $1/2$ | $128547985/114695222$ | $111351969/114695222$ | $8598008/57347611$ |
| $17/32$ | $2090381913/1835123552$ | $1744514181/1835123552$ | $86466933/458780888$ |

**[PROVED — PAPER]** The mean in (7) and Markov give measure
$\le Y^{p+c-y-49/50+o(1)}=o(1)$ for translations with
$I(\xi)\ge Y^{49/50}$. No conclusion about $\xi=0$ follows.
This averaging is over translated incidence tests, not over greedy
seeds. The test at zero is the one relevant to (5).

### 3.2 Adversarial varying moduli

**[PROVED — PAPER]** Merely requiring unit square classes, even with
primitive distinct short slopes, cannot give the area bound in general.
Take a power of two $D'\asymp Y^c$, all odd $m\in[M,2M)$, and
$L'=\lfloor Z/(D'M)\rfloor$ with $Z\asymp Y^p$. Since $p>c+y$,
$X_m=1+D'mL'\asymp Z$ are distinct. They are coprime to $mD'$.
Prescribe the square class $(X_m/D')^2\bmod m^2$ instead of $-1$.
All these rows are occupied with $T=D'$, although the primitive
determinant test still allows at most one pair per root in the box
with upper endpoint $2Z+1$. This gives $\gg M$ hits for a family of
varying right sides. It is **not** an example for (5) or for words.
The arithmetic of the actual roots, or more of the join, is essential.

**[OPEN]** A focused next test is cancellation in (6) for the specified
square-modulus roots, or a version localized by the remaining splice
tests. The unrestricted statistic must control many pairs irrelevant
to termination. Neither the Gaussian cofactor count of R2-A nor the
elimination identity (2) here estimates their centered excess. There
is a quantitative target but not yet a credible proof of that estimate.

## 4. Six levels of reach

1. **[PROVED — PAPER] Fixed-prefix constructions.** [R3-S Theorem 3](../../round3/r3-S/report.md)
   separates unrestricted arithmetic lifts from joint short lifts.
   Its $Y^{w/2+o(1)}$ bound at $k=1$ uses a prescribed prefix and
   restricted $W$; it is not summed over general $P$.
2. **[PROVED — PAPER] Variable-prefix subfamilies.** The squarefree-part
   restriction in §2 and, independently, $V=m^2+1$ in §3 give power
   savings, without fixing any prefix. Neither requires the other.
3. **[OPEN] Complete $k=1$, both $s$.** (3) is too expensive; (8)
   still needs its fluctuation estimate. No counterfamily at these
   scales has been obtained. The abundance proof of §2 stops at the
   first transfer, even though its first two clearers are minimal.
4. **[OPEN] Arbitrary fixed $k\ge1$.** **[PROVED — PAPER]** With
   $h=s+(1-s)2^k$, $x=(h-s)/2$ now the last prefix log, one can
   reconstruct earlier cuts backwards by splitting each known
   $M_{i+1}$ and paying for $u_i$ as in §3. At fixed length the losses
   are subpower. The join price becomes $x+b+[s-x]_+$; for $k\ge2$
   even $x+b>1$. Also $p+c-y=h(w_{\rm base}+z_{\rm base}+c_{\rm base}-y_{\rm base})/B_0 = h \cdot 37117323/57347611$
   equals $2858033871/1835123552>1$ at $h=77/32$ and increases thereafter, where the
   base entries are those in §1 and $B_0=57347611$. Thus even the
   area term of **this** projection is too large for these longer lifts.
5. **[PROVED — PAPER] Unbounded-length structure.** (1) with sums over
   all nonterminal digits, (2) and the finite overlap inequality remain
   valid without a length cutoff. **[OPEN]** The products of divisor
   losses and the count of boxes have no uniform subpower estimate here
   when length grows. No such counting theorem follows.
6. **[OPEN] Prescribed rational input.** **[PROVED — PAPER]** A seed
   $r$ additionally requires $r-\sum_{j<4}x_j^{-2}=1/N^2$, and similarly
   after any known prefix. Counting terminating inputs does not give
   a hitting law for a specified trajectory. The moving-input controls
   below change that difference.

## 5. Reproduction and adverse controls

**[EXACT COMPUTATION]** From the lab root, assertions enabled:

~~~sh
python3 -B theory-exploration/round4/r4-S/verify_r4_s.py
~~~

**[EXACT COMPUTATION]** Exit 0. The verifier uses only standard-library
integers, fractions and integer square roots. It reads no project data.
For $Y=2^j$, $j=2,\ldots,9$, the finite band at log $r$ is
$[2^{\max(0,\lfloor jr\rfloor-2)},2^{\lfloor jr\rfloor+3})$.
Use $Y\le M_1<4Y$ and double the band upper endpoint for $A_1$.
Enumerate $P,v_1,A_1,B,M_2$ in their bands with $d_1,u_1<8$,
via $f=(M_1,P)=d_1u_1$, $v_1=P/f$, $e_1=M_1/f$ and the residue for
$B$. Check the first cell and both minimal clearers. Continue by
integer ceilings. For survivors require $Y\le a\le2Y$, all eleven
splice bands (zero logs included), the three remaining root bands,
$M_3,A_3$ bands, and the exact reconstruction tests. These are broad
finite stress boxes, not assertions of asymptotic membership.

**[EXACT COMPUTATION]** Entries are first-cut states / strictly increasing
exact four-step terminations before the terminal filters / retained words.

| $Y$ | $s=1/2$ | $s=17/32$ |
|---:|---:|---:|
|4|193 / 7 / 1|174 / 7 / 1|
|8|481 / 19 / 0|481 / 19 / 0|
|16|1654 / 40 / 0|1724 / 41 / 0|
|32|5648 / 119 / 0|5648 / 119 / 0|
|64|5380 / 20 / 0|9464 / 96 / 0|
|128|19166 / 32 / 0|19166 / 32 / 0|
|256|22579 / 18 / 0|32791 / 41 / 0|
|512|80744 / 30 / 0|80744 / 30 / 0|

**[EXACT COMPUTATION]** Both retained the same $(2,5,13,910)$ at
$Y=4$: $a=7$, $M=(14,14,70,910)$, $A=(58,9,29,1)$.
In particular $M_1\ne a$ and $d_1=2$. Replacing either of the first
two clearers by a tested nonminimal multiple fails, as does the
tested change of terminal. No conclusion on growth follows from the
zeros. Additional checks:

- **[EXACT COMPUTATION]** Both rational profiles through $k=40$;
  period and square-divisor filters in (4), 1,026 minimal join examples;
  16 finite energy boxes with nine primitive hits, plus a profile-scaled
  check (both round to $M=192,D'=1,Z=1024$, 62 rows and one hit).
  Direct divisibility
  and the root/center enumeration agree. Interval sweeps independently
  reproduce the triangular energy and the translated mean, with (7)
  tested at rational translates. The varying-right-side control runs on
  both scale profiles.
- **[EXACT COMPUTATION]** [02](../../../notes/02-sublinear-families-and-a2-audit.md):
  29 twice-cubic words including $19^2\mid d$ and the smaller clearing
  multiplier at member 29; three cross-prime words. Also 29
  $(5,8,g,gb)$ words with $b^2+1=2g^2$ or $26g^2$, verifying the
  terminal pair sum and, for coefficient two, all four clearers.
- **[EXACT COMPUTATION]** [T-C §4.5](../../track-C/report.md):
  16 additional cubic ladders including the simultaneous gcd test;
  48 dense progression examples of lengths 3–8 with $q\equiv7\bmod25$;
  the short $q=7$ after $625$ fails. These controls are not
  counterexamples to the small-clearer slice.
- **[EXACT COMPUTATION]** Twelve moving-seed changes from $(3,D)$ to
  $(3,Dp,pq,qu)$ for $D=7,8,11$, in the spirit of the square archive's
  creative-D shadow construction. Both traces are greedy, the positive
  difference is unchanged after the shared digit, and multiplying it
  by $u^2$ gives an integer divisible by ten and coprime to $u$.
  Subtracting the new frozen sum from the old seed fails the new
  terminal equality. No fixed-seed inference is used.

**[OPEN]** The distinction that matters for this milestone is between
many minimal join states and many of those states terminating with
the specified suffix. The finite replay verifies neither a uniform
saving nor its failure.
