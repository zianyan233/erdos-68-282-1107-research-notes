SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Task 089 · R14-RT-F — independent hostile audit

## 1. Overall verdict: FIXABLE

**The power inequalities (1), (9), (10) stand.** The defect is a boundary assertion after (6), not a failure of elimination. Three strict cuts do **not** ensure nonzero evaluation at the next affordable integer. The exact counterexample below even has three independent input classes. Requiring a strict *evaluation* cut repairs the statement; neither the divisor argument nor its applications need that extra cut.

Here and below R denotes a line in R14-F's report, F a line in its Python file and RT a line in the independent verifier beside this report. The scores concern the claims actually printed at R24–42, not stronger tasks inferred from letters.

|Hard Gate|Referee verdict|What survives the attack|
|---|---|---|
|A (R28)|**STAND — restricted**|For each fixed positive deficit exponent, infinitely many such visits contradict subpower growth on the **same** history. The numerator and distance-two exclusions prohibit particular dependencies at any height. This is not recurrence exclusion for an arbitrary fixed relation or for varying classes as a whole.|
|B (R29)|**STAND — triggered**|An unconditional implication on actual linked windows, with the price at the specified cut. No assertion of an inevitable trigger. The independent family in §3.3 below activates both tests at unbounded heights, with two nontrivial LCM updates, not just repeated fields or inflated seeds.|
|C (R30)|**STAND as open**|No upper bound on compatible supply sufficient to rule out all subpower tails.|
|D (R31)|**STAND as open**|Neither changing the entry for every sample nor reselecting the scale between edges constructs a single infinite orbit.|
|E (R32)|**STAND as open**|The proposed symbol-only discriminator fails even on the captured replay. The replay is not thereby an ordinary orbit.|

## 2. Audited identities

Only the two specified R14-F inputs were read as track material. No other track was used, including for the meaning of the gates. The following SHA-256 values are pinned before executing the author's code in the independent verifier.

|Path from the lab root|SHA-256|
|---|---|
|`theory-exploration/round14/r14-F/report.md`|`736399a0b957ee52e4d9873d792a260d873d23774dd1e9f5274f295d344095bb`|
|`theory-exploration/round14/r14-F/verify_r14_f.py`|`29d7cf2350c9265358de5aa42ab674c91a0956dc007889b51d2413556251a149`|

## 3. Mathematical and executable probes

### 3.1. Moving fields, embeddings and height

**Coordinates and trace — STAND (R46–72).** Work at a fixed cut with residual $R=V/M^2$. The initial denominator condition and multiplication by the new LCM squared give integrality by induction. Cancelling the **actual** gcd yields $M=gs,n=gt,(s,t)=1$, so $L=gst$ and $L^2(R-n^{-2})=t^2V-s^2=U$. This gives $(U,t)=1$, without requiring $(g,st)=1$. Repeat for $h,S,T,Z$. Positivity is strict. The upper bound on $R'$ follows from $n(2n-1)<4(n-1)^2$ for $n\ge8$; hence $x'>n^{3/2}/2$, so the size hypothesis propagates. Since $U\ge1$, $x'\le L$, and $L\le Mn<n^2\sqrt V$. Thus fixed forward shifts cost only bounded multiples on the log scale on a subpower tail. The equivalence uses $\log M=\log x+\frac12\log V$, $x/n\to1$; it does not assert bounded lifts.

Compute $H^2=n^2-M^2/V=g^2U/V$ and $Q^2=t^2V/U$. Thus $Q$ is rational iff the adjacent classes agree. The sum $u+1/u=2(n^2+x^2)/H^2=2+4s^2/U$ has squared excess over 4 equal to $16s^2(U+s^2)/U^2$, exactly (3). Norm one uses the nontrivial quadratic conjugation of $x$, not integrality or a second embedding of a rational $x$.

**All signs — STAND (R74–114).** In the previous radical basis every product of distinct basis roots has its own sign character. A new rational square root already in that field would be a simultaneous eigenvector (its images square to the same rational), hence a scalar times one basis product. Independence forbids this. Each doubling therefore gives both real extensions. For rank $d$, the full $2^d$ substitutions are the dual group; adding unused roots multiplies every fiber equally. If $C$ has the class vectors as columns, the sign bits are $\operatorname{im} C^t=(\ker C)^\perp$. This also proves the even-weight criterion for total inversion, including zero columns and duplicates.

For sign $\alpha$ of $x$ and next sign $\beta$, $H,Q$ have sign $\alpha\beta$; $u$ goes to $u^\alpha$ and $w$ to $\alpha\beta w^\alpha$ because $(n-x)/H=1/w$. The monomial action at R79 is the usual one for integer powers in this field; the **logs** in the projection can have arbitrary real coefficients. It would not be legitimate to infer the action on arbitrary fractional powers this way. In particular $w$ is handled separately. The pair rows in order give center signs $+,-,-,+$; the triangle gives $(++),(-+),(--),(+-)$; the four-term rows are all eight even-minus choices. RT76–140 parses the printed signs and log expressions, compares against full dual enumeration and checks multiple simultaneous relations, rational and repeated columns, and enlarged ambient spaces. No independent choice of a sign per factor was smuggled into a dependent case.

**Sharp height bound — STAND (R116–130).** Aggregate identical characters and remove the constant. Translation by a vector pairing to one cancels each nontrivial character and every off-diagonal product. Thus the mean is zero, the coefficients are $\mathbb E(F\chi_j)$ and the second moment is $\sum a_j^2$. Projection onto any one sign gives $|a_j|\le\mathbb E|F|=2h_\infty$; taking the maximum of $F^2$ bounds the second moment. The supporting inequality is tight precisely when all nonzero $\chi_j F$ have the maximizing coefficient's sign (the zero vector is harmless). Two terms give half the maximum magnitude; the equal-weight triangle gives $(3+1+1+1)|a|/8$. A large choice cancelling the all-positive row does not control the rest. RT tests 4,762 weight cases including a 31-character system, ties, severe cancellation and very unequal integers. With constant $c$, projection onto 1 and each nontrivial sign still bounds the absolute mean from below, but twice the positive part's mean is now $\mathbb E|c+F|+c$. For negative $c$, the absolute rational norm has log $[K:\mathbb Q]c$; its reduced denominator pays at least the negative of that log. No assertion for terms before grouping, nonlinear auxiliaries, or arbitrary affine shifts follows from (4).

### 3.2. Elimination, endpoints and cancellation

**Strict carry equivalence — STAND (R134–149).** Substitution of $x=n-d$ gives $f(d)=d^2-2nd+E$, $E=g^2U/V$. It decreases on the full unit interval; $0<E<2n-1$ is exactly the strict bracket. Its other root exceeds one. Repeating with the actual gcds is both necessary and sufficient. The trace and norm are quadratic when the polynomial is minimal; rational inputs use the linear factor for field operations. At either equality the bracket fails. A false gcd can preserve the scaled constant: at $(16,2)$ replacing $(g,s,t)=(4,4,3)$ by $(2,8,6)$ changes $U=2$ to 8 but preserves $g^2U$; the fake record at 2 even violates $(t,U)=1$. This is why the gcd clause matters.

**Resultant identity — STAND; next-integer rider — FIXABLE (R151–164).** Modulo $z^2-X$, the kernel reduces to $E y^2-n^2X=E(y^2-X')$ with $X'=n^2X/E$. Taking both roots with multiplicity $e$ and the leading coefficient $c$ gives $c^2E^{2e}(y^2-X')^{2e}$. In particular $E X'=g^2L^2/V$. Squaring the accumulated scalar at every elimination yields exponents 4 and 8 on the first two and three products, respectively. Telescoping $E=n^2 X/X'$ gives $\prod E=D_r X_i/X_{i+r}=D_r(1-X_i F_r)$; the constant inside the final power is $-D_rX_i$. Every divided quantity is positive for the subtractions made. Multiplicity comes from the even kernel, not additional field embeddings; a normalized quadratic alone forgets the ceilings. RT379–443 uses actual Sylvester determinants at enough distinct $y^2$ values to determine each polynomial (degree at most $2e$), not just a comparison of the two displayed recursions.

**Counterexample to unconditional nonvanishing at R158.** Take $D=336$, $\xi=2255/336^2$. The consecutive input lifts are $2255,491,50$ and roots $8,16,48$, all dividing 336. Indeed subtract $42^2,21^2,7^2$ to get successively $491,50,1$. For the three strict brackets, $336^2=112896$ lies between the successive lower and upper products
$(110495,144320),(110475,125696),(110450,115200)$.
The three classes are independent (all seven products tested). The next $x$ is **exactly 336**. The scalar is nonzero but the resultant at 336 vanishes. If “next integer” presupposes a strict cut, the proof works only with that presupposition made explicit. F277–280 indexes the next step without checking for a stop; the seven chosen controls happen to continue. This is not a failure of (5) or (6).

**Irrational center and joint norm — STAND (R166–198).** Write $Y=(n^2+x^2)/(2H)>0$. Subtracting $x'^2=n^2x^2/H^2$ leaves $H^2/4$, giving $0<Y-x'<2n/(8x')<1/(2\sqrt n)$. Hence $m-Y$ lies strictly between $-1/(2\sqrt n)$ and 1. Since the numerator is positive rational, irrationality of $Q$ is precisely what excludes $m=Y$. Clearing the quadratic at $m$ gives
$$
4VU m^2-g^2(Vt^2+s^2)^2
=4Vh^2Z+g^2[4Vt^2s^2-(Vt^2+s^2)^2]
=4Vh^2Z-g^2U^2 .
$$
The leading coefficient is included, and $(g,h)^2$ divides both terms. Divide its absolute value by $4VU(m+Y)$, not by the small conjugate. Since $m+Y\asymp m$, the claimed subpower balance is valid only under the listed size hypotheses; it supplies no extra gain. The original scaled carry divided by $h^2$ has already spent that factor. At $(16,2)$ the genuine lifts $2,2,2$ give $m=Y=34$, a negative control against dropping irrationality. At $(23,8)$ the determinant is $-10641$; the first two at $(3381,8)$ are $35542751,34960670496$.

For pairwise distinct classes the two nonzero center vectors $v+u,u+z$ differ, so form a basis of a rank-two subspace even in a triangle. Each of the four sign pairs occurs once there. Each quadratic norm appears twice, giving the square with denominator $16VU^2Z$ **inside** it. RT429–443 takes the determinant of the tensor product of the two multiplication matrices. If $[V]=[Z]$ as at $(15,2)$ with $Z=1352$, there are not four independent center pairs. Each nontrivial character still has half of each sign, so multiplicativity gives the stated exponent $2^{d-1}$ in degree $2^d$. A rational center instead stays fixed. The four-term positive-log average is correct, not a bound deduced from the preferred embedding.

### 3.3. Retained powers and actual gate strength

**Local square filter — STAND (R8–22, R200–217).** For odd primes the derivative on a unit root is a unit. At 2, changing an odd approximation by $2^{j-1}$ changes its square by $2^j$ modulo $2^{j+1}$ for $j\ge3$; the successive corrections tend to zero. Thus even order and a square unit (1 modulo 8 at 2) are necessary and sufficient. If $p^a\parallel G$, both $S^2$ and the relevant old square term are zero modulo $p^{2a}$. Substitution gives $Z\equiv T^2U$ and either $(Tt)^2V$ or $-(Ts)^2$ at that precision. When $2a>v_p(Z)+2[ p=2 ]$, each comparison has exactly the order of $Z$ and its **ratio** to $Z$ is 1 modulo $p$ or 8. Square factors can then be divided out in the field even at ramification. The contrapositive for a failed column gives $2a\le v_p(Z)+2[p=2]$, hence $G_-^2\mid4Z$. Equality of the precision with the threshold is not enough. At $(14,3)$ the bad part is 2 and $Z=1091$ is odd; replacing $4Z$ by $Z$ fails. At $(30,18)$ the bad part is 3 and $Z=27$. At $(48,47)$ and $(66,39)$ respectively the first-only and second-only products exceed the joint $P=1$. Neither column is generally redundant.

**Real comparison and both bursts — STAND (R219–236).** Since $S\mid gst$, $S/G\mid g$ prime by prime, even with shared powers of $g$; also $G_+\mid P$. From $m^2-x'^2=h^2Z/U$,
$$
\frac{2m}{5}<\frac{(m-1)^2}{2m-1}<\frac{S^2}{Z}
\le g^2G_+^2G_-^2/Z\le4g^2G_+^2 .
$$
The first gap has numerator $m^2-8m+5>0$ over $5(2m-1)$. Thus $n^{3/2}/2<m<10g^2G_+^2<20nVG_+^2/U$, proving (1) without a size hypothesis on $Z$. Applying only the first congruence to all of $S$ gives the same bad-part divisibility and good part dividing $P_L$, proving (10). No division by a zero lift, no requirement that $Q$ be rational, and no independence of the tests enter either proof.

For $P\le n^{1/4-\epsilon}$, $M=x\sqrt V>(n-1)n^\epsilon\sqrt{U/40}$. Infinitely many such visits at **fixed** $\epsilon>0$ give the claimed limsup; $\epsilon>1/4$ is vacuous. The same proof with $G_+$ gives the subpower necessary condition. For $0<\delta<1/2$ the second trigger implies $m<10L^{1-2\delta}$, with the inequality direction preserved on inversion. Fixed changes of seed cost bounded factors in a common history's LCM, not necessarily identical test products. In a relation containing the final pair one can substitute the product of the remaining classes for $[UZ]$; for a triangle this makes the split part at $V$ an upper bound, not an equality in general.

**Independent stress family for A/B (RT562–582).** This is an additional referee test, not a claim in R14-F. Set
$$
n=3^{105a+25},\quad s=2^{270a+6},\quad t=3,\quad M=ns/3,\quad
U=(n^2+5)/49,\quad V=(s^2+U)/9 .
$$
Here $9^{21}=1\bmod49$ and $9^4=-5\bmod49$; $4^9=1\bmod27$ gives $s^2+U=18\bmod27$. Both $U,V$ are 6 modulo 8; $\gcd(M,V)=2$, so no square factor of $V$ can be removed by shrinking this seed. Modulo 11, $(V,U,5)=(4,10,5)$, so the 11-character isolates $U$; valuation at 2 then isolates $V$, and 5 is nonsquare over the rationals. All three classes are independent.

Write $s=n^{\lambda+o(1)}$, $\lambda=270\log 2/(105\log 3)\in(3/2,2)$ (compare $3^{315},2^{540}$ and $2^{270},3^{210}$). The first positive gap is $n(1-s/\sqrt{s^2+U})=O(n^3/s^2)=o(1)$. The next is $7s(1-n/\sqrt{n^2+5})=O(s/n^2)=o(1)$. Thus eventually the actual updates have $g=n/3$, $L=ns$, $m=7s$, $h=s$, $S=n$, $T=7$, $Z=5$; the third ceiling is strict. At 2, $5U$ has odd order. At 3, $5U$ and $-5$ are square units. Hence $P=3$ and $P_L=n$, eventually $P\le n^{1/8}$ and $P_L<L^{2/5}$. Both triggers fire, and the LCM grows by 3 then 7. The verifier rejects $a=1,2$ at the first bracket and accepts $3,\ldots,8$. This family has large lifts, as it must. For **fresh fields between samples** see the independent check of R388 below. Neither family gives infinite visits on one history.

### 3.4. Parity, Hilbert symbols, reciprocity and forbidden splices

**Full transport table — STAND (R254–276).** At a prime put $e=v_p(M),f=v_p(n)$. Taking min for the gcd and max for the LCM gives exactly the two positive differences for $c,d$. If $d>0$, $s$ is a unit and $U+s^2$ has order $2d+a$, so $b=0$ (at 2 this gives $-1$ modulo 4 and modulo 8 when the order reaches 3). Otherwise the competing orders are $a,2c$. Dividing by the lesser gives the units $t^2u-p^{2c-a}r^2$ or $p^{a-2c}t^2u-r^2$ with the indicated signs. Only a tie can raise the order: it adds $v_p(t^2u-r^2)$, finite since $U>0$. At 2 the odd squares are 1 modulo 8; residues $1,3,5,7$ of $u$ give extra orders $\ge3,1,2,1$. In particular $e=f$ is not a record.

If only the outgoing order is odd, the tie was necessary and $2c=a<b$; at odd $p$ its input unit is square. If $a=0$ then $c=d=0$. The example $7\cdot8^2-19^2=87$ gives $7=1$ and $-19^2=2$ modulo 3. If only the incoming order is odd, the negative square dominates and $-B$ is square modulo odd $p$. If both are odd, $a=b<2c$ and their stripped units agree up to a square. Thus one must test the product of **integer** quotients at a shared prime, not a Legendre symbol of zero. RT273–309 checks all eight dyadic/odd order strata and the exact record precision, not just the parity.

**Hilbert formulas — STAND (R278–307).** Work with primitive local coordinates after removing square factors from the two coefficients. For odd $p$ two units give intersecting sets of $(p+1)/2$ residues, with a nonsingular solution since the second coefficient is a unit. With orders $(1,0)$ or $(0,1)$, reduction and primitivity force the order-zero coefficient square: otherwise both coordinates on the unit side vanish modulo $p$ and the remaining term has order one, impossible. A lifted unit root suffices. For $(1,1)$, $p\mid X$ and the two remaining units require $-uv$ square, also sufficient with $X=0$. This yields the first line of (11), including the minus sign.

At 2, two units require exactly two odd coordinates; reduction modulo 4 excludes precisely both coefficients 3 modulo 4. A coefficient 1 modulo 4 is adjusted to 1 modulo 8 with the other square 0 or 4. In the mixed case $X$ and the variable of unit coefficient must be odd, giving $v$ or $v+2u$ equal to 1 modulo 8 (interchange for the reverse order). With both orders odd, substitute $X=2W$; both other variables must be odd, so $u+v=0,2\bmod8$. Taking $W=0,1$ respectively fixes an odd unit square to lift. These are exactly R296–299. The two unit bits for $1,3,5,7$ are $00,11,01,10$ and add under multiplication. RT198–232 instead searches the original primitive congruence modulo **16** at 2 and $p^2$ at five odd primes, including both ramified coefficients. The congruence tests are finite controls; the lifting arguments supply sufficiency.

Since $s^2=Vt^2-U$, $(V,-U)=+1$ locally, including infinity. By symmetry and multiplicativity this says $(A,B)=(A,-1)$, not always 1. At 3 the example $(3,39)$ gives $-1$ while $(3,-39)$ gives $+1$. No implication from local solubility to a global edge is needed.

**Reciprocity — STAND (R309–317).** Removing $d_0=(A,B)$ partitions odd primes into lost, new and shared; in the shared product the removed $(d_0/p)^2$ is a unit square. This proves the three Jacobi products even for empty denominators. For a unit multiplier, absolute representatives permute the positive half interval by injectivity up to sign. Their product yields the sign of the negative count by the half-power criterion (the squares exhaust the roots of $X^{(p-1)/2}-1$). For $-1,2$ the counts are $(p-1)/2$ and $(p-1)/2-\lfloor p/4\rfloor$, giving the two supplements. For odd multipliers summing the signed representatives modulo 2 gives the floor-sum parity since changing to a negative representative subtracts one more odd modulus. The two floor sums partition the half rectangle for distinct odd primes with no points on the diagonal. This proves the reversal sign and extends multiplicatively to coprime odd composites. Expanding $(A,-B)$ over generators, distinct odd primes supply the reversal, a repeated prime supplies $(-1/p)$, and the $2,-1$ terms supply the supplements. There is no $(-1,-1)$ term since $A>0$. The product over odd primes therefore equals the dyadic sign, not a further independent obstruction.

**Triangle and splice — STAND (R238–250, R319–337).** At each place $(B,-AB)=(B,-B)(B,A)=(A,-1)$, so the first kernel has no $3\bmod4$ factor and its odd part is 1 modulo 4. The same expansion with a product of predictors gives exactly R325. For $b$ odd, $v_p(Z)$ is odd iff $2c'>b$: there is no tie, and if $p\mid T$ then $c'=0$. At a shared prime the target drops it, hence $c>b/2>c'$ and $v_p(h)=v_p(g)+c-c'>v_p(g)$. At a new prime the target keeps it, so $c=a/2<b/2<c'$ and $v_p(g)\ge(b+1-a)/2$. Both arguments include 2 and give $2v_p(L)>b$. Thus every odd-order prime of $U$ occurs in the reduced denominator and the remaining numerator is a square. This does **not** force them all into $S$: at 4326 the shared 2 disappears from $S=16583$.

For the splice, $7^2\cdot10-22^2=6$ and $4^2\cdot6-9^2=15$ give both local certificates. But the first output is 462, not 18. The predicted split class 10 fails at 2 by order and at 7 and 11 by nonsquare units; $st=154$ is exhausted. The resulting requirement $m<90$ contradicts $462^2>6\cdot90^2$. The true next pair is $(189,2)$. Thus it is the splice at this scale, not the abstract class pattern everywhere, that is forbidden. In contrast RT445–466 recovers all three rows at 3381, $P=G_+=49$, $W=10571306$ and all three finite exponent tests. The new 23 is paid through $g=23$; at 147 it is not, giving $m=1594,Z=2123$. This is a genuine moving-class distinction.

**Rank and isolation — STAND (R339–345).** For positive odd residual order the added or subtracted reciprocal square has nonpositive even order and dominates. Two such terms of the same sign still have even nonpositive order at $p=3\bmod4$: in a tie a cancellation would give a square root of $-1$. This applies separately backwards and forwards. Three unit squares can sum to 0 modulo 3, so this proof stops at distance two. A parity coordinate unique among the selected columns supplies a pivot; several such coordinates give an identity minor. A fresh prime absent from $V,M$ cannot divide $st$ by the tie condition, so remains absent from $L$. RT reproduces all five roots, lifts and orders at 17 and rejects all 16 subsets through the center. Neither a rank density nor an infinite supply of new coordinates follows.

### 3.5. Linked and unlinked constructions; Odd comparison

**Linked $P=1$ windows — STAND (R347–390).** For $k=19\bmod24$ the powers $9^k$ are $15,4,2$ modulo $17,5,7$. Thus 1 solves the required equation for $b$ modulo 17 with invertible derivative. The moduli $15,7,17^{2j}$ are pairwise coprime. A positive representative with the stated bound exists; for the basic progression $\log(bt)=O(j)=o(k)$. The residues before division of the first column by $t^2$ give rows $(2,2,1)$ modulo 3, $(1,2,2)$ modulo 5 and $(3,1,4)$ modulo 7. These are units and give exactly (15); in bits the rows $110,011,100$ have rank three. At 17, $U,Z$ are 2 and 11, of opposite characters, as at 3. This excludes all of $st$, not just its radical.

The multiplier is $(b+\sqrt U)^2$ with norm 1. Its integer matrix is unimodular, preserving primitivity, and has positive entries. The initial norm is $25-U=-Z$. Before crossing $stZ$ the other coordinate times $\sqrt U$ is at most $stZ+\sqrt Z$, giving $s<g\le s^{1+o(1)}$ after one more multiplication. Then $T\sqrt U=\sqrt{g^2+Z}$ and $T=s^{1+o(1)}$. Rationalization gives exactly the two positive gaps in R379,383: the first is $s^{-1+o(1)}$, the second below $stZ/g<1$. The gcds are $g$ and $st$ since $(s,t)=(g,T)=1$. Thus $S=g$ is actual, $Z$ nonsquare forces the third strict cut, $m,V=s^{2+o(1)}$ and $U,Z=s^{o(1)}$. The whole-LCM split part divides $g$ and exceeds $\sqrt{m/10}$; this is not sharpness of the other exponent. In these samples $G=1$ already: they alone would not prove the filter improved on unfiltered overlap. The two-column controls and splice test that separate point.

For R388 take $w=dN$ with $N$ divisible by every excluded prime; $|dN^2-1|>1$ is coprime to the list and $d$, and its factors make $d$ a square unit. The chosen $k$ progression is consistent since every residue is 19. At the three new primes the other numerators specialize respectively to $(-25,s^2)$, $(25,25+s^2)$ and $(-s^2,-25-s^2)$ up to ordering. The exclusions make these units. Each selected nonzero root has exactly one forbidden lifting digit; the enlarged CRT size is controlled by choosing $k$ **after** the primes and before $b$. Their three valuation rows are pivots against every earlier lift. RT523–559 uses Newton doubling, direct CRT and binary jumps in the norm group; it matches all four sample sizes, adds $j=5$, and separately realizes the optional pivot pattern at $(p,q,r_*)=(13,19,11)$ with $k=739$. It is the argument, not the sample count, that allows fresh fields indefinitely.

**Unlinked sequence — STAND (R392–402).** Any prime dividing $Vq_0^2-1$ is new, odd and coprime to $Vq_0$. Avoiding the single lifting digit fixes order one and gives another pivot. The approximations to $\sqrt V$ have unbounded denominators and norm bounded in absolute value by $2\sqrt V+1$ at fixed $V$. Irrationality excludes zero norm. Passing to a fixed signed norm and coefficient residues modulo its absolute value makes the quotient integral by conjugation; its positive real value above 1 and reciprocal conjugate make both coefficients positive. The determinant-one action on $1+q\sqrt V$ preserves primitivity and norm $-U$. The first gap is $U/(\sqrt V(t\sqrt V+s))\to0$ and the next cut is strict by nonsquareness. Both endpoint exponent targets and any prescribed lower bound on the next entry can be met independently. RT585–616 checks all 511 nonempty products on the nine labels, eight light edges and seven failures to join. None of this gives a compatible infinite LCM sequence.

**Odd comparison — STAND (R404–412).** On a reduced ordinary row, $an=b+r$ with odd $n$ and $0<r<2a$ selects the least affordable odd label, and the residual is $r/(bn)$ with $bn=c$. Since $(a,r)=(a,b)=1$, $(r,bn)=(r,b^2)$. But $b^2=-br+ac$ needs only the quadratic and supplies the Hilbert witness with either capture state. RT619–640 checks the seed difference, exact integer divisions, the actual first-lap odd choices on the unit side, all printed residues, the symbols at 2, 11 and 13, and quotient denominators 1 and 13. The captured row-2 fee 13 rules out treating that replay as an ordinary unit-fee lap. No infinite U/P inference is warranted.

### 3.6. Author verifier coverage and limits — STAND as finite evidence

F5–11 imports only standard arithmetic/iteration helpers and rejects disabled assertions. RT37–73 executes the hash-pinned source in a separate namespace with a line/call trace, checks literal R451–459 stdout and empty stderr, and discards its namespace. No author helper or generated test vector drives the independent residual, determinant, local or family calculations. All 22 named functions run. The missed executable statement starts are F11 (optimization guard) and F359 (failed certificate search), not uncalled mathematical routines. Docstrings and comments are not executable tests. This is statement coverage, **not** exhaustive branch or input coverage.

* F66–115 checks the 64 dyadic classes and 276 odd-prime reciprocity pairs, not an independent odd ramified conic solver. The 754 weight count is $5^3+5^4+4$, separate from the pair sweep. Higher parity lengths get only one weight each. RT adds primitive conics, multiple relations, constant shifts and equality checks.
* F118–175 and F226–248 skip 224 first and 227 second endpoints. RT250–375 drives the grid from reduced residuals, recovering 7,578 strict first edges, 7,023 double changes, 192 negative norms and 27 split-product ones among the latter. F160 checks only precision $2d$, weaker than R265; RT checks $2d+a$. F178–223 reaches both triangle branches (F216 and F218 three times each). Its size assertions do not prove the real rounding inequalities.
* F134–147 and F251–320 use selected evaluations and a basis product, not full polynomial or endpoint coverage. The F277 assumption is exposed in §3.2. F323–344 witnesses one splice and one five-cut obstruction. F347–419 does not test the optional fresh-prime construction or prove an infinite limit. F422–442 compares one lap only. R438–448 correctly limits the numerical claims. No dead successful proof path was found; the printed PASS is not a mathematical certificate.

## 4. Explicit adverse findings

1. **FIXABLE — R158, with the same precondition needed by F277–280 if reused.** Replace the nonvanishing sentence by: “At a strict next cut evaluation at its ceiling is nonzero. At an exact endpoint it vanishes, and the history stops.” In a general-purpose test, branch on the stopped step before indexing and check the zero evaluation there. The witness and scalar check are in §3.2 and RT466–471. The audited files were not patched.
2. **DOWNGRADE: none** at the explicitly qualified scopes. **BROKEN: none** among the asserted theorems. The refutations printed by the author concern proposed stronger inferences, not failures of the surviving claims. The finite coverage gaps are recorded above rather than scored as missing proofs of universal claims.

## 5. Dependency and six-tier honesty audit

**Zero EffectiveSubspace.lean (ES) and zero Vojta Conjecture 9 use verified within the two inputs** (R414–425, F5–11, F445–454). The report mentions them only in the non-use entries R421–422. The derivations above require no exceptional set, uniform discriminant estimate, fixed ambient field over time, conjectural gcd bound, or local-to-global existence principle. The historical references at R406,418–419 supply context and concrete data; the argument and replay were tested directly. This does not certify priority, the contents of those references, or any formalization.

**B, D, H — STAND at R34–42's own scope.** For B, failure of arbitrarily late bounded-span dependencies means eventual independence for each fixed length, implying unbounded rank. Fresh pairs followed by their sums refute the converse as linear algebra, not as a constructed orbit. The split test applies on either side. For D, no same-class transition is eliminated; (4) defeats the specified balancing argument only after grouping, and the rational-center exception matters. For H, the test uses an actual old divisor and the next LCM simultaneously, strictly more than neighboring norm certificates as the failed splice shows. It is not a theorem that rank growth forces a burst or a miss at 13. No unstated external question text or novelty requirement was presumed.

|R427–436 tier|Verdict and boundary|
|---|---|
|1. Full resolution|STAND as open; neither original problem resolved.|
|2. Full branch|STAND as open; compatible supply remains uncontrolled.|
|3. Family|STAND; fixed-deficit returns excluded on subpower histories, specific dependencies excluded, independent windows constructed at different entries.|
|4. Necessary condition|STAND; (9), (10), compatible overlap and the two triangle payments. Priority not adjudicated.|
|5. Equivalence|STAND locally for strict intervals **with** gcd updates and for the sign annihilator. Neighboring norm sufficiency is refuted. No equivalence with an infinite orbit.|
|6. Finite evidence|STAND; reproduced with the coverage limits in §3.6. The endpoint repair does not change a recorded sample.|

## 6. Reproduction

From the lab root with assertions enabled, exit status **0**, stderr empty:

~~~sh
python3 -B theory-exploration/round14/r14-redteam/verify_r14_rt_f.py
~~~

Exact stdout:

~~~text
author: pinned; stdout exact; stderr empty; functions 22/22; missed statement lines [11, 359]
author: first/second endpoint skips 224/227; shared/new triangle hits 3/3
embeddings: printed tables, annihilators, equality and shifts; weight cases 4762
local: primitive conics 1264 (64 dyadic); signed product tests 4096; reciprocity pairs 435
residual grid: strict, double changes, negative, P=1 [7578, 7023, 192, 27] ; transport strata 8
elimination: 7 three-step determinants + joint norms; endpoint 8,16,48 -> 336; rational D=0
negative controls: both filter columns active; bad factors 2,3; splice 15 != 2; 16 subsets rejected
linked P=1: four sizes exact + j=5 + fresh pivots (11,13,19)
two growing LCMs: a=1,2 rejected; a=3..8 independent, P=3 and P_L=n
unlinked: 511 nonsquare products; eight light edges; seven failed joins
Odd: both symbol laps pass; row-2 fees and reduced denominators 1 vs 13
R14-RT-F PASS (finite checks; endpoint qualification required)
~~~
