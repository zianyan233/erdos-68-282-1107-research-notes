SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R59-X | Counting four-choice returns without a bound on any root

Use the original square greedy windows. Consider consecutive roots $h<n<m<N$ in a finite or infinite trajectory, with $n\ge5$ and the last three choices ordinary. For a rational number v let $b(v)$ be the largest d with $d^2\mid\operatorname{den}(v)$, so $b(0)=1$. Set
$$ S=n^{-2}+m^{-2}+N^{-2},\quad b=b(S),\qquad b_0=b(h^{-2}+S). $$
Fix an integer H divisible by $b_0$. In particular H can be the lcm of the two b-values of the remainders immediately before and after the four choices. We obtain
$$
 \boxed{\ \#\{(h,n,m,N): b_0\mid H,\ b^{32}/n\le K\}
 \ll_\epsilon H^\epsilon K^{2/3+\epsilon}\quad(K\ge1).\ }                 \tag{1}
$$
No bound on b or the roots is imposed. Count distinct blocks, not occurrences. We also have
$$ n\ll b^{127/4} b_0^{3/4}.                                               \tag{2} $$
Thus the four-step restriction is not confined to squarefree endpoints.

For a terminating word ending in such a block, let H be the lcm of $b(\text{initial input})$ and all roots **strictly before h**. Then across both windows, with length unrestricted,
$$ \boxed{\quad \#\{\text{starts}: H^{3/2} b^{32}/n\le K\}
             \ll_\epsilon K^{2/3+\epsilon} .\quad}                        \tag{3} $$
These count the high-growth region relative to the actual square part. Neither b nor the prefix lcm H is controlled by the original denominator alone.

## 1. Lose two powers of C

Use [R58](../../round58/r58-X/report.md) §§1–2 for the truncated triple, which obeys the same ordinary upper gaps as the original choices. Recall $S=a/q$ reduced, $w=q/(q,nm)$, $nm/N=z=s/r$ reduced, $u=w/r^2$, $B=ru$, $b=Bt$. The positive parameters satisfy
$$ X=Gx,\quad Y=Gy,\quad G=(X,Y),\quad C=uG^2/s,\quad L=wnm/q,\quad G\mid C t^2 L,$$
$$ xyLa=w^2 x^2+y^2+(w B^3 G/C)^2. $$
The rational square on the right is an integer, so $C\mid w B^3 G$. Consequently $G\mid C(wB^3G/C)^2$. We can replace the former integer with C cubed by
$$ j=Ct^2(w^2x^2+y^2)/G\in\mathbb N .                                   \tag{4} $$
This saving affects the count even if t is small. Retain
$$ W=7w^2/X\ge1,\qquad D=t^{32} u^{10} W^5 x^6 y^2 C^4,\qquad
 n\ll b^{16}+b^{32}/D.                                                   \tag{5} $$

A useful uniform bound, **including $y>w$**, is
$$ Y\ll w^3,\qquad y\ll w W x,\qquad j\ll Ct^2 W^3 x^3 .               \tag{6} $$
Indeed $J=X/w^2=n[S(n^2+z^2)-1]=z^2/n+(n^2+z^2)^2/(nm^2)$. From the greedy gaps $z^2/n^2<3/m$, $m>n^{3/2}/2$ and $m\ge7$, so $J\le 3n/m+3n^3/m^2$. From [the triple equations](../../round56/r56-X/report.md),
$$ Y/w^3=m(J^2+z^2)/(n^2+z^2)\le 3+18/m+18n^4/m^3 .$$
Divide by $G=X/x$ and substitute into (4).

## 2. Retaining a divisor of the missing root

Reduce $h/b=\alpha/\beta$. By taking differences, $h\mid\operatorname{lcm}(b,b_0)$ and $b\mid\operatorname{lcm}(h,b_0)$, so $\alpha\beta\mid b_0$ by coprimality. Put $r_*=r/\gcd(r,b_0)$. At a prime with $i=v_p(r)>i_0=v_p(b_0)$, N has order $e=i+v_p(nm)$ and both n,m have order at most $e-i$. Thus h must have order e too, as otherwise the unique highest square gives $v_p(b_0)\ge e$. In particular $\alpha,\beta$ are p-units. The four-term sum times $N^2$ has order at least $2e-2i_0-1$. Hence
$$ (N/h)^2+1\equiv0\bmod p^{i-i_0} . $$
By the local calculation of [R58 §3](../../round58/r58-X/report.md) with b in place of the old squarefree predecessor, $N/b\equiv uG^2x/(Cyt)\bmod p^{2i}$ after cancelling common p-powers. Since $N/h=(N/b)\beta/\alpha$, clearing denominators gives
$$ r_*\mid \beta^2 u^2 G^4 x^2+\alpha^2 C^2y^2t^2 . $$
Multiply by $j^4$ and use (4) and $r\mid w$. Thus
$$ r\mid b_0 M,\qquad
 M=\beta^2u^2x^2 C^4t^8 y^8+\alpha^2 C^2 y^2 t^2 j^4>0.                 \tag{7} $$
Crucially, M has no free occurrence of r. From (6) and $b=rut$,
$$ b\ll b_0^3(u^3x^2 C^4 t^9 y^8+u C^6 y^2 t^{11}W^{12}x^{12})
 \ll b_0^3 D^4 .$$
This proves (2) by (5). The divisor $\gcd(r,b_0)$ cannot simply be dropped from the argument.

## 3. Recovery and count

If $b^{16}\ll K$ with a fixed sufficiently large constant, sum [R55](../../round55/r55-X/terminal.md)'s $O_\eta(b^{4+\eta})$ triples at each b: this costs $O_\eta(K^{(5+\eta)/16})$. Each triple leaves at most $\tau(H)^2$ possible h, since $\alpha,\beta\mid H$. Otherwise (5) and $b^{32}/n\le K$ imply $D\ll K$.

Fix $\alpha,\beta$ as above. Group $u,t,x,y,C,W$ dyadically, using W as a real interval label **without** counting its points. In a box the number of integer sextuples $u,t,x,y,C,j$ is at most a constant times
$$ (utxyC) Ct^2W^3x^3=ut^3x^4 y C^2 W^3\le D^{2/3}, $$
where box endpoints can change the implied constant. The number of boxes is at most $O(\log^6(2K))$. For each sextuple take $r\mid HM$ by (7), at most $(HK)^{o(1)}$ choices since $HM$ is polynomially bounded in HK. Now $w=r^2u$, $b=rut$, $h=\alpha b/\beta$ and (4) fixes G. Recover X,Y and $z=uG^2/(Cr)$, then
$$ F=(X^2+w^4z^2)/Y,\quad n=(F^2+(wz)^2)/X,\quad m=w(n^2+z^2)/F,\quad N=nm/z. $$
There is no further multiplicity. Discard nonintegers and spurious parameters; only necessity is used. This proves (1).

Finally $b_0\mid H$ in (3) by subtraction. For fixed H the number of allowed prefixes is $O_\eta(H^\eta)$ by [R56 §3](../../round56/r56-X/report.md). Each prefix and block specifies the whole start. By (5), $b^{32}/n\gg1$ so $H\ll K^{2/3}$. Use (1) with $\max(1,K/H^{3/2})$, absorb the two subpower factors in $K^\epsilon$, and sum $K^{2/3}/H$ to get (3).

[Parameter replay](parameters.py) checks forward and inverse formulas; [endpoint test](transfer.py) includes partial losses. Neither proves the unlimited counting statement by finite sampling.
