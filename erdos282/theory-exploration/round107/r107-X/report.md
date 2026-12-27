SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


# R107-X | Trying to synthesize a rational nonterminating orbit

No solution. This is a failed construction search, **not a reduction of general orbits to polynomial models**, nor a claim that every member of this model is excluded.

I allowed the remainder and both roots to have a varying geometric factor at each iteration. A desired identity is
$$
 F=R/S^2,\quad R=x^2+e,\qquad F-1/N^2-v/U^2=\lambda F(G).
$$
Here $N,S,U$ are monic of degrees $r,r+1,2r-1$, $r\ge4$, $\gcd(R,S)=1$, $G$ cubic, $v,\lambda$ nonzero rational squares. Along a divergent orbit $t_{i+1}=G(t_i)$ the roots would be $\lambda^{-i/2}|N(t_i)|$ and $\lambda^{-i/2}|U(t_i)|/\sqrt v$. If all were integers on a tail, this would disprove termination: both log ratios $(2r-1)/r$ and $3r/(2r-1)$ exceed $3/2$ and the geometric multipliers are negligible against cubic iteration. Thus the first term left after a subtraction is $o(n^{-3})$ and the strict inequalities hold on that tail.

A four-parameter description works regardless of r. The intermediate $V=RN^2-S^2$ has degree four and leading coefficient v. With $z=x+\sqrt R$, the product of $S+\sqrt R\,N$ with its conjugate under $z\mapsto-e/z$ equals $-V$. Its highest and lowest Laurent exponents therefore differ by four when $e\ne0$. The highest is $r+1$, so $S+\sqrt R\,N=z^{r-3}P_4(z)$ with the leading coefficient fixed. Now $U=[SN/\sqrt{V/v}]_{\ge0}$ at infinity and $W=V U^2-v S^2N^2$ must have degree $2r$. Write $B=SNU$. Then
$$
 W S(G)^2=\lambda R(G) B^2.
$$
One can solve for the cubic at infinity: for $w=\operatorname{lc}W$, $E=(w B^2/W)^{1/(2r)}$ monic at infinity, $\gamma=\operatorname{lc}G$ and $s_j=[x^{r+1-j}]S$,
$$
 E=\gamma^{-1}(G+s_1/r+[(s_2-e/2)/r+(1-r)s_1^2/(2r^2)]/G+\cdots).
$$

I used these relations for synthesis over small fields in orbit.cpp. No nondegenerate identity was recovered for $e=\pm1$ in the runs below; bad reduction or other degree patterns are not addressed. For r=4, prime 7, verify.py independently enumerates the monic first roots and then **all cubics** after the two leading cancellations; no Laurent parametrization or E-series filter. The first two counts match: 1008 and 23 for e=1; 756 and 6 for e=-1. In each case zero identities. This is an instruction to change route, not evidence about high terminal roots.

    c++ -std=c++17 -Wall -O3 orbit.cpp -o test
    ./test 7 4 8
    ./test 11 4 12
    rm test
    python3 -B verify.py

The search skips r divisible by the characteristic. Arithmetic is for the specified small sizes only.
