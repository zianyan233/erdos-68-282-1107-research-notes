SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# Product triples past their own denominator

Unlike R50, impose the height condition on the new value itself. For coprime b,a look at roots $b,a,ab$. Let $D=a^2+b^2+1$, $L=ab$. The value is $D/L^2$, and $N/q=\gcd(D,L^2)/L$. Both strict gaps must be tested. [Scan](product.py) found e.g. $b=41,a=2059$, actual value $3/5041$, last root 84419. The scan is for examples only; the starting lower bound and pruning are not a coverage claim.

Test the following propagation. Suppose $T\mid b^2+1$, $a^2-(kT-1)b^2=-1$, k positive. Then $T\mid a^2$, and the full value is $k/(a^2/T)$. With T,k fixed and a Pell unit congruent to one modulo T, subsequent solutions remain in this class but the first greedy gap FAILS for sufficiently large b: a is only linear in b. In fact one needs $b^3<6a^2$, hence $b<6(kT-1)$. This corrects the initial propagation guess. The formal product to denominator ratio is at least $T/\sqrt{kT-1}$. Taking $T=841,k=3$ gives the example. To make this unbounded one must vary T or use longer words. Determine which large $T/k$ are possible and how much of the transfer count in the original notes this mechanism can saturate. A constant times q does not defeat an arbitrary polynomial cutoff.

An arithmetic stress test only (the height cap above must still hold): if $kT=a_0^2+2$, take odd powers of $a_0+\sqrt{a_0^2+1}$. Mod T the real coefficient of the n-th power for n odd is $a_0(-1)^{(n-1)/2}B_n$ where $A_n+B_n\sqrt2=(1+\sqrt2)^n$. If $T\mid B_n$ then its new b automatically has square $-1$ modulo T by the norm. This requires $-2$ a square mod T; do not assume primality of quadratic polynomials.
