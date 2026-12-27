SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R36-O | Decode the critical CRT deficit using the next exact subtraction

In [R35](../../round35/r35-O/report.md) at $D=9/2$, denote the four consecutive numerators by $a,x,y,z$ and the first choices by $p,3r$. Then $a/H\to c$, $x/H\to1/3$, $y/H,z/H\to2/9$, $a p-b=x$, $bp=3(xr-y)$ and $bpr\equiv-z\bmod y$ because cancellations are 1,3,1. The barrier for p and r attains $(1-o(1))pr$.

Let $Y=rj$ be its orientation divisible by r, $Y\equiv-1\bmod p$, $Y\equiv1\bmod3$, $0<Y<3pr$. For the smaller orientation $Y$ take $\delta=1$, otherwise $\delta=2$. Then $e=j-\delta p$ satisfies $|e|r\le pr-h+1$, so $e=o(p)$. Since $xr\equiv y\bmod p$ we have
$$ f=(e y+x)/p\in\mathbb Z,\quad |f|=o(y),\quad (f,y)=1,\quad
 x^3(a-f)^2+3z f^4\equiv0\bmod y .$$
The last relation comes from $[p(ap-x)]^2\equiv-3xz\bmod y$ by multiplying by $f^4$. [Three-step check](decode.py) tests the identity on actual reductions with unit conditions, not claiming primality or criticality. Seek a nontrivial lower bound on $|f|/y$ using $2x-3y=o(y)$ and the next small jumps, or prove which local relaxations admit small f. Keep the initial exact congruence $fp\equiv x\bmod y$; merely finding a root of the quartic does not reconstruct the original choices.
