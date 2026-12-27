SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R58-X | Bounds in terms of the true denominator square part

With [R57](../../round57/r57-X/report.md) notation, put $b=\max\{d:d^2\mid q\}$. At every prime of r, $v(w)=2v(r)+v(nm)$ exactly. Thus $r^2\mid w$, and $w/r\mid b$. Since $(s,r)=1$, the new divisor identity implies
$$ s\mid (w/r^2) X G,\qquad z\le w X G/r^3 .$$
It follows that $F\le X+(w/r)^6X^3$; in the large n range where $X\le 2w^2$ this saves $r^{12}$ in (1), giving $n\ll b^{32}$ instead of $b^{44}$. Seek a further gain by using the square factors coming from X in q; specifically $q=wnm/(kl)$, $kl\mid(w^2F+Y)/X$. When $w=r^2$, $X$ coprime to w, $Y=X$, $s=X^2$, one formally gets $H=1+r^6 X^2$, $A=H^2+r^2 X^2$, $B=r^2 H^3+2r^4 X^2 H+X^2$, $n=XA,m=XB,N=rAB$, $q_*=r^2 X^2 AB$, $a_*=1+r^4 H$. For $X=r^4+1$ the cancellation removes X. Does a large root genuinely survive with small b, can such a triple be reached from a squarefree predecessor, or does the predecessor congruence of [R56](../../round56/r56-X/report.md) force a contradiction? Verify all powers before using.
