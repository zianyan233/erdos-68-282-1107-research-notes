SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


# R117-X | An unrestricted reset at every trace level still fails

The attempted counterexample was not a fixed-period telescope. Put
\(H=1/\sqrt R=h\sqrt{X^2-1}\), \(h>0\) rational, \(X>1\) rational. Use the root \(n=hX\), then either:

* move directly to \(Y=2X^2-1,\ h'=h/2\); or
* also subtract \(m=hX^2\), then move to the **same Y** with \(h'=hX/2=n/2\).

Both are exact identities by clearing the denominators. The second move would repair the dying coefficient by an arbitrarily large factor, with no preassigned switching pattern. We require every listed root integral and ordinary strict greedy. No infinite sequence of these moves exists.

Indeed the second move needs
\[
 m-hX\sqrt{X^2-1}=\frac{hX}{X+\sqrt{X^2-1}}<1,
\]
so \(h<2\). It must occur infinitely often: after a last such move, \(2X\) evolves by \(z\mapsto z^2-2\). If z is nonintegral its reduced denominator squares indefinitely and cannot divide the fixed numerator available in \(n=h z/2\); if z is integral, the 2-orders eventually are 0 or 1, insufficient for repeated halvings.

Consider a second move at a late root n. Then until another such move the parameters at distances \(j\ge1\) have \(h_j=n/2^j\). In particular the first \(J=\lfloor\log_2 n\rfloor\) subsequent states must have integral roots with these values: for \(j<J\) the second move is forbidden. Hence, if \(D=\mathrm{den}(2X)\) at the reset, \(D^{2^J}\mid n\). This forces \(D=1\) once n is large. If \(2X\) is odd, every subsequent trace stays odd. At the first ensuing reset the current \(h_j<2\) is then incompatible with integral \(h_j z_j/2\), since its denominator is dyadic and z is odd. If \(2X\) is even, after one iteration X is an odd integer forever. The next reset must have \(h_j=1\) by integrality, so it changes h to an odd half-integer and the following root is nonintegral. Both cases fail.

This only rules out the chosen exact mechanism; it gives no bound on the terminal height of a general rational trajectory.

