SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R104-O | Rejected common quadratic reference

**Route to the original question.** Seek a nonreal quadratic point Z returning under the denominator maps of a cyclic head/fee word, not itself an ordinary denominator. If at each odd prime dividing a head there is a possibly different embedding into the local field giving legal tests, and the return derivative has nonnegative order there, then a sufficiently small ball around each selected point maps into itself. Indeed all intermediate tests are stable on a sufficiently small ball, and the higher powers of the return difference absorb the finitely many coefficient denominators. When even heads have order at most two, and the odd-to-odd dyadic tests hold, the CRT construction in R103-O would provide a fixed ordinary infinite seed. This does not require the small positive integer itself to be a quadratic point.

**Failed design.** For the search take odd parts squarefree, active odd primes always units in denominators, and fees not divisible by active primes. Every proposed periodic algebraic point and every image is integral at all finite places: negative order would at least double in magnitude forever. Also its modulus is below 4x at head x, since a largest normalized modulus at least four would strictly increase on the next row. Put T and N for trace and norm. The images are given by
~~~
T'=(T(T+r)-2N)/(xg),  N'=N(N+rT+r^2)/(xg)^2.
~~~
At an odd prime p of x the chosen embedding gives Z=-r modulo p. If the conjugate is also a unit then it gives the same residue by integrality, so p squared divides the discriminant and T=-2r modulo p. Otherwise its previous value was zero modulo p because the incoming raw gap was divisible by p and the incoming divisor a unit; hence the conjugate at x has order at least two. Thus p squared divides N and T=-r modulo p. These tests permit early pruning of a search anchored at the least odd head. They are not sufficient.

[gaussian.cpp](gaussian.cpp) with arguments **3 351 1500 80** gave 4,534,212 anchors, 4,977,866 calls, 2,539,517 passing the immediate residue gate and no candidate longer than two rows. Earlier two-row returns cannot make this construction work: a recurrent odd head prime sees one loss and no possible compensating derivative zero in its two rows. This is a failed search, not a nonexistence theorem. No common quadratic hypothesis is required of an actual counterexample. The project should not continue by simply increasing this cap.
