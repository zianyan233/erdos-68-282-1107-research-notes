SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R121-O | Rejected staggered center return

[arcs.cpp](arcs.cpp) attempts to generate a **single** stable ordinary progression by choosing the next head through residue constraints instead of choosing the whole cycle first. On five consecutive heads $A,B,C,D,E$ (no fees), for each odd prime power of D try a derivative gain two or three rows before the D division. Driving the critical center $-C/2$ at B, or $-B/2$ at A, to the required D-coordinate gives the respective congruences
$$
 C^3+16 B^2 E=0,\qquad B^2(B^2-4AC)^2+256 A^4 C E=0.
$$
Each therefore prescribes E modulo that prime power, where denominators used are units. The code branches among these choices, applies additional local filters and the dyadic necessary test, then looks for a return. This is a restrictive generator only.

With arguments **230 8** the candidate was
$$
 (19,36,53,64,123,32,53,56).
$$
[check.py](check.py) verifies each selected residue opportunity directly with rational centers, but **it fails at two**. The denominators there are odd; at an odd-to-even step the valuation of $2b+x_{\rm next}$ is exactly one since all the even heads here are multiples of four. At an even-to-odd step it is zero. This gives total gain 4 against 16 lost digits each lap, contrary to the desired [R103](../../round103/r103-O/report.md) stability. No ordinary orbit was obtained. No extension of these search limits is proposed.

~~~
TMPDIR="$PWD" c++ -O3 -std=c++17 arcs.cpp -o arcs
./arcs 230 8
python3 -B check.py
rm arcs
~~~
