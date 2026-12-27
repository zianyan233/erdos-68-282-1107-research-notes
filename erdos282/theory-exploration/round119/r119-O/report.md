SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R119-O | Rejected four-row CRT candidate with a fee

Goal: obtain one positive ordinary seed by [R103](../../round103/r103-O/report.md). A search using simultaneous critical-center equations gave one four-row candidate in the tested range, **not a counterexample**. It fails even the second visit at 269. No exclusion of isolated starts is intended.

Take a cyclic list of reduced heads, with fees whose product G is prime to the heads. For the construction keep every denominator a unit at each odd prime of the heads. Restrict to heads coprime to each other outside two. At a prime power $p^e$ exactly dividing one head X, rotate the list to X and absorb the cumulative fees, so the heads in a lap read
$$X,U,V,W,GX,GU.$$
In these coordinates each denominator B moves to $B(B+y)/x$ for consecutive lifted heads $x,y$. The division at X costs e digits, and there are only two places able to restore them, U and V. At least one lap must gain at least e digits to give a periodic nonpositive-loss certificate. Replacing the input at U or V by its exact critical center $-y/2$ then gives the same arriving denominator at GX modulo $p^e$ for at least one of the replacements. Indeed if the two gains are $u,v$ and $u\ge v$, the first replacement already agrees to depth $2u$ after U and loses nothing before GX; if $u<v$ use depth $2v$ from V.

The resulting inputs at W are respectively $V(V^2-4UW)/(16U^2)$ and $-W^2/(4V)$. The next value at GX must be $-GU$ modulo $p^e$. Thus one of
$$
 V^2(V^2-4UW)^2+256G U^5 W,\qquad W^3+16G U V^2
$$
must vanish modulo $p^e$. [find.cpp](find.cpp) uses these equations at **each** odd head prime, indexing one equation by $V/U$ to determine possible $W/U$ residues. It tries the fee patterns and parity filters shown in the source, not arbitrary periods or general inputs. [check.py](check.py) uses exact rational center substitutions for a separate short-range enumeration and for the candidate, then modular operations on the original unscaled row maps.

With all four heads at most 1100 the generator emitted only
$$
269,512,931,866;\qquad (1,1,1,5).
$$
At 269 the actual input residue must be $-512=26\bmod269$. Replacing at 512 gives 132 instead. Replacing at 931 gives 26, but 95 at the next visit. Since 269 has exponent one, even one derivative gain at either regular phase would force agreement after that row modulo $269^2$, still modulo 269 after the first division, hence through the next visit. Neither gain is possible on an infinite continuation. This rejects the proposed local stability at 269; it does not rule out expansion at that prime.

~~~
TMPDIR="$PWD" c++ -O3 -std=c++17 find.cpp -o find
python3 -B check.py --full
rm find
~~~

The one-visit filter was too weak even when all prime powers passed together. No more increases of this ceiling are proposed.
