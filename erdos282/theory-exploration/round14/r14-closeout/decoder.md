SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R14-O follow-up: the exterior residues recover a local address

**Status.** Additional paper argument and exhaustive finite certificate by the takeover session. Not part of the initial red-team audit. This strengthens the separator of [R14-O §§3.4–3.6](../r14-O/report.md); it does not decide the existence of an infinite ordinary entrance.

## Statement

Use the reconstructed positive integer tail, phases and fixed admissible exclusion set of R14-O. Let
$X_k=b_{8k+4}$, $R_k=A_{8k+4,1}\bmod 2197$. Then

* P if and only if $R_k$ is eventually periodic, with **any** finite period allowed. On P it is in fact eventually constant.
* On U, two equal length-$r$ blocks of $R$ in the same sufficiently late tail, starting at $k$ and $k+d$, $d>0$, $r\ge7$, force
$$
 X_{k+3+d}\equiv X_{k+3}\pmod{13^{2r-7}}.
$$
In particular the maximum match length at any **fixed** lag $d$ is $o(\log X_k)$ as $k\to\infty$ using the fixed-polynomial estimate (11) of the parent report. Nonperiodicity itself uses no such estimate.

## Proof

On U, write $C_k=11(X_k+X_{k+1}+11)/(X_k+11)^2$. The denominator is a unit at 13. By (12) of the parent report, after a finite transient the unit part $D_k=13^{-v_{13}(C_k)}C_k\bmod 13^3$ equals $c R_k$ for a single fixed unit $c$. We compare positions within one tail, so neither knowing $c$ nor choosing it uniformly across seeds is required.

A symbol describes the input residue to four rows. Starting at phase four the alphabets alternate $\{6,9\},\{4,11\}$. Each four-row block loses exactly one digit on either of its two simple disks. Indeed the secant numerator at row $i$ for two inputs agreeing modulo 13 is congruent to $2b_i+a_{i+1}$; along the legal residues listed in §2.2 it is a unit. Exactly one denominator in the four rows equals 13. This proves by induction that agreeing in the first $q$ symbols is equivalent to congruence modulo $13^q$.

A vertex is a five-symbol word, encoded by its unique residue $x\bmod 13^5$. An edge $x\to y$ moves one **lap**, hence two symbols, requiring overlap of three. It is a seven-symbol word. This admits 32 vertices and 128 edges. Compute
$$
 B=11(x+y+11)(x+11)^{-2}\bmod 13^5.
$$
If $B=0$, attach no restriction on $D_k$. Otherwise put $h=v_{13}(B)$, $a=\min(3,5-h)$ and require $D_k\equiv B/13^h\bmod 13^a$. This never drops a genuine path, including a flip of arbitrarily high order. It can admit spurious paths.

Form the directed product graph of ordered edge pairs. Keep a pair precisely when the two restrictions agree modulo the smaller precision (zero digits for no restriction). A pair of orbit segments with equal $R$-blocks necessarily gives a path in this graph. Repeatedly delete edges whose tail has no incoming edge or whose head has no outgoing edge, simultaneously per round. [The exact certificate](verify_decoder.py) enumerates all residues, cross-checks them by digit lifting, and checks all pairs:

|Pruning rounds|Remaining edges|
|---:|---:|
|0|1414|
|1|214|
|2|170|
|3|128|

The last set is **exactly** the 128 diagonal edges, checked as a set. Any edge with at least $j$ path edges on each side survives $j$ rounds, by induction. Thus the middle edge of any seven equal output labels is forced equal in the two paths. Of $r$ equal labels, the central $r-6$ edges agree. Each specifies seven symbols with shift two, hence $7+2(r-7)=2r-7$ agreeing symbols starting at $k+3$, as claimed.

Eventual periodicity at a fixed positive lag gives agreement to every precision from a single sufficiently late starting cut. This forces equal ordinary integers, contrary to strict growth. On P eventual constancy follows from §3.4. For the quantitative claim, the nonzero difference is the fixed lap polynomial $P_4^d(X_{k+3})-X_{k+3}$, and $\log X_{k+3}/\log X_k\to256^3$; invoke (11) only for a fixed $d$.

**Limitation.** There is no proof that the actual exterior products must become periodic. In particular an unrestricted nonperiodic output is not excluded. This is not an argument from randomness, nor from unbounded seed searches.

Reproduce from the lab root: `python3 -B theory-exploration/round14/r14-closeout/verify_decoder.py`.

## Stronger: quotient out the entire order-12 part

Even the projected labels $B_k=R_k^{12}\bmod 2197$ suffice. The output alphabet now has only 169 values, the units congruent to 1 modulo 13 (explicitly enumerated). On U, **seven consecutive projected labels determine the central six-symbol state for a fixed normalization**, and the comparison of any two segments on the same late tail works without knowing that normalization. More precisely it is the normalized label $c^{12}B_k$ which enters the decoder, with a fixed multiplier for a given tail.

Proof: encode six symbols at precision $13^6$ instead of five. There are 64 states; matching four overlapping symbols gives 256 edges. For each edge compute the valuation of $C$ up to six digits, strip it and raise its unit to the twelfth power, retaining exactly $\min(3,6-h)$ digits when $h<6$ and imposing no constraint otherwise. This is a necessary test for the normalized label, since exponentiation of units preserves congruence. Enumerate the 169 possible common projected units to build the paired graph. Simultaneous pruning now gives

|Rounds|Edges|Additional check|
|---:|---:|---|
|0|5960|all pairs compatible with at least one common label|
|1|602||
|2|348||
|3|304|every source vertex is diagonal|
|4|256|exactly the diagonal edges|

Consequently for $r\ge7$ matching projected labels, the $r-6$ central **source** states agree (the entire edge need not agree at round three). They give $6+2(r-7)=2r-8$ equal symbols from lap $k+3$. In particular:
$$
 B_{k+h}=B_{k+d+h}\quad(0\le h<r)
 \quad\Longrightarrow\quad
 13^{2r-8}\mid X_{k+3+d}-X_{k+3}.
$$
The same contradiction and the same fixed-lag quantitative conclusion follow. P is equivalent to eventual periodicity even of this projection. Thus on U infinitely many **distinct** exterior primes must satisfy $p^{12}\not\equiv1\pmod{2197}$ with contributing powers $p^{12f}\not\equiv1\pmod{2197}$, by the disjointness in §3.2. A finite list of primes cannot account for the nonconstant projected tail.

An additive formulation may be useful: set $a=(B-1)/13\bmod169$ and $L(B)=a-13a^2/2\bmod169$, with 2 inverted modulo 169. Multiplication of two such units sends $a,b$ to $a+b+13ab$, so $L$ is additive. It is injective by factoring the difference, since $1-13(a+b)/2$ is a unit. Therefore on U the sequence
$$
 \sum_{p^f\parallel A_{8k+4,1}} f L(p^{12})\pmod {169}
$$
cannot eventually satisfy any fixed-order deterministic recurrence on this finite alphabet: a repeated state would imply periodicity. There is no claim that prime disjointness forces such a recurrence. An independent constraint on this sum, rather than a reformulation of its evaluation via the active 13-coordinate, is still missing.

Certificate: `python3 -B theory-exploration/round14/r14-closeout/verify_character.py` from the lab root. This uses separate arithmetic for state enumeration and explicit common-label matching.
