SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

# R120-O | Stopped a graph realization argument

The desired contradiction was to turn the [R116](../../round116/r116-O/report.md) lattice into an increasing positive integral network, where a fixed initial numerator a bounds every new edge. The required network **need not extend**, even on an ordinary prefix with all heads at least their initial value. This stops the argument before it could address termination.

Use the form $a\sum n_i z_i^2-b(\sum z_i)^2$. At a cut with raw head A, denominator B, digit n and next head $Y=An-B$, the new Schur pivot is $aY/A$. Realize the old lattice by vertices whose sum is zero, omitting any one as root to obtain an integral basis, and with negative pairings equal to nonnegative edge weights. Try to split any one vertex t in two at each step, keeping the others unchanged. This would make the original construction into a nested positive network, not just unrelated graphs at each cut.

Omit t. Let M be the old Gram matrix, $\lambda$ the vector of sums of original coordinates of the old basis vectors, and $p=M^{-1}b\lambda$. One new vertex must be $w=e_{\rm new}+z$ for an old integral combination z (swap the two split parts to choose the sign). Its weights to the retained vertices are $c=M(p-z)$, required to lie between 0 and $M\mathbf1$ coordinatewise. Hence $\theta=p-z$ lies between 0 and 1: the inverse of a positive graph minor is nonnegative by the minimum principle. The new internal edge must have weight
$$
 aY/A+c^T\theta-\sum c_i.
$$
The denominator of p divides A, and its residues determine every option: take representatives in $[0,1]$, allowing both choices at ties. To update, the new coordinate of the next p is $B/Y$ by block elimination, since $b+b\lambda^Tp=aB/A$ by the pivot formula. The old coordinates become $p+\theta B/Y$. Thus residues, in units $1/Y$, are obtained by multiplying $A\theta$ and the appended A by n modulo Y, while the unsplit root part has residue zero. Changing the omitted vertex just translates the residues. This also proves the denominator assertion by induction.

[graph.py](graph.py) checks the literal no-fee prefix of $8/29709$ with heads $8,11,16,13,16,11$. The numbers of available split histories at lengths one through four are **1,2,2,0**. Even if the digits are replaced by arbitrary allowed root signs $An^2+Z=0\bmod 2Y$ for the following head Z, the counts are **2,8,16,0**. That congruence follows from $An^2+Z=Y(n+n')$ with both digits odd. The split failure therefore occurs also on the projected repeating word of [R30](../../round30/r30-O/report.md), before asking if a single ordinary integer could stay on it. This is only a rejection of the network argument.
