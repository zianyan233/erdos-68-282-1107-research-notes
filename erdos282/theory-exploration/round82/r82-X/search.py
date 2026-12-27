# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


from math import gcd, isqrt
import sys


def lifts(w):
    """All square roots of -1 modulo w^2."""
    if w == 1:
        return [0]
    if w % 4 != 1:
        return []
    return [r + w*((-(r*r+1)//w * pow(2*r, -1, w)) % w)
            for r in range(w) if (r*r+1) % w == 0]


def enumerate_hits(W):
    for w in range(1, W+1):
        residues = lifts(w)
        if not residues:
            continue
        h = 1
        while h**7 < 9**3 * w**5:
            if gcd(h, w) == 1:
                for r in residues:
                    step = w*w
                    lo = max(h+1, 2*w)
                    first = lo + (r*h-lo) % step
                    for s in range(first, 1 + 9*w**3//(h*h), step):
                        if (w**4-h**4) % s:
                            continue
                        u = (s*s+h*h)//step
                        if u < 11 or u % 4 != 1 or (u*u-1) % (4*s*h):
                            continue
                        if gcd(h, s) != 1:
                            continue
                        a = (u-1)//2
                        A = (u*u-1)//4
                        ell = A//(s*h)
                        m = ell*w*h
                        N = ell*w*s
                        if (m-1)**2 * u >= A*A:
                            continue
                        assert u*m*m*N*N == A*A*(m*m+N*N)
                        K = (w*w-h*h*u)//s
                        seq = [u,s]
                        for _ in range(7):
                            seq.append(K*seq[-1]+h*h*seq[-2])
                        assert seq[2] == w*w
                        assert all(seq[i-1]*seq[i+1]-seq[i]**2 == (-1)**(i+1)*h**(2*i)
                                   for i in range(1,len(seq)-1))
                        yield a, m, N, w, h, s, ell, K, seq
            h += 1


if __name__ == "__main__":
    assert __debug__
    upper = int(sys.argv[1]) if len(sys.argv) == 2 else 500
    hits = list(enumerate_hits(upper))
    for hit in hits:
        print(hit)
    print("w <=", upper, "hits", len(hits), "terminal coprime to 3", sum(bool(v[2]%3) for v in hits))

