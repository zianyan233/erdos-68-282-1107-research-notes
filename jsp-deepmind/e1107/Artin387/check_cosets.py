"""Finite interface checks only. Not a test of GRH or of the analytic theorem."""
from math import gcd,lcm,prod
from itertools import product
def factors(q):
    p=2
    while p*p<=q:
        if q%p==0:
            yield p
            while q%p==0:q//=p
        p+=1
    if q>1:yield q
def units(m):
    return [i for i in range(1,m+1) if gcd(i,m)==1]
def check(b,q):
    M=lcm(b,q)
    P=[p for p in factors(q) if p%3==1 and b%p]
    def lab(x): return tuple(pow(x,(p-1)//3,p) for p in P)
    # Enumerate the full quotient; compare to explicit cubic solutions.
    labels={(x%b,lab(x)) for x in units(M)}
    assert len(labels)==len(units(b))*3**len(P)
    reps={lab(x):x for x in units(M) if x%b==1}
    assert len(reps)==3**len(P)
    count=0
    for u in units(q):
        a=reps[lab(u)]
        assert gcd(a,q)==1 and a%b==1
        for p in P:
            assert any((a*v**3-u)%p==0 for v in range(1,p))
        count+=1
    return count
cases=list(product((9,18,63,117),(1,2,3,7,13,19,35,49,63,91,117,169,7*13*19)))
print('modulus pairs:',len(cases),'unit targets:',sum(check(b,q) for b,q in cases))
# Asymptotic exponents measured in half-powers of R: n~R^(37/2), G~R^14.
q=100
assert 2*3*(4+2)*q+37<37*q and 37*(3*q+2)<28*4*q
assert 28*4<37*3+2
print('q=100: new inequalities strict; old even with P^1 fails for K=HR')
