from itertools import combinations
def prodroots(xs):
    g=[1]
    for t in xs:
        g=[a-t*b for a,b in zip([0]+g,g+[0])]
    return g

def pair(p,N,k,zero=False,nonzero=False,quiet=True):
    def m(x):return sum(a*b for a,b in zip(prodroots(x),N))%p
    for x in combinations(range(1 if nonzero else 0,p),k//2):
        if zero and x[0]!=0:continue
        if m(x*2):continue
        V=[m((x[:i]+x[i+1:])+x) for i in range(len(x))]
        if all(V):
            if not quiet:print(p,k,x,V)
            return x,V

def certificates():
    for p in range(7,59):
        if any(p%i==0 for i in range(2,p)):continue
        for a in range(5,p):
            yield p,'cauchy',a,[a*pow(a-i,-1,p)%p for i in range(5)],False
        yield p,'shift',0,[pow(i+2,-1,p) for i in range(5)],True
        if p<=19:
            ns=next(t for t in range(2,p) if pow(t,(p-1)//2,p)==p-1)
            for c in [0,1,ns]:
                yield p,'quad',c,[c,0,1,0,0,0,0],True
def data():
    for p,name,c,N,un in certificates():
        test=pair(p,N,4,nonzero=un)
        if not test and name=='quad':test=pair(p,N,6,nonzero=un)
        assert test,(p,name,c)
        x,V=test
        yield p,name,c,x,V
if __name__=='__main__':
    for p,name,c,x,V in data():
        print(p,name,c,','.join(map(str,x)),','.join(map(str,V)))
