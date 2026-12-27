"""AN — F_p[z] 上逐项联络、曲率、张量作用，保留迹异常反例。"""
from itertools import product
def put(v,t,x,p):
    if (y:=(v.get(t,0)+x)%p): v[t]=y
    elif t in v: del v[t]
def D(letters,x,p):
    y={}
    for (u,idx),v in x.items():
        put(y,(u,idx),u*v,p)
        for j,a in enumerate(letters):
            i=idx[j]
            to=0 if i+1==a else i+1
            key=idx[:j]+(to,)+idx[j+1:]
            put(y,(u+(a if to==0 else 0),key),v*a,p)
    return y
def psi(letters,x,p):
    y=x
    for _ in range(p): y=D(letters,y,p)
    for t,v in D(letters,x,p).items(): put(y,t,-v,p)
    return y
def vec(idx,u=0): return {(u,idx):1}
def trial(p,K):
    Cs={}
    nrows=nt=nn=0
    for a in range(1,K+1):
        tr={}
        for i in range(a):
            y=psi((a,),vec((i,)),p)
            Cs[a,i]=y
            for (t,(j,)),v in y.items():
                if j==i: put(tr,t,v,p)
            for s in (1,4,p,p+2):
                assert psi((a,),vec((i,),s),p)=={(t+s,j):v for (t,j),v in y.items()}
            for _ in range(a-1): y=psi((a,),y,p)
            if a%p: assert y=={(a*p,(i,)):pow(a,a*p,p)}
            else: assert y=={}
            nrows+=1
        assert tr==({p:1} if a==1 else {})
    for word in [(1,1),(1,2),(2,3),(1,1,2),(1,2,3),(2,3,4)]:
        for idx in product(*(range(a) for a in word)):
            y={}
            for j,(a,i) in enumerate(zip(word,idx)):
                for (t,k),v in Cs[a,i].items():
                    put(y,(t,idx[:j]+k+idx[j+1:]),v,p)
            assert psi(word,vec(idx),p)==y
            nt+=1
    # 错误的变体：两个指数副本只伸缩第一个，不保横截对角线。
    diag=(1,1); scaling=(2%p,1)
    assert diag[0]*scaling[1]!=diag[1]*scaling[0]
    # a=2 时只看 exp 对 2 次对称幂的曲率谱不总能分块。
    if p>=3:
        A=vec((0,))
        shifted=psi((2,),A,p)
        assert psi((2,),shifted,p)=={(2*p,(0,)):4%p}
        assert psi((1,1),vec((0,0)),p)=={(p,(0,0)):2}
        nn+=1
    print(f'p={p} rows={nrows} tensor={nt} collision={nn}')
if __name__=='__main__':
    for p in [2,3,5,7,11,13,17,19]: trial(p,8)
