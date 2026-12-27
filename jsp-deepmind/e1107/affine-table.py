"""积累可复用的整级数公式，寻找同一多项式上短模覆盖和连续偏移表。"""
import runpy
import sys
globals().update({k:v for k,v in runpy.run_path('affine-fast.py').items() if not k.startswith('_')})
def get(A,D,b,M):
    lanes={a:{} for a in range(M)}
    for a,u,out in fast(A,D,b,range(M)):
        if u not in lanes[a]:lanes[a][u]=out
    return lanes

def merge(sets,lim=8000):
    tab={(0,1):[]}
    for i,fs in sets.items():
        nt={}
        for t,l in tab.items():
            for (r,q),out in fs.items():
                u=join(t,r,q)
                if u and u not in nt:
                    nt[u]=l+[(i,(r,q),out)]
        if not nt:break
        if len(nt)>lim:nt=dict(sorted(nt.items(),key=lambda p:p[0][1])[:lim])
        tab=nt
    v=min(tab,key=lambda u:u[1])
    return v,tab[v]

def clean(rows):
    out={}
    for u,f in sorted(rows.items(),key=lambda p:p[0][1]):
        r,m=u
        if not any(m%q==0 and r%q==a for a,q in out):out[u]=f
    return out
if __name__=='__main__':
    A,D,b,M=map(int,sys.argv[1:5])
    sets=get(A,D,b,M)
    print('counts',[(i,len(u)) for i,u in sets.items()])
    import json
    json.dump({i:list(v.items()) for i,v in sets.items()},open(f'affine-b{b}.json','w'))
    print('union upper',[(i,round(sum(1/q for a,q in clean(u)),4))for i,u in sets.items()])
    v,l=merge(sets)
    print('longest prefix',v,len(l))
    for row in l:print(row)
