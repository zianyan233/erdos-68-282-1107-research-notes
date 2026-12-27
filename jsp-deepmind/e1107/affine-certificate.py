"""用预存的精确方向表，先少候选列，搜兼容剩余类而非只取短模。写出二元全参数 Lean 证书。"""
import runpy,json
globals().update({k:v for k,v in runpy.run_path('affine-table.py').items() if not k.startswith('_')})
b=6
D={int(i): clean({tuple(u):f for u,f in data}) for i,data in json.load(open(f'affine-b{b}.json')).items()}

def solve(ds,start=(0,1),best=None,lim=200000):
    budget=[lim]
    def step(ds,u,tab):
        nonlocal best
        if budget[0]<=0 or (best and best[0][1]<=u[1]):return
        budget[0]-=1
        if not ds:
            best=u,tab
            return
        choice=None
        adj={}
        for i in ds:
            dd=[]
            for v,out in ds[i]:
                a=join(u,*v)
                if a and (not best or a[1]<best[0][1]):dd.append((a,out))
            if not dd:return
            if choice is None or len(dd)<len(adj[choice]):choice=i
            adj[i]=dd
        for a,out in sorted(adj.pop(choice),key=lambda z:z[0][1]):
            step(adj,a,tab+[(choice,out)])
    step({i:list(fs.items()) for i,fs in ds.items()},start,[])
    return best,budget[0]

def abc(c):
    a,b,d=1,1,1
    for p,e in fac(c).items():
        if e%3==1:b*=p;e-=4
        elif e%3==2:d*=p;e-=5
        assert e>=0
        a*=p**(e//3)
    assert c==a**3*b**4*d**5
    return a,b,d

def produce(rows):
    ((r,q),tab)=rows
    print('rows',len(tab),'r',r,'q',q)
    L=['import AffineCert','import Mathlib.Tactic.IntervalCases','/-! 固定一个子格，立方步长整块四项表示。由 affine-certificate.py 生成。 -/','namespace Erdos1107.Affine.Block','open Nat Flex','set_option maxHeartbeats 1000000',f'def Q : ℕ := {q}',f'def R : ℕ := {r}','def root (t u : ℕ) := Q*t+R*u']
    for i,out in sorted(tab):
        assert r>max(abs(e) for d,e,l,k in out)
        vals=[]
        for d,e,l,k in out:
            assert (d*r+e)%l==0 and d*q%l==0
            vals.append((k,d*q//l,(d*r+e)//l))
        for X in range(6):
            for Y in range(4):
                n=q*X+r*Y
                assert sum(k*(h*X+v*Y)**3 for k,h,v in vals)==n**3+6*n*Y**2+i*Y**3
        print(i,vals)
        L.extend(['',f'theorem line{i} (t u : ℕ) (hu : 0<u) :',
            f'    PositiveFour ((root t u)^3+6*(root t u)*u^2+{i}*u^3) := by',
            '  refine lane (a:=Q) (b:=R) (d:=6) (f:='+str(i)+')'])
        for s,(k,h,v) in zip('pqrs',vals):
            L.append(f'    ({s}:=⟨{k},{h},{v}⟩)')
        for k,h,v in vals:
            x,y,z=abc(k)
            L.append(f'    ⟨by decide,by decide,{x},{y},{z},by decide⟩')
        L.append('    (by decide) (by decide) (by decide) (by decide) t u hu')
    L.extend(['',f'theorem block (t u j : ℕ) (hu : 0<u) (hj : j<{len(tab)}) :',
        '    SumOfRPowerful 3 ((root t u)^3+6*(root t u)*u^2+j*u^3) := by',
        '  apply positive_goal','  interval_cases j'])
    for i in range(len(tab)):L.append(f'  · exact line{i} t u hu')
    L.extend(['',f'theorem consecutive (t j : ℕ) (hj : j<{len(tab)}) :',
        '    SumOfRPowerful 3 ((Q*t+R)^3+6*(Q*t+R)+j) := by',
        '  simpa [root] using block t 1 j (by decide) hj',''])
    for i in range(len(tab)):L.append(f'#print axioms line{i}')
    L.extend(['#print axioms block','#print axioms consecutive','end Erdos1107.Affine.Block'])
    with open('AffineBlock.lean','w')as f:f.write('\n'.join(L)+'\n')

if __name__=='__main__':
    for n in range(26,12,-1):
        v,z=solve({i:D[i] for i in range(n)})
        print('length',n,'budget left',z,'found' if v else 'not found')
        if v:produce(v);break
