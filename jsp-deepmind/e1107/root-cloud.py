"""BD 三叉根表的可重复整数实验。运行：python3 -B root-cloud.py
先固定 d,H 和 m，用一个模 p 的种子选 m（并不令 m 是整数立方），
随后取预定区间内第一批允许的 h，根表用两半三进制卷积，不枚举 H 或 n。
全程 Python 标准库。除显示字段外，全用整数；不对巨大 m 作素性或因数猜测。
"""
import sys, math, runpy, bisect, json, hashlib
if not __debug__: raise SystemExit("必须允许 assert")
base=runpy.run_path('free-fifth.py')
cr=base['cr']
g=5; j=1; b=4; w=g**6; F=980; S=720; B=w*S
W=10**5*w*(F+S*(j+2))
def prime(n):
    if n<2:return False
    if n%2==0:return n==2
    return all(n%q for q in range(3,math.isqrt(n)+1,2))
def allroots(m,p):
    q=p**5
    roots=[]
    for i in range(1,p):
        if (i**3-m)%p:continue
        r=i
        l=p
        for _ in range(4):
            r+=l*((m-r**3)//l*pow(3*r*r,-1,p)%p)
            l*=p
            assert (m-r**3)%l==0
        roots.append(r)
    assert len(roots)==3 and l==q
    return roots
def crt(r,n,s,p):return r+n*((s-r)*pow(n,-1,p)%p)
def model(J,ratio,seed):
    assert J>=2
    P=[]
    d=1
    v=0
    t0=1000+seed*101
    while len(P)<J:
        t0+=1
        if t0%3!=1 or not prime(t0):continue
        p=t0
        P.append(p)
        val=1+int.from_bytes(hashlib.sha256(f"BD:{seed}:{p}".encode()).digest(),'big')%(p-1)
        v=crt(v,d,val**3,p)
        d*=p
    # D0/d ∈ [2^30,2^31] 量级，便于以试除法逐个核对大素数 h。
    u=1
    while ratio*2**(4*u)<W*(d*2**30)**6:u+=1
    H=2**(6*u)
    m0=ratio*2**(10*u)
    m=m0+(crt((1+w*F*H)%B,B,v,d)-m0)%(B*d)
    assert m%2 and m%3==0 and m%5 and (m-w*F*H)%B==1
    assert H**5*ratio**3<=m**3<(ratio+1)**3*H**5
    D0=math.isqrt(cr(m//(H*W)))
    assert H*W*D0**6<=m<H*W*(D0+1)**6
    # 符合 (1) 上端 c=2/5 的充分检查，仅用 0.69<log 2<0.70，
    # log log m < 10（m 的比特数 < 10000），log 10<2.31。
    assert m.bit_length()<10000
    if not (3*len(str(ratio+1))*231*5*10 < 2*69*(m.bit_length()-1)):
        raise ArithmeticError('粗对数尺度未覆盖')
    return H,m,d,P,D0

def angles(Z,choices):
    tab=[0]
    for q,R in choices:
        scal=(Z//q)*pow(Z//q,-1,q)
        C=[scal*r%Z for r in R]
        tab=[(x+y)%Z for x in tab for y in C]
    return tab
def solve(H,m,d,P,D0,rep=4):
    roots=[(p**5,allroots(m,p)) for p in P]
    hmin=(D0+d-1)//d
    h=hmin+(-pow(d,-1,B)-hmin)%B
    tr=[]
    while h*d<=2*D0 and rep:
        if not prime(h) or not m%h:
            h+=B;continue
        assert h%3==2 and h>max(P)
        D=h*d
        assert (D+1)%B==0 and m>=H*W*(D//2)**6
        k=H*D
        l=(math.isqrt(5*(j*k)**2)-j*k)//4
        v1=l+k//40+1; v2=l+k//20-1
        U1=m-w*D**5*(F*k+S*v1)
        U2=m-w*D**5*(F*k+S*v2)
        tl=cr(U2-1)+1
        th=cr(U1)
        assert 0<tl<th and (tl-1)**3<U2<=tl**3 and th**3<=U1<(th+1)**3
        Z=B*D**5
        assert th-tl<Z
        r0=pow(m,pow(3,-1,(h-1)*h**4),h**5)
        assert (r0**3-m)%h**5==0
        shift=angles(Z,[(B,[1]),(h**5,[r0])])[0]
        J=len(P)
        left=angles(Z,roots[:J//2])
        right=angles(Z,roots[J//2:])
        one=th-(th-shift-left[0]-right[0])%Z
        fixed=(tl<=one<=th)
        right.sort()
        hits=0;found=None
        for x in left:
            start=(tl-shift-x)%Z
            stop=start+th-tl
            p0=bisect.bisect_left(right,start)
            if stop<Z:
                hits+=bisect.bisect_right(right,stop)-p0
            else:
                hits+=len(right)-p0+bisect.bisect_right(right,stop-Z)
            y=right[p0%len(right)]
            t=tl+(shift+x+y-tl)%Z
            if found is None and t<=th:found=t
        assert (hits==0)==(found is None)
        entry={'h':h,'single':fixed,'gap_den_floor':Z//(th-tl+1),'hits':hits}
        if found is not None:
            t=found
            v,rem=divmod(m-t**3-w*F*H*D**6,B*D**5)
            assert not rem and v1<=v<=v2
            assert t%B==1 and t**3%D**5==m%D**5
            x=4*v*v+2*j*k*v-j*j*k*k
            y=(2*j+1)**2*k*k+2*(2*j+1)*k*v-4*v*v
            z=(j+1)**2*k*k-2*(j+1)*k*v-4*v*v
            cert=H,m,j,g,1,t,x,y,z
            # 使用与 AI 共用的独立还原：检查根、各系数额外素数的吸收及最终精确总和。
            entry.update(base['verify'](cert))
            entry['tail_sha']=hashlib.sha256(hex(t).encode()).hexdigest()
            if '--cert' in sys.argv:
                print(json.dumps(dict(zip('H m j g A t x y z'.split(),map(hex,cert)))))
        tr.append(entry)
        h+=B
        rep-=1
    return tr
def run():
    nt=nc=nh=0
    for J,ratio,seed in [(12,10**3,1),(14,10**4,2),(16,10**5,3),(18,10**7,4),(18,10**9,5)]:
        H,m,d,P,D0=model(J,ratio,seed)
        print(json.dumps({'J':J,'roots':3**J,'Hbits':H.bit_length(),'mbits':m.bit_length(),'m/H^(5/3) floor':ratio,'P':P,'D0bits':D0.bit_length(),'A0':1,'a':1}),flush=True)
        out=solve(H,m,d,P,D0)
        assert len(out)==4
        for r in out:
            print(json.dumps(r),flush=True)
            nt+=1;nc+=int(r['single']);nh+=int(bool(r['hits']))
    print("h tested",nt,"fixed choice hits",nc,"full cloud nonempty",nh)
if __name__=='__main__':run()
