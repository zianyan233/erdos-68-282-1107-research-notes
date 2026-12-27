from hankel68 import data, hankel, F, factorial, prod
import sys
def scan(high=6):
    bad=[]
    for L in range(2,high+1):
        M,H,c,A=data(L)
        P=prod(A[i]-1 for i in A if i<L)
        for rr in range(0,min(M,6)):
            out=[]
            for s in range(7):
                a=hankel(L,M-rr,H,s)
                b=hankel(L,M-rr,H+1,s)-a
                char='0' if not a else '=' if not b else '-' if a*b>0 else '+'
                out.append(char)
                if rr==0:
                    assert char=='-' and b/a>=(A[L]-1)*P**2
                    assert (H-a/b).denominator>=P
                elif char!='-' and len(bad)<5:
                    bad.append((L,rr,s,char, str(-a/b) if b else 'const'))
            print('L',L,'r=M-'+str(rr),''.join(out),flush=True)
    print('first exceptions',bad)
if __name__=='__main__':scan(int(sys.argv[1]) if len(sys.argv)>1 else 6)
