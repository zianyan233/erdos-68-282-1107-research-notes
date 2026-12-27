from math import factorial as A

def update(C,i):
    d=A(i)-1
    return sorted(x+i*(x%d) for x in C)

def gap(q,n,L):
    C=list(range(-L*q,(L+1)*q,q))
    for i in range(n,13):
        D=A(i)
        if D>L*q/4:break
        a=[(y-x,x,y) for x,y in zip(C,C[1:]) if -L*q/2<x<L*q/2]
        f,s,t=max(a)
        right=min(x for x in C if x>0)
        left=max(x for x in C if x<0)
        print('q n i',q,n,i,'maxgap',f,'frac %.6f'%(f/D),'LR',left,right)
        C=update(C,i)

if __name__=='__main__':
    for q,n in [(2,3),(15,3),(100,3),(119,5),(571,5),(13685,5)]:
        gap(q,n,20000)
