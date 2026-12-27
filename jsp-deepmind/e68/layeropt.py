"""候选列数量：精确最小值小样本、移去幂前后的商同余与攻击。"""
from math import factorial,gcd,lcm
def support(M,K):
    I=[];i=2;a=2
    while a-1<=K*M:
        d=a-1
        if M%d:
            w=M
            while w%a==0:w//=a
            y=(K*w)//d
            assert (K*M//d-y)%K==0
            if y:I.append(i)
        i+=1;a*=i
    return I
def attack():
    for N in range(3,9):
        k=(N+1)*(N+2);m=factorial(N)
        v=support(m,k)
        least=min((len(support(x,k)),x) for x in range(m,m*(N+1)))
        print('N',N,'factorial',v,'min',least,'min-set',support(least[1],k))
def check():
    L=1
    for j in range(1,54):
        L=lcm(L,j)
        for a in range(1,60):
            for k in (1,2,3,7,11):
                g=gcd(factorial(a),factorial(j)**k)
                assert (factorial(j)*L**2)**a % (g**j)==0
    print('overlap tests', 53*59*5)
if __name__=='__main__':
    attack()
    check()
