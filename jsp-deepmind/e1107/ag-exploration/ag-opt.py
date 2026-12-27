from ag import *
import subprocess as sp
def test(A):
 y=list(map(str,A))
 x=sp.check_output(['./ag-six',*y]).split()
 e,d=float(x[1]),float(x[3]);return (e*1.112+d*.46, e,d)
A=[.9,.7,.7,.8,1.9,1.5]
for i in range(3):
 for j in range(6):
  b=A[j]
  opt=test(A); val=b
  for k in range(1,10):
   if k==5:continue
   A[j]=round(b*(1+(.17/(i+1))*(k-5)),2)
   t=test(A)
   if t<opt:opt,val=t,A[j]
  A[j]=val
 print(A,opt)
print('5',test(A[:-2]+[1]+A[-2:]))
