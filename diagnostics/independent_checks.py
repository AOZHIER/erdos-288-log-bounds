"""Finite diagnostics for E288 R1. Run with Python 3.11+, standard library only."""
from fractions import Fraction as F
from math import comb, factorial, lcm
from decimal import Decimal as Dec, localcontext

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
# Generate coefficients via t/(exp(t)-1). Series lists include the constant.
N = 16
def mul(x,y):
    return [sum(x[i]*y[j-i] for i in range(j+1)) for j in range(N+1)]
def add(x,y):
    return [a+b for a,b in zip(x,y)]
def scale(x,k):
    return [a*k for a in x]
one = [F(1)]+[F(0)]*N
z = [F(0),F(1)]+[F(0)]*(N-1)
zero = scale(one,0)
def inv(x):
    y = [F(1)/x[0]]
    for j in range(1,N+1):
        y.append(-y[0]*sum(x[i]*y[j-i] for i in range(1,j+1)))
    return y
def sub(x,y):
    assert not y[0]
    v=zero
    for b in reversed(x):
        v=mul(v,y)
        v[0]+=b
    return v
def ex(x):
    assert x[0]==0
    y=[F(1)]
    for j in range(1,N+1):
        y.append(sum(i*x[i]*y[j-i] for i in range(1,j+1))/j)
    return y
def diff(x):
    return [i*x[i] for i in range(1,N+1)]+[F(0)]
def power(x,n):
    return one if not n else mul(x,power(x,n-1))
B=inv([F(1,factorial(i+1)) for i in range(N+1)])
S=[F(0)]+[-B[i]*factorial(i-1) for i in range(1,N+1)]
assert S[1:5]==[F(1,2),F(-1,12),0,F(1,120)]
G=ex(S)
for D,J in [(2,3),(2,8),(7,28)]:
    H=add(one,scale(z,F(J,D)))
    t=mul(z,inv(H))
    sw=sub(S,scale(z,F(1,D)))
    E=scale(inv(H),F(-J,D))
    right=add(sw,[F(0)]+[F(-J,D)**i/i for i in range(1,N+1)])
    for j in range(1,J+1):
        v=inv(add(one,scale(z,F(j,D))))
        right=add(right,scale(mul(z,v),F(1,D)))
        E=add(E,scale(mul(v,v),F(1,D)))
    assert sub(sw,t)==right
    assert sub(diff(sw),t)[:N]==mul(mul(H,H),add(diff(sw),E))[:N]
for lam in [F(0),F(1,3),F(1,7),F(1)]:
    f=one
    for _ in range(N):
        arg=scale(mul(z,inv(f)),lam)
        f=ex(add(S,scale(sub(S,arg),-1)))
    arg=scale(mul(z,inv(f)),lam)
    assert mul(f,sub(G,arg))==G
    assert f[1]==(1-lam)/2
    if lam==1: assert f==one
print("S shift through 16, U shift through 15, F identity through 16 (four parameters): OK")

# Direct expansion about w=-2/3 with P=c(w)Y_1^2+Y_2+Y_1.
# R^8 E and R^8 E' are polynomials. The pole at index 3 is cancelled
# by dividing out its own linear factor before doing any series division.
w=add(scale(one,F(-2,3)),z)
V=[add(one,scale(w,F(j,2))) for j in range(1,9)]
H=V[-1]
def times(vs):
    y=one
    for v in vs:y=mul(y,v)
    return y
R=times(V)
R8=power(R,8)
def div(i,s):
    return times([power(v,8-s if i==j else 8) for j,v in enumerate(V)])
RE=scale(div(7,1),-4)
RE1=scale(div(7,2),16)
for i in range(8):
    RE=add(RE,scale(div(i,2),F(1,2)))
    RE1=add(RE1,scale(div(i,3),F(-i-1,2)))
# Y_1*=H^4(Y_1+E')+8H^3(Y_0+E). Coefficient of Y_1 in Y_2* is 24 H^5.
rconst=add(mul(power(H,4),RE1),scale(mul(power(H,3),RE),8))
for b,c in [(0,0),(-4,6),(-2,5)]:
    a=1 if not c else 3
    cw=add(scale(one,a),add(scale(w,b),scale(mul(w,w),c)))
    ct=add(scale(power(H,2),a),add(scale(mul(w,H),b),scale(mul(w,w),c)))
    L=mul(ct,power(H,8))
    assert times([cw,R8,ct,power(H,8)])==times([R8,L,cw])
    main=scale(times([cw,ct,power(H,4),rconst]),2)
    reg=times([cw,R8,power(H,2),add(scale(power(H,5),24),power(H,4))])
    coeff=add(add(main,reg),scale(mul(R8,L),-1))
    assert coeff[:5]==[0]*5
    assert coeff[5]==-2*cw[0]*L[0]*F(3,2)**6*F(240,3**7)**8
    print("chosen c(w) coefficients", (a,b,c), "order 5:",coeff[5])
    if c: assert coeff[5]==F(-30208000000000000000000,19383245667680019896796723)

def rank(M):
    piv={}
    for row in M:
        for j in sorted(piv):
            row=[a-row[j]*b for a,b in zip(row,piv[j])]
        if any(row):
            j=next(i for i,t in enumerate(row) if t)
            piv[j]=[v/row[j] for v in row]
    return len(piv)
for D in (1,2):
    cols=[mul(power(z,i),power(sub(G,scale(z,F(1,D))),j)) for i in range(D+1) for j in range(5)]
    m=len(cols)
    assert rank(list(zip(*cols))[:m])==m
    print("D",D,"rank through",m-1,"=",m)

for d in range(2,35):
    for L in range(1,d):
        block=range(d-L+1,d+1)
        M=lcm(*block)
        Q=sum(F(1,k) for k in block).denominator
        assert M%comb(d,L)==0 and lcm(Q,*range(1,L))%M==0
for b in range(1,30):
    for h in range(1,35):
        M=lcm(*range(b+1,b+h+1))
        H0=lcm(*range(1,h+1))
        assert M%H0==0 and H0*comb(b+h,h)%M==0
for x,b,c,sgn in [(1,3,6,1),(2,6,20,1),(0,4,12,-1),(1,4,12,-1)]:
    assert (sum(F(1,i) for i in range(x+1,b+1))+F(sgn,c)).denominator==1
    for p in range(b//2+1,b+1):
        if all(p%i for i in range(2,p)): assert (c+sgn*p)%(p*p)==0
print("Divisibility grids and four signed cases: OK")
with localcontext() as ctx:
    ctx.prec=110
    gamma=Dec("0.57721566490153286060651209008240243104215933593992359880576723488486772677766467093694706329174674951463144724")
    for n in [1,2,10,50,200]:
        for K in range(1,11):
            v=2*(K//2+1)
            f=sum(F(1,i) for i in range(1,n+1))-sum(S[i]/n**i for i in range(1,K+1))
            rem=Dec(f.numerator)/Dec(f.denominator)-Dec(n).ln()-gamma
            q=S[v]/n**v
            assert 0<rem*Dec(q.denominator)/Dec(q.numerator)<1
print("50 remainder ratios: numerical spot checks only, not certified intervals")
