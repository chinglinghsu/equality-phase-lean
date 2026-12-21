"""Exact block check for the b=1 appendix. Run with Python 3 and SymPy."""
import sympy as sp
from sympy import I, diag, eye, sqrt, kronecker_product as tensor
assert __debug__
H = sp.Matrix([[1,1],[1,-1]])/sqrt(2)
S = diag(1,I)
Ha,Hc = tensor(H,eye(2)),tensor(eye(2),H)
Sa = tensor(S,eye(2))
Z = Sa**2
D = diag(1,1,1,-1)
U = D*Ha*Hc*D
V = D*Sa
J = Ha*Sa.H
swap = (Hc*D*Hc)*(Ha*D*Ha)*(Hc*D*Hc)
def con(w,p): return w*p*w.H
def comm(p,q): return con(p,q)*q.H
def check(p,q): assert (p-q).applyfunc(sp.expand)==sp.zeros(4)
A = -I*Sa*Ha*Sa*Ha
def leaf(r,s):
    # Each diagonal factor is a sum of two disjoint product exponents.
    T = eye(4)
    B = eye(4)
    for t in [0,1]:
        e = int(r==t)*int(s==t)
        T *= Sa**e
        B *= (-I)**e
    return B*T*Ha*T*Ha
def merge(p,q): return con(V.H,comm(p,con(U,q)))
def finish(p):
    w = con(J,comm(p,Z))
    return w*con(swap,w)
for r in [0,1]:
    for s in [0,1]:
        check(leaf(r,s),A if r==s else eye(4))
        check(merge(A if r else eye(4),A if s else eye(4)),A if r*s else eye(4))
check(swap,eye(4).extract([0,2,1,3],range(4)))
check(con(J,comm(A,Z)),-I*Z)
check(finish(A),diag(-1,1,1,-1))
check(finish(eye(4)),eye(4))
print('SymPy',sp.__version__,'PASS: 4 leaves, 4 merges, SWAP, signed readout, 2 final blocks')
from functools import lru_cache
check(A,tensor(sp.Matrix([[1-I,-1-I],[1-I,1+I]])/2,eye(2)))
@lru_cache(None)
def cost(m):
    return 8 if m==1 else 2*cost(m//2)+2*cost((m+1)//2)+20
for m in range(1,10001):
    p = 1 << (m.bit_length()-1)
    assert 3*cost(m)==44*(3*p*m-2*p*p)-20
    assert 4*cost(m)+30 <= 66*(m+1)**2
print('PASS: displayed matrix and 10000 tree costs')
