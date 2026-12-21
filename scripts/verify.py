"""Reproduce the finite checks in the manuscript. Python 3.9+ and NumPy."""
from itertools import product
import platform
import numpy as np

I = np.eye(2, dtype=complex)
H = np.array([[1, 1], [1, -1]]) / np.sqrt(2)
T = np.diag([1, np.exp(1j*np.pi/4)])
Q = T @ H
CZ = np.diag([1, 1, 1, -1])
CNOT = np.kron(I,H) @ CZ @ np.kron(I,H)

def comm(a,b):
    return a @ b @ a.conj().T @ b.conj().T

def tree(tests):
    if len(tests) == 1:
        u,w,special = tests[0]
        # One product for z=0. Two disjoint indicators for a bit comparison.
        def amp(a):
            terms = ([(1-2*a)*(u==0)] if special else
                     [(1-2*a)*(u==d)*(w==d) for d in (0,1)])
            return 1j ** (sum(terms) % 4)
        return np.diag([amp(0), amp(1)])
    cut = len(tests)//2
    return comm(H @ tree(tests[:cut]) @ H, Q @ tree(tests[cut:]) @ Q.conj().T)

def pairs(x,y,n):
    return [((x>>t)&1, (y>>t)&1,False) for t in range(n)]

def circuit(n):
    # The first bit of each register is active. All other bits are fixed.
    worst = 0.
    for i,k in product(range(1<<(n-1)),repeat=2):
        def root(z):
            tests = [(z,0,True)]+pairs(i,k,n-1)
            cut=len(tests)//2
            return comm(tree(tests[:cut]),H@tree(tests[cut:])@H)
        if n == 1:
            actual=np.diag([(-1)**sum((a==d)*(c==d) for d in (0,1))
                            for a,c in product(range(2),repeat=2)])
        else:
            middle=sum(np.kron(root(z),np.diag([1-z,z])) for z in range(2))
            actual=CNOT@middle@CNOT
        target=np.diag([(-1)**(i==k and a==c) for a,c in product(range(2),repeat=2)])
        worst=max(worst,float(np.linalg.norm(actual-target,2)))
    print(f'n={n} blocks={4**(n-1)} maximum block spectral error {worst:.4e}')
    if worst>1e-10: raise AssertionError(n)

def rs(n,q,K,L):
    # Encode with low-to-high base-q digits, evaluating at 0,...,L-1.
    assert 2**n<=q**K and L<=q and not (L & (L-1))
    assert all(q%i for i in range(2,int(q**.5)+1))
    d=2**n
    coeff=(np.arange(d)[:,None]//(q**np.arange(K)))%q
    word=(coeff @ np.array([[pow(t,j,q) for t in range(L)] for j in range(K)]))%q
    lo,hi=L,0
    for i in range(d-1):
        counts=(word[i+1:]==word[i]).sum(axis=1)
        lo=min(lo,int(counts.min()))
        hi=max(hi,int(counts.max()))
    assert hi<=K-1
    # The target-corrected diagonal has phase zero. Other phases are
    # in [0,pi*hi/L]. Endpoints attained, optimal rotation is the midpoint.
    print(f'n={n} q={q} K={K} Q={L} matches={lo}..{hi} R<={L*q} fixed={2*np.sin(np.pi*hi/(2*L)):.8f} optimized={2*np.sin(np.pi*hi/(4*L)):.8f}')

def lucas():
    from math import comb
    checks=0
    for b in range(7):
        q=2**b
        # Sample integral and half-integral endpoints, including wraparound.
        for twice_u in range(-2*q,2*q+1):
            s=-(twice_u//2+1)+8*q
            for m in range(-2*q,2*q):
                offset=(2*m-twice_u)%(4*q)
                if offset in (0,2*q): continue
                assert comb(m+s,q)%2==int(offset>2*q)
                checks+=1
    print('Lucas interval checks',checks)

if __name__=='__main__':
    print(platform.python_version(),np.__version__)
    lucas()
    for n in range(1,8): circuit(n)
    for args in [(8,17,2,16),(12,17,3,16),(12,37,3,32),(13,67,3,64)]: rs(*args)

def bounds(n):
    from math import comb
    def cost(m,special):
        if m == 1:
            return 1 if special else 2
        return 2*(cost(m//2,special)+cost(m-m//2,False))+4
    high,low=1,0
    while comb(high+4,4)<2**(n-1): high*=2
    while low<high:
        mid=(low+high)//2
        if comb(mid+4,4)<2**(n-1): low=mid+1
        else: high=mid
    return low,2**(n-1)-1,(cost(n,True)-2 if n>=2 else 2)

if __name__=='__main__':
    for n in [8,9,10,11,20,40,47,48,49,50,51,52,53,64]:
        print('n, digit, locked, circuit:',n,*bounds(n))
    for idx in range(2):
        print('First strict separation',idx,next(n for n in range(2,101) if bounds(n)[idx]>bounds(n)[2]))

# Keep products and both positions' H counts separate.
from functools import lru_cache
@lru_cache(None)
def internal(n, special):
    if n == 1:
        return (1 if special else 2), 0
    u = n//2
    p,a = internal(u,special)
    q,b = internal(n-u,False)
    return 2*(p+q)+4, 2*(a+b)+8

def full_counts(n):
    if n == 1:
        return 2,0,0
    p,a = internal(n,True)
    return p-2,a-4,4

if __name__ == '__main__':
    for n in range(1,2001):
        p,a,c = full_counts(n)
        k = 1 << (n.bit_length()-1)
        assert sum(internal(n,False)) == 18*k*n-12*k*k-4
        assert 4*(p+a+c) <= 27*n*n
        if n <= 100:
            assert bounds(n)[2] == p
        if n >= 64:
            assert (8*n*n)**4 < 2**(n-1)
        if n in (1,2,10,49,64,2000):
            print('n, products, H_a, H_c, total:',n,p,a,c,p+a+c)
    print('Cost checks passed for n=1..2000')
