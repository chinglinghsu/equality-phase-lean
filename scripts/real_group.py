"""Exact permutation action on signed real Pauli matrices for b=0."""
from sympy import Matrix, eye, diag, kronecker_product as kron
from sympy.combinatorics import Permutation, PermutationGroup
assert __debug__
X=Matrix([[0,1],[1,0]])
Z=diag(1,-1)
H=X+Z
P=[eye(2),X,Z,X*Z]
basis=[s*kron(x,y) for s in (1,-1) for x in P for y in P]
def permutation(g):
    # Normalization of H cancels in conjugation.
    inv=g.inv()
    return Permutation([basis.index(g*p*inv) for p in basis])
G=PermutationGroup([permutation(g) for g in
    (kron(H,eye(2)),kron(eye(2),H),kron(Z,eye(2)),kron(eye(2),Z),diag(1,1,1,-1))])
orders=[g.order() for g in G.derived_series()]
print('Projective orders:',orders)
assert orders==[1152,288,144,16,1]
