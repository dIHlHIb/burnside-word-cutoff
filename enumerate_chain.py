"""Direct permutation and word enumeration plus exact checks of conditional squared singular values."""
from itertools import combinations,permutations,product
from fractions import Fraction as Q
from math import comb
from collections import Counter
def mask(A):return sum(2**i for i in set(A))
def matrix(n,k,reported):
    C={}
    for u,row in reported:
        perms=0
        totals=Counter()
        for p in permutations(range(k)):
            Z=tuple(i for i,v in enumerate(p) if i==v)
            if u|mask(Z)!=mask(Z):continue
            perms+=1
            if Z not in C:C[Z]=Counter(mask(w) for w in product(Z,repeat=n))
            for v,a in C[Z].items():totals[v]+=Q(a,len(Z)**n)
        assert [totals[v]/perms for v,_ in reported]==row
    return len(reported)**2
def trace(k,i,f,j):
    # squared Hilbert-Schmidt norm of the conditional expectation operator
    sets=lambda size:[frozenset(x) for x in combinations(range(k),size)]
    A=frozenset(range(i))
    vals=Counter()
    for T in sets(f):
        if T>=A:
            for B in combinations(sorted(T),j):vals[B]+=1
    den=sum(vals.values())
    hs=Q(comb(k,j)*sum(x*x for x in vals.values()),den**2)
    predicted=Q(1)
    for r in range(1,min(i,k-i,j,k-j)+1):
        if r>k-f:continue
        predicted+=(comb(k,r)-comb(k,r-1))*Q(comb(i,r)*comb(j,r)*comb(k-f,r)**2,comb(f,r)**2*comb(k-i,r)*comb(k-j,r))
    assert hs==predicted,(k,i,f,j,hs,predicted)
