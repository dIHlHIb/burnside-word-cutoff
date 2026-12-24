"""Rational used-set kernel by conditioned fixed-point counts and incidence operators."""
from math import comb,factorial
from fractions import Fraction as Q
from itertools import combinations

def der(m):
    a,b=1,0
    for j in range(2,m+1):a,b=b,(j-1)*(a+b)
    return b if m else a
def partitions(n):
    row=[1]
    for i in range(1,n+1):
        row=[0]+[row[j-1]+j*row[j] for j in range(1,i)]+[1]
    return row

def labels(k,j):return [sum(1<<x for x in a) for a in combinations(range(k),j)]
def matrix(n,k):
    st=partitions(n)
    U=[i for j in range(1,n+1) for i in labels(k,j)]
    rows={}
    count={u:bin(u).count('1') for u in range(1<<k)}
    for x in U:
        i=count[x]
        row=dict.fromkeys(U,Q(0))
        for f in range(i,k+1):
            weight=Q(der(k-f),factorial(k-i)*f**n)
            for v in U:
                j=count[v]
                r=count[x|v]
                if r<=f:row[v]+=comb(k-r,f-r)*weight*factorial(j)*st[j]
        assert sum(row.values())==1
        rows[x]=row
    for u in U:
        for v in U:
            a,b=count[u],count[v]
            assert rows[u][v]*st[a]/comb(k,a)==rows[v][u]*st[b]/comb(k,b)
    return [[u,[rows[u][v] for v in sorted(U)]] for u in sorted(U)]
