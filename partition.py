"""Exact cuts and degree blocks for the value-permutation chain (k >= n >= 1)."""
from fractions import Fraction as Q
from math import comb, factorial, perm

from kernel import der, partitions


def split(n):
    sizes = partitions(n)
    left = []
    remaining = sum(sizes) // 2
    for count in sizes:
        left.append(min(remaining, count))
        remaining -= left[-1]
    return sizes, left


def cut(n, k):
    """Sum across the canonical cut, without the stationary factor 1/B_n."""
    if not k >= n >= 1:
        raise ValueError("require k >= n >= 1")
    sizes, left = split(n)
    total = Q(0)
    for f in range(1, k+1):
        u = sum(a * perm(f, i) for i, a in enumerate(left))
        v = sum((b-a) * perm(f, i) for i, (b, a) in enumerate(zip(sizes, left)))
        assert u + v == f**n
        total += Q(der(k-f) * u * v, factorial(k-f) * factorial(f) * f**n)
    return total


def block(n, k, d=0):
    """Return layer indices and the degree-d matrix on column functions."""
    if not (k >= n >= 1 and 0 <= d <= min(k//2, n)):
        raise ValueError("empty degree or inadmissible parameters")
    sizes = partitions(n)
    layers = list(range(max(1, d), min(n, k-d)+1))
    matrix = []
    for i in layers:
        row = []
        for j in layers:
            entry = Q(0)
            for f in range(max(i, j), k-d+1):
                up = Q(comb(k-i, f-i) * der(k-f), factorial(k-i))
                down = Q(perm(f, j) * sizes[j], f**n)
                factor = Q(perm(k-f, d) * perm(j, d), perm(k-i, d) * perm(f, d))
                entry += up * down * factor
            row.append(entry)
        matrix.append(row)
    return layers, matrix
