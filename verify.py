"""Independent finite checks for the partition and spectrum note."""
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product
from math import comb, factorial, lcm, prod
from pathlib import Path
import csv

from partition import block, cut, split


def canonical(w):
    seen = {}
    return tuple(seen.setdefault(x, len(seen)) for x in w)


def brute(n, k):
    """Enumerate each compatible permutation, then all output words."""
    words = list(product(range(k), repeat=n))
    parts = sorted({canonical(w) for w in words}, key=lambda p: (len(set(p)), p))

    def row(w, project, states):
        counts = Counter()
        choices = 0
        for pi in permutations(range(k)):
            fixed = [a for a in range(k) if pi[a] == a]
            if set(w).issubset(fixed):
                choices += 1
                for out in product(fixed, repeat=n):
                    counts[project(out)] += Q(1, len(fixed)**n)
        return [counts[x]/choices for x in states]

    matrix = [row(p, canonical, parts) for p in parts]
    assert matrix == list(map(list, zip(*matrix)))
    assert all(sum(r) == 1 for r in matrix)
    count = block(n, k)[1]
    mult = Counter(len(set(p)) for p in parts)
    for p, r in zip(parts, matrix):
        for q, value in zip(parts, r):
            i, j = len(set(p)), len(set(q))
            assert value * mult[j] == count[i-1][j-1]
    half = len(parts)//2
    assert sum(sum(r[half:]) for r in matrix[:half]) == cut(n, k)
    assert factorization(matrix, [([*range(1, n+1)], count, 1)])
    if len(words) <= 27:
        full = [row(w, tuple, words) for w in words]
        factors = []
        for d in range(min(k//2, n)+1):
            layers, mat = block(n, k, d)
            mult = comb(k, d) - (comb(k, d-1) if d else 0)
            factors.append((layers, mat, mult))
        assert factorization(full, factors)
        return 1
    return 0


def det_at(mat, x):
    """det(xI - mat) by clearing rows and fraction-free elimination."""
    a, scale = [], 1
    for i, row in enumerate(mat):
        c = lcm(*(v.denominator for v in row))
        scale *= c
        a.append([int(c*((x if i == j else 0)-v)) for j, v in enumerate(row)])
    prev, n = 1, len(a)
    for i in range(n-1):
        if not a[i][i]:
            r = next((r for r in range(i+1, n) if a[r][i]), None)
            if r is None:
                return Q(0)
            a[i], a[r] = a[r], a[i]
            scale = -scale
        for r in range(i+1, n):
            for j in range(i+1, n):
                v = a[i][i]*a[r][j] - a[r][i]*a[i][j]
                a[r][j], rem = divmod(v, prev)
                assert rem == 0
        prev = a[i][i]
    return Q(a[-1][-1], scale)


def factorization(mat, factors):
    n = len(mat)
    zeros = n - sum(len(layer)*mult for layer, _, mult in factors)
    assert zeros >= 0
    # Both sides have degree n. Check n+1 distinct integer arguments.
    return all(det_at(mat, x) == x**zeros * prod(
        det_at(block_matrix, x)**mult for _, block_matrix, mult in factors)
        for x in range(n+1))


def stirling(n, j):
    z = sum((-1)**(j-t)*comb(j, t)*t**n for t in range(j+1))
    a, r = divmod(z, factorial(j))
    assert r == 0
    return a


def audit(n, k):
    """Condition on the starting count, use inclusion-exclusion and throw balls."""
    sizes = [stirling(n, j) for j in range(n+1)]
    half = sum(sizes)//2
    left = [max(0, min(s, half-sum(sizes[:i]))) for i, s in enumerate(sizes)]
    assert (sizes, left) == split(n)
    right = [Q(0)]
    for f in range(1, k+1):
        r = [1]+[0]*f
        for _ in range(n):
            r = [0]+[j*r[j]+(f-j+1)*r[j-1] for j in range(1, f+1)]
        assert sum(r) == f**n
        right.append(sum(r[j]*Q(sizes[j]-left[j], sizes[j])
                         for j in range(1, min(f, n)+1))/f**n)
    total = Q(0)
    for i, a in enumerate(left):
        if a:
            probs = [sum(Q((-1)**h, factorial(h)) for h in range(k-i-y+1))
                     / factorial(y) for y in range(k-i+1)]
            assert sum(probs) == 1 and min(probs) >= 0
            total += a * sum(p * right[i+y] for y, p in enumerate(probs))
    bell = sum(stirling(n-1, j) for j in range(n))
    assert total == cut(n, k)
    assert not any(left[7:]) and half <= 13 * bell
    assert total > Q(104, 100)*bell if n == 13 else total < Q(98, 100)*bell
    return total, bell


def run():
    words = sum(brute(n, k) for n in range(1, 5) for k in (n, n+1))
    print("8 partition matrices and cuts agree with brute force")
    print("Characteristic polynomials agree for 8 partition and", words, "word matrices")
    with Path(__file__).with_name("diagonal.csv").open(newline="") as file:
        rows = list(csv.reader(file))
    expected = [["n", "B_previous", "C_numerator", "C_denominator"]]
    tested = 0
    for n in range(6, 14):
        for k in range(n, 16):
            c, b = audit(n, k)
            tested += 1
            if k == n:
                expected.append(list(map(str, (n, b, c.numerator, c.denominator))))
                print(f"n=k={n:2d}  floor(10000 C/B_previous) = {10000*c//b}")
    assert tested == 52 and expected == rows
    assert Q(13*2**10, factorial(10)) < Q(1, 100)
    print(tested, "cuts agree by two formulas. Table, margins and tail constant verified.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    run()
