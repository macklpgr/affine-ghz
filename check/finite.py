"""Exact small GHZ tests. Standard library only. Run without -O."""
from collections import Counter
from fractions import Fraction
from itertools import product


def spaces(bits):
    """Enumerate subspaces by adjoining a vector, deduplicating by point set."""
    seen = {frozenset([0])}
    pending = list(seen)
    while pending:
        space = pending.pop()
        yield space
        for v in range(1, 1 << bits):
            if v not in space:
                larger = space.union(x ^ v for x in space)
                if larger not in seen:
                    seen.add(larger)
                    pending.append(larger)


def cosets(space, bits):
    left = set(range(1 << bits))
    while left:
        rep = min(left)
        cell = frozenset(rep ^ x for x in space)
        left.difference_update(cell)
        yield cell


def dim(space):
    return len(space).bit_length() - 1


def paired_directions(space, n):
    return {v for v in range(1 << n) if v in space and v << n in space}


def obstructions(cell, n):
    """Eliminate the player-table variables in the OR equations over F_2.

    Each dependent row leaves an n-bit right side. Modulo an answer
    kernel N the system is consistent exactly when these all belong to N.
    """
    size = 1 << n
    pivots = {}
    residual = set()
    for point in sorted(cell):
        x, y = divmod(point, size)
        row = (1 << x) | (1 << (size + y)) | (1 << (2*size + (x ^ y)))
        rhs = x | y
        while row:
            j = row.bit_length() - 1
            if j not in pivots:
                pivots[j] = row, rhs
                break
            mask, value = pivots[j]
            row ^= mask
            rhs ^= value
        if not row:
            residual.add(rhs)
    return residual


def two_bit_value(weights, kernel):
    """Optimize directly, with arbitrary positive integer question weights.

    Add a common linear map to all replies and constants summing to zero.
    This bijection preserves errors and normalizes f(0), f(1), f(2), g(0)
    to zero. Enumerate all remaining f,g and optimize h by weighted modes.
    """
    alphabet = [min(c) for c in cosets(kernel, 2)]
    label = [alphabet.index(min(i ^ v for v in kernel)) for i in range(4)]
    pairs = [(*divmod(p, 4), w) for p, w in weights.items()]
    best = 0
    for a, b, c, d in product(alphabet, repeat=4):
        f, g = (0, 0, 0, a), (0, b, c, d)
        counts = [[0]*len(alphabet) for _ in range(4)]
        for x, y, w in pairs:
            counts[x ^ y][label[f[x] ^ g[y] ^ (x | y)]] += w
        best = max(best, sum(map(max, counts)))
    return Fraction(best, sum(weights.values()))


def check(n):
    kernels = list(spaces(n))
    totals = Counter()
    maxima = {}
    for space in spaces(2*n):
        k = paired_directions(space, n)
        m = dim(space)
        assert dim(k) >= max(0, 2*m - 3*n)
        for cell in cosets(space, 2*n):
            totals["flats"] += 1
            residual = obstructions(cell, n)
            for kernel in kernels:
                r = dim(k) - dim(k.intersection(kernel))
                assert (residual <= kernel) == (r == 0)
                totals["systems"] += 1
                totals["perfect"] += int(residual <= kernel)
                if n == 2:
                    expected = (1, Fraction(3, 4), Fraction(10, 16))[r]
                    value = two_bit_value(dict.fromkeys(cell, 1), kernel)
                    assert value == expected
                    key = m, n - dim(kernel)
                    maxima[key] = max(maxima.get(key, 0), value)
                    # Different cosets of K x K need not have equal mass.
                    weights = {p: 1 + min(p ^ (x << n) ^ y for x in k for y in k)
                               for p in cell}
                    assert two_bit_value(weights, kernel) == value
                    totals["optimizations"] += 2
    assert totals["flats"] == {2: 307, 3: 26387}[n]
    if n == 2:
        assert len(maxima) == 15
        for (m, rank), value in maxima.items():
            r = max(0, rank - 2*(2*n - m))
            assert value == (1, Fraction(3, 4), Fraction(10, 16))[r]
    print("n =", n, dict(totals))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    check(2)
    check(3)
