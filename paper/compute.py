"""Check the half-frequency example by integer arithmetic on periods."""

# Standard Library
from itertools import combinations

# First Party
from ouropen_emit import Emitter


def passes(n, ones):
    # At d=1/2 a cyclic tail has denominator 2**n - 1.
    for t in ones:
        numerator = sum(1 << ((t - i) % n) for i in ones)
        if 6 * numerator < (1 << n) - 1:
            return False
    return True


def count(m):
    n = 2 * m
    return sum(passes(n, ones) for ones in combinations(range(n), m))


def main():
    out = Emitter()
    for m in range(1, 7):
        total = count(m)
        out.check(f'period_{2 * m}', total == 2 * (2**m - 1))
        out.emit(f'count{m}', total, note=f'Feasible half-density words of length {2*m}')
    out.save()


if __name__ == '__main__':
    main()
