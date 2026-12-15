#!/usr/bin/env python3
"""Exact finite search for |x^4-2*y^6| <= K, 0 <= x, 1 <= y < 2^end."""
import argparse
from math import isqrt


def iroot3(n):
    lo, hi = 0, 1 << ((n.bit_length() + 2) // 3)
    while lo < hi:
        m = (lo + hi + 1) // 2
        if m**3 <= n:
            lo = m
        else:
            hi = m - 1
    return lo


def search(k, end):
    assert k >= 1 and end >= 1
    for e in range(end):
        h = 1 << e
        L, U = h**3, 8*h**3 - 1
        Q = L // isqrt(k)
        if Q == 0:
            for y in range(h, 2*h):
                for x in range(isqrt(isqrt(2*y**6 + k)) + 1):
                    norm = x**4 - 2*y**6
                    if abs(norm) <= k:
                        yield (x, y, norm)
            continue
        p0, q0, p, q = 1, 0, 1, 1
        while 2*q + q0 <= Q:
            p0, q0, p, q = p, q, 2*p+p0, 2*q+q0
        q1 = 2*q+q0
        # With A=x^2 and B=y^3, |A-sqrt(2)*B| <= k/L.
        # Adjacent continued-fraction columns are unimodular.
        # Cramer's rule and the convergent errors give these integer bounds.
        R, S = q0*k//L + U//q + 1, q*k//L + U//q1 + 1
        sign = p*p-2*q*q
        assert abs(p*q0-p0*q) == 1 and abs(sign) == 1
        assert p0*p0-2*q0*q0 == -sign and p*p0-2*q*q0 == -sign
        for r in range(-R, R+1):
            for s in range(-S, S+1):
                norm = sign*(r*r-2*r*s-s*s)
                if abs(norm) > k:
                    continue
                A, B = r*p+s*p0, r*q+s*q0
                if A < 0 or not L <= B <= U:
                    continue
                assert A*A-2*B*B == norm
                x, y = isqrt(A), iroot3(B)
                if x*x == A and y**3 == B:
                    yield (x, y, norm)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--k", type=int, default=64)
    parser.add_argument("--end", type=int, default=128)
    args = parser.parse_args()
    for row in sorted(search(args.k, args.end), key=lambda row: (row[1], row[0])):
        print(*row)
