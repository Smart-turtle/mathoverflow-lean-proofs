#!/usr/bin/env python3
"""Exact arithmetic controls for IntegerSlopePerturbation.md; not the proof."""

def main():
    us = [150 + 211*i for i in range(128)]
    us += [100000 + 35323*i for i in range(64)]
    count = 0
    for u in us:
        for k in range(-12, 13):
            b = abs(k)**5
            if not b or 44*b > u:
                continue
            z, U = u*u + 2*k*u, u**3 + 3*k*u*u
            three_P = 6*k*k*u*u + 4*k**3*u - 5*k**4
            lo, hi = (5*b, 11*b) if k > 0 else (-11*b, -5*b)
            center = (3*z*z - three_P)*u
            target = U**4 * (3*u)**3
            assert (center-hi)**3 <= target <= (center-lo)**3, (u,k)
            count += 1
    residues = 0
    for u in range(16):
        for k in range(16):
            if not ((u | k) & 1):
                continue
            r = 3*u**4 + 12*k*u**3 + 6*k*k*u*u - 4*k**3*u + 5*k**4
            if (u & 1) and (k & 1):
                assert r % 16 == 6
            else:
                assert r % 8 == (3 if u & 1 else 5)
            residues += 1
    print(f"{count} signed bounds; {residues} parity classes")

if __name__ == "__main__":
    main()
