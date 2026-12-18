#!/usr/bin/env python3
"""Exact controls for the arithmetic perturbation windows; no float or external package."""
from math import isqrt

def icbrt(n):
    lo, hi = 0, 1 << ((n.bit_length() + 2)//3)
    while hi-lo > 1:
        m = (lo+hi)//2
        if m**3 <= n:
            lo = m
        else:
            hi = m
    return lo

def check():
    small = large = retained = 0
    for D in (2,3,5,6,7,10,13,29):
        for u in (10**3,10**4,10**5,10**6,10**7,10**8):
            m = icbrt(u*u//(128*D))
            for a in sorted(set((0,1,-1,m,-m,m//2,-(m//2)))):
                if abs(a)>m:
                    continue
                w=u**3+3*u*a
                z=u*u+2*a
                assert w*w == z**3-3*a*a*z-2*a**3
                L=D*(z*z-2*a*a)
                n=D**3*w**4
                assert (2*L-1)**3 < 8*n < (2*L+1)**3
                small += 1

            # Floor(u^(3/4)) obtained with integer square roots.
            A=isqrt(isqrt(u**3))
            stride=max(1,A//500)
            for a in range(A,2*A+1,stride):
                z=u*u+2*a
                num, den=4*D*a**3,3*z
                # Check the sufficient large-window phase condition exactly.
                frac=num%den
                large+=1
                if not den <= 4*frac <= 3*den:
                    continue
                # Taylor remainder may not be small for small u or large D.
                # Verify the subcondition |D K_* - 2Da² - F| < 1/8 exactly.
                w=u**3+3*u*a
                n=D**3*w**4
                Cnum=D*(z*z-2*a*a)*den-num
                if not (8*Cnum-den)**3 < (8*den)**3*n < (8*Cnum+den)**3:
                    continue
                q=icbrt(n)
                assert (8*q+1)**3 <= 512*n <= (8*q+7)**3
                retained+=1
    print(f"small controls: {small}; larger phase checks: {large}; exact retained controls: {retained}")

if __name__ == "__main__":
    check()
