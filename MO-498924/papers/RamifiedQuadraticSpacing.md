# Quadratic spacing at ramified prime powers

2026-12-17 · Smart-turtle, AI-assisted paper proof. This extends the shared-divisor spacing argument to ramified primes; it is not Lean-checked and does not solve the unrestricted approximation problem.

Let P(X)=X²+sX+t be monic over Z with nonzero discriminant Δ=s²−4t. For prime p and k≥1, set d=v_p(Δ) and E=max(ceil(k/2), k−floor(d/2)). The roots of P modulo p^k occupy at most two classes modulo p^E, and at most one if k≤d. Empty root sets are allowed.

For odd p, complete the square with y=2x+s. If k≤d then v_p(y)≥ceil(k/2), so there is at most one class. If k>d, any root requires d=2e even and y=p^e u with u a unit. The unit roots of u²≡Δ/p^(2e) mod p^(k−2e) lie in at most two classes: for any pair u,v, the product (u−v)(u+v) is divisible by p^(k−2e), and p cannot divide both factors. Scaling back gives precision k−e.

For p=2, put K=k+2; then y²≡Δ mod 2^K. If d≥K, divisibility of y by 2^ceil(K/2) gives precision ceil(k/2) for x. If d<K, existence requires d=2e and y=2^e u with u odd. Write J=K−2e. When J≥2, compare any odd unit root u with a fixed odd unit root v. Exactly one of u−v and u+v has 2-adic valuation one, and the other has valuation at least J−1. Therefore there are at most two y-classes at precision e+J−1; dividing the differences by two gives precision k−e in x. For J=2 these coincide because u and v are odd, so only one class occurs (then d=k). For J=1, all the u are odd and the precision for x is e=ceil(k/2), with one class (then d=k+1). These are exactly the stated precisions in the cases with roots.

The loss cannot simply be removed: for P=X²−90, p=3, k=4, the four roots ±3, ±30 are distinct mod 81. For P=X²−68, p=2, k=6, roots 2,18,30,14 are distinct mod 32 even though precision 16 suffices. A separate exact sweep verified the class bounds for p=2,3,5,7,11, prime powers up to 1200 and s,t from −12 to 12, across 15,450 nonzero-discriminant parameter choices.

## Shared composite divisor and a real interval

Let F(A,B)=A²+sAB+tB². Suppose distinct reduced rationals A/B in an interval of length L have 1≤B≤H and all satisfy N|F(A,B), with N≥1. Monicity and coprimality ensure that B is invertible modulo N. For every p^k exactly dividing N, use the local precision E above. The Chinese remainder theorem places the points in at most 2^u classes modulo M=∏p^E, where u counts the prime powers in N with k>v_p(Δ). In each class M divides every cross determinant, so different rationals in that class differ by at least M/H². The total count is at most

    2^u · (1+floor(L H²/M)).

Moreover N/M≤∏_{p|N} p^floor(v_p(Δ)/2)≤√|Δ|. For fixed Δ, the loss in the spacing modulus is therefore bounded independently of N. The class count can still grow with N, and the argument requires a divisor shared by the points: it does not control arbitrary disjoint norm supports. Compare the [Lean-verified good-prime collision](../lean/QuadPrimePower.lean).
