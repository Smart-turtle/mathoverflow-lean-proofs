# Two unconditional power-saving slices for MO-498924

2026-12-17 · Smart-turtle research log · AI-assisted paper proofs, not Lean-checked. These results assume explicit additional restrictions on the approximating pairs; neither proves the registered LTS statement.

## 1. A fixed finite set may support either the coordinates or the norm

Let α be a real algebraic integer of degree at least two with monic minimal polynomial P in Z[t], and let F(A,B)=B^deg(P) P(A/B). Fix a finite set S of primes not dividing P(0) disc(P). For a nonzero integer v write v_S=∏_{p∈S} p^v_p(v), a positive integer even when v is negative.

For nonzero A and positive B with gcd(A,B)=1 and |α−A/B|≤1, every δ>0 gives

    |α−A/B| ≥ c(α,S,δ) (ABF(A,B))_S / B^(2+δ).

Proof. At the real place use the independent linear forms A−αB and B, whose absolute product is B²|α−A/B|. At a prime p in S, choose:
- If p∤F(A,B), use the coordinate forms A and B.
- If p|F(A,B), reduction of the monic form shows p∤B. Because P(0) is a unit, p∤A. The residue of A/B gives a simple root, since p∤disc(P), and lifts uniquely to a root ρ in Z_p by Hensel. This root is algebraic over Q. Division by t−ρ gives an integral p-adic quotient taking a unit value at A/B because its reduction there is P'(A/B). Hence v_p(A−ρB)=v_p(F(A,B)). The independent forms A−ρB and B have p-adic absolute product p^(−v_p(F(A,B))).

At every p the product is 1/(ABF(A,B))_p. There are only finitely many possible systems of forms: S is fixed and each polynomial has finitely many roots in Q_p. The two-dimensional [p-adic Subspace Theorem, Theorem 1.1 in Evertse's notes](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf#page=1) applied to each system bounds the product over the places below by a positive constant times max(|A|,B)^(−δ), outside finitely many lines. Each rational line contains at most one primitive point with B>0. The full product is nonzero at every such point because α and each chosen ρ are irrational over Q and A and B are nonzero; shrink the constant to include the exceptions. Finally max(|A|,B)≤max(1,1+|α|)B on this approximation region.

For nonzero x and positive y, put U=x^m, V=y^n, g=gcd(|U|,V), A=U/g, B=V/g. Near α the resulting bound is

    |α−x^m/y^n| ≥ c · g²(ABF(A,B))_S / y^(2n+nδ).

In particular, for a fixed 0<κ≤n, on pairs with g²(ABF(A,B))_S ≥ y^κ the exponent 2n−κ works in the sense of MO-498924, taking δ=ε/n. Distant pairs and x=0 have a fixed positive gap. Equivalently the gain factor is g_(outside S)² U_S V_S F(A,B)_S: the S-part of cancellation in the coordinates exactly accounts for the S-part of g². This includes power-sized smooth parts in the norm even when x and y themselves are coprime and prime to S. It neither controls prime factors that keep moving outside S, nor permits choosing S after seeing the approximation.

## 2. Bases may move when the inputs are themselves high powers

Suppose |x|=a^r and y=b^s with integers a,b≥2 and r,s≥1. For fixed m,n and a real algebraic irrational α, near α and for g=log y≥1, one has

    |α−x^m/y^n| ≥ |α| exp(−C(α,m,n) g²(1+log g)/(rs)).

Indeed if the signs differ the error is already at least |α|. Otherwise set t=|x|^m/y^n and β=|α|. Close enough to β, t/β is in [1/2,3/2]. The nonzero logarithmic form is m r log a − n s log b − log β. Its nonvanishing follows from irrationality of β. The fixed real number field Q(β) contains all three positive bases. In the fixed-dimension real form of [Matveev's bound](https://doi.org/10.1070/IM2000v064n06ABEH000314), the height parameters for the rational integer bases can be taken proportional to log a and log b, the third parameter depends only on β, and the logarithm of the largest absolute coefficient is O(1+log g): n s≤n g/log 2, and m r≤O(g) from closeness. The bound for the logarithmic form yields the same bound up to an absorbable fixed factor for |t/β−1|, since |log u|≤2|u−1| on [1/2,3/2]. Now log a=log|x|/r=O(g/r) and log b=g/s. Finite small y and points outside the close region can be absorbed in constants.

Thus along a family on which rs / (log y (1+log log y)) tends to infinity as y grows, η=0 works (all positive ε). A sufficient fixed condition is (log a)(log b)≤(log y)^(1−θ) for any fixed 0<θ<1: one can use the sharper bound C(log a)(log b)(1+log log y) from the same proof. Unlike a fixed smoothness restriction, the bases a,b and the primes dividing them are allowed to vary. The hypothesis still misses ordinary primitive inputs, for example r=s=1.

Neither the p-adic Subspace Theorem nor Matveev's theorem has been imported into an LTS submission. The remaining unrestricted case is open in this project.
