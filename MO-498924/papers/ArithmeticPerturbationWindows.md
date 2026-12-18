# Arithmetic perturbation windows for approximating \(\sqrt D\) by \(x^2/y^3\)

**Paper proof, 2026-12-18; no Lean verification.** This note gives elementary lower bounds in two explicit families of numerators. The bound is uniform over all positive integer denominators in each family. It does not give a bound for unrestricted numerators.

Fix a nonsquare integer \(D\ge 2\). For integers \(u\ge 1\) and \(a\), write
\[
 U=u^3+3ua,\qquad z=u^2+2a,\qquad x=DU.
\]
Write \(\|v\|=\operatorname{dist}(v,\mathbb Z)\) for real \(v\).

**Theorem.**
1. There are \(c_D>0\) and \(u_D\) such that if \(u\ge u_D\), \(|a|\le c_Du^{2/3}\), and \(y\ge1\) is an integer with \(\gcd(D,y)=1\), then
   \[
   \left|\sqrt D-\frac{x^2}{y^3}\right|\ \ge\ \frac{3\sqrt D}{8y^2}.
   \]
2. Fix \(0<\delta<1/3\), and set \(A=\lfloor u^{1-\delta}\rfloor\). For all sufficiently large \(u\) (depending on \(D,\delta\)), a positive proportion of the integers \(a\in[A,2A]\) satisfy
   \[
   \left\|\frac{4Da^3}{3(u^2+2a)}\right\|\ge\frac14.
   \]
   For every such \(a\) and every integer \(y\ge1\), without a coprimality condition,
   \[
   \left|\sqrt D-\frac{x^2}{y^3}\right|\ \ge\ \frac{3\sqrt D}{32y^2}.
   \]

## The exact centre and its expansion

In both ranges, \(U,z>0\) for sufficiently large \(u\). Define
\[
 K_*=z^2-U^{4/3},\qquad K=z^2-\frac{y^2}{D}\in D^{-1}\mathbb Z.
\]
The algebraic identity
\[
 U^2=z^3-3a^2z-2a^3
\]
gives the exact formula and expansion
\[
 \begin{aligned}
 K_*&=z^2\left[1-\left(1-\frac{3a^2}{z^2}-\frac{2a^3}{z^3}\right)^{2/3}\right]\\
 &=2a^2+\frac{4a^3}{3z}
     +O\!\left(\frac{a^4}{z^2}\right).
 \end{aligned}
\]
The implied constant is absolute when \(|a|/z\le 1/4\): for \(h=3a^2/z^2+2a^3/z^3\), one has \(|h|\le 7/32\), and Taylor's theorem on that interval gives \(1-(1-h)^{2/3}=2h/3+O(h^2)\). In particular, the expansion and its error are independent of \(y\).

Let \(W=U^{2/3}\) and \(s=y/\sqrt D\). The difference-of-powers identity gives
\[
 |W^3-s^3|
 = |W^2-s^2|\frac{W^2+Ws+s^2}{W+s}
 \ge \frac34s\,|K-K_*|.
\]
Indeed, \(W^2+Ws+s^2=(W+s)^2-Ws\ge 3(W+s)^2/4\). Since \(W^3=U^2\) and \(D^2s^3=\sqrt D\,y^3\), it follows for every \(y\ge1\) that
\[
 \left|\sqrt D-\frac{x^2}{y^3}\right|
 \ge \frac{3D^{3/2}}{4y^2}\,|K-K_*|. \tag{1}
\]

## Small perturbations: the primitive window

Choose \(c_D\le1\) so that \(8c_D^3/3\le 1/(4D)\). In the first range, \(z\ge u^2/2\) for sufficiently large \(u\), whence
\[
 \left|\frac{4a^3}{3z}\right|\le \frac{8c_D^3}{3},
 \qquad \frac{a^4}{z^2}=O_D(u^{-4/3}).
\]
Enlarging \(u_D\) if needed gives \(|K_*-2a^2|\le1/(2D)\). On the other hand, \(\gcd(D,y)=1\) gives \(D\nmid y^2\). In particular, this condition holds whenever \(\gcd(x,y)=1\), since \(D\mid x\). Thus \(K\) is a noninteger in \(D^{-1}\mathbb Z\), and \(|K-2a^2|\ge1/D\). Consequently \(|K-K_*|\ge1/(2D)\), and (1) proves the first bound.

## Larger perturbations: a positive proportion with a residue gap

For \(a\in[A,2A]\), the expansion is uniform and \(D a^4/z^2=O_D(u^{-4\delta})\). For sufficiently large \(u\) this error, with its implied constant, is at most \(1/8\). The residue condition then yields
\[
 \operatorname{dist}(D K_*,\mathbb Z)
 \ge \left\|\frac{4Da^3}{3z}\right\|-\frac18
 \ge\frac18,
\]
using \(2Da^2\in\mathbb Z\). Hence \(|K-K_*|\ge1/(8D)\) for every \(y\), and (1) proves the second bound.

It remains to count the \(a\) satisfying the residue condition. On the real interval \([A,2A]\), put \(F(v)=4Dv^3/[3(u^2+2v)]\). Its derivative is
\[
 F'(v)=\frac{4D}{3}\frac{v^2(3u^2+4v)}{(u^2+2v)^2}
 \asymp_D A^2/u^2.
\]
The range \(F([A,2A])\) therefore has length \(\asymp_D A^3/u^2\), which tends to infinity, and contains \(\gg_D A^3/u^2\) full unit intervals \([j,j+1]\). Each inverse image of \([j+1/4,j+3/4]\) has length \(\gg_D u^2/A^2\), which also tends to infinity. For large \(u\), each such disjoint interval contains at least half its length in integers. Multiplying the two lower bounds gives \(\gg_D A\) acceptable integers \(a\).

## Scope

The parameter \(a\) in the second window grows with \(u\), and no restriction is imposed on the primes dividing \(y\). However, both windows use the special family \(x=D(u^3+3ua)\); the second also discards its near-resonant parameters. The argument therefore gives restricted bounds for the \((m,n)=(2,3)\), \(\alpha=\sqrt D\) case of [MathOverflow 498924](https://mathoverflow.net/questions/498924/diophantine-approximation-with-powers), not a complete solution.

## Exact checks

Run `python3 computations/arithmetic_perturbation_check.py` from the project directory. This uses only integer arithmetic: for instance, \(D K_*=Dz^2-\sqrt[3]{D^3U^4}\), so rational interval membership can be checked by cubing integer endpoints after clearing denominators. The replay checked 336 small perturbations and 21,560 larger phase samples, including 10,634 retained larger samples whose grid separation was checked exactly. These are finite controls, not the proof or a measured limiting proportion.
