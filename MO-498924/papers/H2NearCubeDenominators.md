# Pointwise H2 bounds for noncube denominators near a cube

**Paper proof, 2026-12-20; not Lean-verified.** This concerns [MO-498924.R1.H2](https://lefttosolve.com/p/mo-498924.R1.H2), namely \(\alpha=2\sqrt2\), numerator exponent \(3\), and a positive noncube denominator raised to exponent \(2\). Write
\[
 E(x,y)=\left|2\sqrt2-\frac{x^3}{y^2}\right|.
\]
For integers \(z\ge 2\), the following bounds hold for **every** integer \(x\), with no coprimality condition.

| Family | Conditions on the nonzero integer parameters | Pointwise bound |
|---|---|---|
| A: \(y=z^3+a\) | \(0<4|a|\le z\) | \(E(x,y)\ge |a|^2/(100y^2)\) |
| B: \(y=z^3+kz\) | \(0<8|k|^3\le z^2\) | \(E(x,y)\ge |k|^3/(100y^2)\) |
| C: \(y=z^3+kz+a\) | \(ka\ne0,\ 16k^2\le z|a|,\ 64|ka|\le z\) | \(E(x,y)\ge |ka|/(8y^{5/3})\) |

Each family has \(0<|y-z^3|<z^2\), so \((z-1)^3<y<(z+1)^3\) and \(y\ne z^3\). For C, \(|a|\le z/(64|k|)\) and \(1024|k|^3\le z^2\) imply \(0<|kz+a|\le (65/64)|k|z<z^2\); for A and B the claim is immediate from their bounds. In all cases \(y\ge z^3/2\) (since \(z\ge2\) and the shift has magnitude \(<z^2\)), \(z^2\le 2y^{2/3}\), and \(z\le2y^{1/3}\).

## Reduction to the distance from an integer

Put \(s=\sqrt2\), \(u=x/y^{2/3}\), and \(F=2y^{4/3}\). For all real \(u\),
\[
 |s+u|\le (s+u)^2+s^2+u^2=2(s^2+su+u^2).
\]
Indeed \(v^2+2\ge |v|\) for real \(v\). Factoring the difference of squares and of cubes gives
\[
 |2-u^2|\le 2|2\sqrt2-u^3|,\qquad
 E(x,y)\ge\frac{|F-x^2|}{2y^{4/3}}. \tag{1}
\]
If \(P\in q^{-1}\mathbb Z\), \(F=P+R\) and \(|R|\le1/(2q)\), then for any \(j\in\mathbb Z\), \(|F-j|\ge |R|\): this is equality for \(j=P\), and otherwise the triangle inequality gives \(|F-j|\ge1/q-|R|\). We apply it to the integer \(j=x^2\) even if \(P\) happens to be that square.

For \(f(t)=(1+t)^{4/3}\) and \(|t|\le 1/2\), we have
\[
 \frac8{27}\le f''(t)\le\frac89,\qquad
 \frac{32}{243}\le -f'''(t)\le\frac{32}{27}.
\]
These follow from the derivative formulas and \(1/2\le 1+t\le3/2\). Write \(t=(y-z^3)/z^3\); then \(F=2z^4 f(t)\).

## A. Small additive shifts

The degree-one Taylor polynomial gives \(P=2z^4+(8/3)za\in(1/3)\mathbb Z\). Its remainder obeys
\[
 (8/27)a^2/z^2\le R\le (8/9)a^2/z^2\le 1/18.
\]
The grid bound applies. Equation (1) and \(z^2\le2y^{2/3}\) yield \(E(x,y)\ge(2/27)|a|^2/y^2\), stronger than the displayed A bound.

## B. Shifts divisible by the cube root

The degree-two polynomial is \(P=2z^4+(8/3)kz^2+(4/9)k^2\in(1/9)\mathbb Z\). The third derivative has fixed negative sign, so the remainder has sign \(-\operatorname{sgn}(k)\), and
\[
 (32/729)|k|^3/z^2\le |R|\le (32/81)|k|^3/z^2\le 4/81<1/18.
\]
The grid bound and (1) yield \(E(x,y)\ge(8/729)|k|^3/y^2\), again stronger than shown in the table. This directly covers all allowed signs and gcds, including phases for which the Taylor polynomial is itself an integer. Compare the related reciprocal numerator windows in [ArithmeticPerturbationWindows.md](ArithmeticPerturbationWindows.md).

## C. Shifts with a nonzero residue

Put \(b=a/z\) and \(t=(k+b)/z^2\). Choose the grid point
\[
 P=2z^4+(8/3)z(kz+a)+(4/9)k^2\in(1/9)\mathbb Z.
\]
The difference \(F-P=Q+T\) consists of \(Q=(4/9)(2kb+b^2)\) and the degree-two Taylor remainder \(T\). Since \(|b|\le |k|/64\), \(Q\) has the sign of \(ka\) and
\[
 \tfrac34|ka|/z\le |Q|\le |ka|/z.
\]
Also
\[
 |T|\le(32/81)(65/64)^3\,|k|^3/z^2
 \le\tfrac12 |k|^3/z^2
 \le\tfrac1{32}|ka|/z.
\]
The last step uses \(16k^2\le z|a|\). Hence \(R=Q+T\) has the sign of \(ka\), and
\[
 \tfrac12|ka|/z\le |R|\le \tfrac{33}{32}|ka|/z
 \le 33/2048<1/18.
\]
The grid bound, (1), and \(z\le2y^{1/3}\) give \(E(x,y)\ge |ka|/(8y^{5/3})\).

## Reciprocal check and remaining scope

If \(r=x^3/y^2\) is close to \(2\sqrt2\), then \(x>0\), \(x\asymp y^{2/3}\), and
\[
 \left|\sqrt2-\frac{(2y)^2}{x^3}\right|=\frac{\sqrt2}{r}|r-2\sqrt2|.
\]
Thus the exponents \(2\) and \(5/3\) in the original denominator \(y\) correspond to exponents \(3\) and \(5/2\) respectively in the transformed denominator \(x\). The direct proof above also covers distant \(r\) and negative \(x\) without using inversion. All bounds apply to coprime points as well as points with large common factors. They are estimates at each qualifying denominator, not counts; they leave arbitrary noncube denominators outside the specified windows, including much of the range between consecutive cubes. This is not a proof of H2 or of the whole problem. No ABC hypothesis or estimate is used.

The [exact integer replay](../computations/h2_near_cube_check.js) checks the signed rational bounds for \(F\) by cubing after clearing denominators; it is a finite independent check of the estimates, not a substitute for the paper proof.
