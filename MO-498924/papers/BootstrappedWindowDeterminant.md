# Bootstrapping short-window occupancy for square/cube approximants

**Paper proof, 2026-12-20.** Not Lean-verified. Fix a real number \(\alpha>0\), and let \(A_\tau(Y)\) count distinct integers \(y\in[Y,2Y]\) for which some integer \(x\) satisfies \(|\alpha-x^2/y^3|\le y^{-\tau}\).

* For every fixed \(\tau\ge 11/2\), \(A_\tau(Y)\ll_{\alpha,\tau}Y^{3/5}\). In fact each interval of length \(cY^{2/5}\) contains \(O_{\alpha,\tau}(1)\) such denominators for a suitable constant \(c>0\).
* For \(\tau=6-\delta\), \(0\le\delta<1/11\), \(A_\tau(Y)\ll_{\alpha,\delta}Y^{13/22+\delta/10}\).

For \(0<\delta<1/7\) the first bound already improves the preceding seven-column estimate \(O(Y^{9/14+\delta/6})\); the second sharpens the new bound close to \(\tau=6\). For example at \(\delta=1/20\) it gives exponent \(1311/2200<3/5\). These are upper bounds on the number of denominators in a dyadic interval, not on the error at any individual denominator.

## 1. The separated-window input

Use the local conclusion from [SeparatedWindowDeterminant.md](SeparatedWindowDeterminant.md), before its final packing step. For the \(r\) integer columns choose monomials with weights
\[
 0,\ 1,\ 3/2,\ 2,\ 5/2,\ \ldots,\ r/2,
\]
where the integer \(j\) has column \(y^j\) and the half-integer \(j+3/2\) has column \(y^j x\). These weights have sum \((r-1)(r+2)/4\). With \(N=r(r-1)/2\), put
\[
 h_r = 1-\frac{\sum_j\lambda_j}{N}=\tfrac12-\tfrac1r,\qquad
 g_r = \max(0,1-\tau/(r-1)).
\]
If \(g_r<h_r\), then there are constants \(c_r>0\), \(L_r\ge 1\), such that an interval of length \(c_rY^{h_r}\) cannot contain \(r\) qualifying denominators with successive gaps at least \(L_rY^{g_r}\), for all sufficiently large \(Y\).

For clarity, that input uses the following two independent facts. Choose a nonnegative witness \(x\) for each selected \(y\). Factoring the difference of squares gives \(x=\sqrt\alpha\,y^{3/2}+O(Y^{3/2-\tau})\). After applying Newton divided differences and scaling row \(k\) by \(y_0^k\) and each column by \(y_0^{-\lambda_j}\), the smooth-model matrix tends to the invertible binomial matrix \(\big(\alpha^{b_j/2}\binom{\lambda_j}{k}\big)_{k,j}\) for monomials \(y^{a_j}x^{b_j}\). The entry error is \(O(Y^{k-\tau}(L_rY^{g_r})^{-k})\). For \(k<r-1\) this tends to zero; at \(k=r-1\) it either tends to zero or can be made arbitrarily small by increasing \(L_r\). Thus the determinant is nonzero. Undoing the scaling bounds the absolute value of the original integer determinant by a constant times \(c_r^N\); a small enough \(c_r\) makes it strictly less than \(1\). This is the contradiction.

## 2. Reuse a shorter-scale occupancy bound

Suppose intervals of length \(c_*Y^\theta\) contain at most \(B_*=O(1)\) qualifying denominators, for intervals intersected with \([Y,2Y]\). Greedily select the least remaining denominator in a length-\(c_rY^{h_r}\) interval, and after selecting \(y\) delete all remaining nodes in \([y,y+L_rY^{g_r})\). At most \(r-1\) selections are possible by the input. Each deleted interval can be covered by
\[
 O\!\left(1+Y^{g_r-\theta}\right)
\]
intervals at the previous scale: subdivide into lengths at most \(c_*Y^\theta\), with constants absorbing \(L_r/c_*\). Thus each length-\(c_rY^{h_r}\) interval has at most \(O(1+Y^{g_r-\theta})\) qualifying denominators. In particular \(g_r\le\theta\) propagates **bounded occupancy**, even when \(g_r=\theta\). This uses the distribution of the original set and does not assume separated denominators in the count.

## 3. The exponents

For \(\tau\ge11/2\), take \(r=6\) first: \(g_6=0\), so each deleted interval has bounded length and contains \(O(1)\) integers. This gives bounded occupancy at \(h_6=1/3\). The following constants verify the next four transitions; \(g_r\) is no larger than its value at \(\tau=11/2\).

| \(r\) | \(h_r\) | \(g_r\) at \(\tau=11/2\) | Previous exponent |
|---:|---:|---:|---:|
| 7 | \(5/14\) | \(1/12\) | \(1/3\) |
| 8 | \(3/8\) | \(3/14\) | \(5/14\) |
| 9 | \(7/18\) | \(5/16\) | \(3/8\) |
| 10 | \(2/5\) | \(7/18\) | \(7/18\) |

In every row \(g_r\le h_{r-1}<h_r\). The bounded occupancy at \(h_{10}=2/5\), together with a covering of \([Y,2Y]\) by \(O(Y^{3/5})\) such intervals, proves the first claim.

If \(\tau=6-\delta\) and \(0\le\delta<1/11\), then \(g_{11}=2/5+\delta/10<9/22=h_{11}\). Use the 11-column exclusion but cover each deleted interval using the already-proved scale \(h_{10}=2/5\). This gives \(O(Y^{\delta/10})\) denominators per interval of length \(c_{11}Y^{9/22}\). There are \(O(Y^{13/22})\) intervals in the covering, proving the second claim. At \(\delta=1/11\) use the first claim instead; the second exclusion needs a strict inequality.

No common prime, primitivity or algebraicity is required. Infinite sparse or isolated extremely close approximants remain possible under these counting bounds. In particular this does not prove the pointwise bound for \((m,n)=(2,3)\), let alone all exponent pairs in MO-498924.
