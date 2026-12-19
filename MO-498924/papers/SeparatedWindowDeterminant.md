# Separated-node short-window bounds for powers

**Paper proof, 2026-12-19.** No Lean claim. This extends the counting argument in [ShortWindowDeterminant.md](ShortWindowDeterminant.md) to separated nodes and arbitrary fixed powers. It does not give a uniform pointwise approximation bound.

Fix \(\alpha>0\), positive integers \(m,n\), and \(\tau>0\). Let \(A(Y)\) be the number of positive integers \(y\in[Y,2Y]\) for which some integer \(x\) satisfies
\[
 \left|\alpha-\frac{x^m}{y^n}\right|\le y^{-\tau}.
\]
Put \(s=n/m\) and \(\beta=\alpha^{1/m}>0\). Choose \(r\ge 2\) pairs \((a_j,b_j)\) of nonnegative integers with distinct weights \(\lambda_j=a_j+s b_j\). Put \(N=r(r-1)/2\), \(h=1-\sum_j\lambda_j/N\), and \(\gamma=\max(0,1-\tau/(r-1))\). If \(0\le \gamma<h\), then
\[
 A(Y)\ll_{\alpha,m,n,\tau,(a_j,b_j)}Y^{1-h+\gamma}.
\]

## Proof

For large \(Y\), one may use nonnegative \(x\): when \(m\) is odd the approximation forces positivity, and for even \(m\) replace \(x\) by its absolute value. Factor \(x^m-(\beta y^s)^m\). Its absolute value is at least \((\beta y^s)^{m-1}|x-\beta y^s|\), so \(x=\beta y^s+O(Y^{s-\tau})\) uniformly. Thus the integer column \(y^{a_j}x^{b_j}\) differs from \(f_j(y)=\beta^{b_j}y^{\lambda_j}\) by \(O(Y^{\lambda_j-\tau})\) (zero if \(b_j=0\)).

Fix constants \(c>0\) small and \(L\ge1\) large, as chosen below. Suppose \(r\) such denominators \(y_0<\cdots<y_{r-1}\) lie in an interval of length \(H=cY^h\) and each consecutive difference is at least \(G=LY^\gamma\). Put \(T=y_0\), \(V=\prod_{i<j}(y_j-y_i)\), and let \(D\) be the determinant of the integer columns above. Apply the Newton divided-difference transformation to rows \(0,\ldots,r-1\), then scale row \(k\) by \(T^k\) and column \(j\) by \(T^{-\lambda_j}\). The new matrix \(M\) satisfies \(D=VT^{\sum_j\lambda_j-N}\det M\).

For each smooth column the scaled entry equals \(\beta^{b_j}\binom{\lambda_j}{k}+O(H/Y)\), by the divided-difference mean-value theorem. Since all pairs of nodes are separated by at least \(G\), the coefficient of any entry error in the order-\(k\) difference has absolute value at most \(G^{-k}\). After scaling, the entire error in the entry is \(O(Y^{k-\tau}G^{-k})\). This tends to zero for \(k<r-1\); for \(k=r-1\) it is at most a constant times \(L^{-(r-1)}\), and also tends to zero if \(\tau>r-1\). The constants are uniform for \(y_i\in[Y,2Y]\). The limiting fixed matrix with entries \(\beta^{b_j}\binom{\lambda_j}{k}\) is invertible, since the binomial polynomials have degrees \(0,\ldots,r-1\) with nonzero leading coefficients and the weights are distinct. Also \(h<1\), as the distinct nonnegative weights have positive sum. Choose \(L\) so large that the last-row error stays in a sufficiently small neighborhood of this matrix, then choose \(Y\) large for the other errors and \(H/Y\). This gives \(0<|\det M|\le C\) uniformly with \(C\) independent of \(c\le1\).

Since \(V\le H^N\), \(T\ge Y\), and \(\sum_j\lambda_j-N=-hN\), we have \(0<|D|\le C H^N Y^{-hN}=C c^N\). Choose \(c\) so this is less than \(1\), contradicting integrality. Thus no such interval contains \(r\) points separated by at least \(G\). Greedily selecting the smallest remaining node and clearing all nodes at distance less than \(G\) to its right shows that each interval contains at most \((r-1)\lceil G\rceil\) nodes. Using \(O(Y^{1-h})\) intervals proves the result. The gap between selected points is imposed only in this counting step, not as a hypothesis on the original list.

## Square/cube example

For \((m,n)=(2,3)\), take columns
\[
 1,\ y,\ x,\ y^2,\ yx,\ y^3,\ y^2x.
\]
Then \(r=7\), \(N=21\), and the weights \(0,1,3/2,2,5/2,3,7/2\) sum to \(27/2\), giving \(h=5/14\). For \(\tau=6-\delta\) and \(0<\delta<1/7\), this yields
\[
 A(Y)\ll Y^{9/14+\delta/6}.
\]
In that range \(9/14+\delta/6<2/3\): the count improves on the six-column bound at the same accuracy. Neither estimate rules out an infinite sparse sequence of approximants. The proof only uses the archimedean approximation to the positive power curve, independent of algebraicity or common divisors. No priority is claimed.
