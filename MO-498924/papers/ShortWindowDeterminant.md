# Short-window sparsity for square/cube approximants

**Paper proof, 2026-12-18.** No Lean verification. This is a counting restriction for the \((m,n)=(2,3)\) branch of [MO-498924](https://mathoverflow.net/questions/498924/diophantine-approximation-with-powers), not a pointwise exponent improvement or a solution of the registered problem.

## Statement

Fix \(\alpha>0\) and \(\delta>0\). For sufficiently large \(Y\) there is a \(c=c(\alpha,\delta)>0\) such that each interval of length \(cY^{1/3}\) contained in \([Y,2Y]\) has at most five distinct positive integers \(y\) admitting \(x\in\mathbb Z\) with
\[
|\alpha-x^2/y^3|\le y^{-5-\delta}.
\]
Consequently the number of such \(y\in[Y,2Y]\) is \(O_{\alpha,\delta}(Y^{2/3})\). No primitivity, condition on prime factors, or algebraicity is needed for this counting conclusion. The result does not exclude an infinite sparse family, nor even an isolated exceptionally good approximation.

## Proof

Write \(\beta=\sqrt\alpha\) and replace \(x\) by \(|x|\). On \([Y,2Y]\),
\[
|x-\beta y^{3/2}|
=\frac{y^3|\alpha-x^2/y^3|}{x+\beta y^{3/2}}
=O_\alpha(Y^{3/2-5-\delta}).
\]
Assume six distinct \(y_0<\cdots<y_5\) in a short interval; choose one \(x_i\) for each. Take the integer matrix with rows
\[
(1,\ y_i,\ x_i,\ y_i^2,\ y_ix_i,\ y_i^3).
\]
Its approximating real matrix is the evaluation of functions
\(f_j(y)=b_j y^{\lambda_j}\), where \(\lambda=(0,1,3/2,2,5/2,3)\) and \(b=(1,1,\beta,1,\beta,1)\). For every column \(j\) the entrywise difference is \(O_\alpha(Y^{\lambda_j-5-\delta})\); it vanishes in four columns.

Let \(T=y_0\), and let \(V=\prod_{0\le i<j\le5}(y_j-y_i)\). Replace row \(k\) by the order-\(k\) Newton divided difference of that column on \(y_0,\ldots,y_k\). This triangular transformation has determinant \(V^{-1}\): its coefficient on original row \(k\) is \(1/\prod_{i<k}(y_k-y_i)\). Multiply row \(k\) by \(T^k\) and divide column \(j\) by \(T^{\lambda_j}\). Denote the result by \(M\). If \(D\) denotes the original integer determinant, then
\[
D=V T^{\sum_j\lambda_j-\sum_{k=0}^5k}\det M=V T^{-5}\det M.
\]
For the smooth approximating columns, the mean-value formula for divided differences gives \(f_j^{(k)}(\xi_{kj})/k!\) for some \(\xi_{kj}\) between \(y_0\) and \(y_k\), with the order-zero formula interpreted as evaluation. Thus the scaled entry differs from \(b_j\binom{\lambda_j}{k}\) by \(O_\alpha(H/Y)\), where \(H=y_5-y_0\). For the errors use the explicit coefficient formula for a divided difference; each coefficient has absolute value at most one, since every denominator is a product of nonzero integer differences. After scaling, their contribution in row \(k\le5\) is \(O_\alpha(Y^{k-5-\delta})=O_\alpha(Y^{-\delta})\), uniformly over the nodes.

The fixed limit matrix \((b_j\binom{\lambda_j}{k})_{k,j}\) has nonzero determinant: the degree-\(k\) polynomial \(\binom{t}{k}\) has leading coefficient \(1/k!\), and the \(\lambda_j\) are distinct. Explicitly its determinant is \((\prod_j b_j)\prod_{i<j}(\lambda_j-\lambda_i)/\prod_{k=0}^5 k!\). Hence for large \(Y\), \(\det M\ne0\) and \(|\det M|\le C_\alpha\) for some constant. But \(V\le H^{15}\) gives
\[
0<|D|\le C_\alpha Y^{-5}H^{15}\le C_\alpha c^{15}.
\]
Choose \(c\) with \(C_\alpha c^{15}<1\), contradicting integrality. The count follows by partitioning \([Y,2Y]\) into \(O_{\alpha,\delta}(Y^{2/3})\) intervals. This uses the classical divided-difference and integer determinant argument; there is no claim of priority.

The five columns with \(\lambda=(0,1,3/2,2,5/2)\) give the same proof with \(T^{-3}V\) and \(V\le H^{10}\): at most four points in intervals of length \(cY^{3/10}\) if \(|\alpha-x^2/y^3|\le y^{-4-\delta}\). This yields \(O(Y^{7/10})\) distinct denominators at that weaker accuracy.
