# Integer-slope perturbations near the square/cube resonance

**Paper proof, 2026-12-19.** No Lean verification. This treats a special numerator family in [MO-498924](https://mathoverflow.net/questions/498924/diophantine-approximation-with-powers); it does not solve the unrestricted problem.

Fix a nonsquare integer \(D\ge2\). Let
\[
 U=u^3+3ku^2,\qquad z=u^2+2ku,\qquad x=DU,
\]
where \(u\) is a sufficiently large positive integer and \(k\in\mathbb Z\) satisfies \(|k|\le c_Du^{1/5}\) for a sufficiently small positive constant \(c_D\). Equivalently, the earlier perturbation parameter in [ArithmeticPerturbationWindows.md](ArithmeticPerturbationWindows.md) is \(a=ku\), now allowed up to \(c_Du^{6/5}\) along this family, without a phase exclusion.

**Theorem.** For every positive integer \(y\):
1. If \(\gcd(x,y)=1\), then \(\left|\sqrt D-x^2/y^3\right|\ge \sqrt D/(8y^2)\).
2. Without primitivity, the error is \(\gg_D y^{-5/2}\). More precisely, for \(k\ne0\) it is \(\gg_D y^{-2}\min(1,|k|^5/\sqrt y)\); for \(k=0\), the bound in part 1 holds without primitivity.
3. Write \(D=2^e d\), \(d\) odd. The bound of part 1 holds without primitivity if \(e\) is even and \(d\not\equiv1,7\bmod8\), or if \(e\) is odd and \(d\not\equiv1\bmod8\). In particular this covers \(D=3\).

## Expansion and distance to the grid

Set \(K_*=z^2-U^{4/3}\), \(K=z^2-y^2/D\) and
\[
 P=2k^2u^2+\frac{4k^3u-5k^4}{3}.
\]
Taylor-expand \((1+3k/u)^{4/3}\) to degree 5 at zero and use \(z^2=u^4(1+2k/u)^2\). For large \(u\) the sixth derivative is uniformly bounded on the segment, so
\[
 K_*=P+\frac{8 k^5}{3u}+O\!\left(\frac{|k|^6}{u^2}\right).
\]
Enlarge the threshold on \(u\) so the remainder is at most \(|k|^5/u\). Choose \(c_D\le1\) with \((11/3)c_D^5\le1/(6D)\). Thus \(|K_*-P|\le1/(6D)\), and for \(k\ne0\) also \(|K_*-P|\ge5|k|^5/(3u)\). Since \(P\in(1/3)\mathbb Z\) and \(K\in(1/D)\mathbb Z\), \(K\ne P\) implies \(|K-K_*|\ge1/(6D)\).

Put \(W=U^{2/3}>0\), \(s=y/\sqrt D>0\). The identity
\[
 |W^3-s^3|=|W^2-s^2|\frac{W^2+Ws+s^2}{W+s}\ge \tfrac34s\,|K-K_*|
\]
uses \(Ws\le(W+s)^2/4\). Because \(x^2=D^2W^3\) and \(\sqrt D\,y^3=D^2s^3\), it follows that
\[
 \left|\sqrt D-\frac{x^2}{y^3}\right|\ge \frac{3D^{3/2}}{4y^2}|K-K_*|.
\]
If \(K\ne P\), this proves the explicit bound. If \(K=P\), the case \(k=0\) is impossible since it would force \(y^2=Du^4\). Otherwise the expansion gives the stronger factor \(|k|^5/u\). When the approximation error is at most \(\sqrt D/2\), \(U\asymp u^3\) forces \(y\asymp_D u^2\), so \(1/u\gg_D y^{-1/2}\). When the error exceeds this threshold, the claimed lower bound follows immediately from \(y\ge1\). This proves part 2.

## Primitivity and the parity obstruction

If \(\gcd(x,y)=1\), then \(\gcd(D,y)=1\) and the reduced denominator of \(K\) is exactly \(D\). Equality with \(P\) is excluded unless \(D=3\). To treat this exception and prove part 3, note that \(K=P\) would imply \(3y^2=D R(u,k)\), with
\[
 R(u,k)=3u^4+12ku^3+6k^2u^2-4k^3u+5k^4.
\]
When \(u,k\) are both even, \(16\mid R(u,k)\), hence \(4\mid y\). Divide \(u,k\) by 2 and \(y\) by 4 to preserve the homogeneous equation; repeat until at least one of \(u,k\) is odd. For the three parity cases:
- \(u\) odd and \(k\) even gives \(R\equiv3\bmod8\), hence \(e\) even and \(d\equiv1\bmod8\) are necessary.
- \(u\) even and \(k\) odd gives \(R\equiv5\bmod8\), hence \(e\) even and \(d\equiv7\bmod8\) are necessary.
- Both odd gives \(R\equiv6\bmod16\): the fourth powers are \(1\bmod16\), \(6u^2k^2\equiv6\bmod16\), and \(4ku(3u^2-k^2)\equiv8\bmod16\). Thus \(v_2(R)=1\) and \(R/2\equiv3\bmod8\); \(e\) odd and \(d\equiv1\bmod8\) are necessary.

These conditions follow by comparing the valuations of the two sides and reducing the odd parts of the equation modulo 8. They exclude \(D=3\) even without primitivity and complete the proof.

## Scope and arithmetic checks

This uses a lattice separation even when the principal phase lies at its grid point; it does not bound arbitrary numerators. As checks independent of the Taylor argument, integer cubing (after a denominator of \(3u\) is cleared) verified the signed bounds \(5|k|^5/(3u)\le \operatorname{sgn}(k)(K_*-P)\le11|k|^5/(3u)\) in 1,548 sample pairs, and an exhaustive table of the 192 residue pairs modulo 16 with at least one odd entry reproduced the three parity cases. These finite checks are not the proof.
