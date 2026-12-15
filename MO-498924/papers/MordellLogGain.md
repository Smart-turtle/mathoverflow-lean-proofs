# 平方／立方逼近二次根：移动范数的对数增益

2026-12-15。**文献推论，纸面证明，未用 Lean 验证。** 对固定非平方整数 $D\ge 2$，以下估计对所有分母成立，不要求互素或固定范数；但逼近指数仍是 6，不是 LTS 整题的解答。

## 全部分母的显式界

设 $x\in\mathbb Z$、$y\ge 1$ 为整数，$N=x^4-Dy^6$，$n=|N|$。记
$$
C=1728D^2,\qquad L=\tfrac32\log y,\qquad F_D(y)=\frac{L}{C\log(C+L)}.
$$
则 $n\ge F_D(y)$，而且
$$
\left|\sqrt D-\frac{x^2}{y^3}\right|
\ge \frac{\max(1,F_D(y))}{(2\sqrt D+1)y^6}.
$$
特别地，当 $y\to\infty$，右侧有 $(\log y)/(y^6\log\log y)$ 的量级，常数依赖 $D$。

**证明。** 由于 $\sqrt D$ 无理，$N\ne 0$。令 $(U,V,a)=(Dy^2,Dx^2,D^2N)$，则 $V^2=U^3+a$。写 $r_2(b)=\prod_p p^{\min(2,v_p(|b|))}$，$R=r_2(N)$。取 [von Känel–Matschke，命题 10.1 后的式 (10.1)](https://arxiv.org/pdf/1605.06079#page=96) 的 $S=\varnothing$ 版本。其高度界应用于正整数 $U$，给出 $\log U\le \tfrac12\log|a|+A\log A$，其中 $A=1728r_2(a)$。逐素数比较指数得到 $r_2(D^2N)\le D^2R$，所以消去两边的 $\log D$ 后有
$$
2\log y\le \tfrac12\log n+CR\log(CR).
$$
若 $n\le y$，则 $L\le CR\log(CR)$。若 $CR\ge C+L$，显然 $R\ge F_D(y)$；否则将对数用 $\log(C+L)$ 上界，也得到 $R\ge F_D(y)$。所以在本分支中 $n\ge R\ge F_D(y)$。若 $n>y$，用 $F_D(y)\le y$ 即可（由 $C\ge6912$ 和 $\log y\le y$）。两支都有 $n\ge1$。

记误差为 $E$、近似值为 $w=x^2/y^3\ge0$。若 $E\le 1$，则 $n=y^6 E(\sqrt D+w)\le (2\sqrt D+1)y^6E$。若 $E>1$，由于 $\max(1,F_D(y))\le y$，所需下界自动成立。

## 互素时：范数必须出现变大的素因子

额外假设 $D$ 无平方因子且 $\gcd(x,y)=1$。上述 Mordell 点是本原的：若 $p\nmid D$，则 $U^3,V^2$ 至少一个不被 $p$ 整除；若 $p\mid D$，则至少有 $v_p(U^3)=3$ 或 $v_p(V^2)=2$。因此没有 $p^6$ 同时整除两者，符合[同文 Theorem G](https://arxiv.org/pdf/1605.06079#page=14) 的定义。该定理给出 $2\log y\le CR\log(CR)$，故
$$
R\ge \frac{2\log y}{C\log(C+2\log y)},\qquad \operatorname{rad}(N)\ge\sqrt R.
$$
这里不需要 $n\le y$，但此处的互素条件强于整题归约所用的加权本原条件。

对任意 $p\mid N$ 且 $p\nmid2D$，互素性保证 $p\nmid y$，故 $D\equiv (x^2/y^3)^2\pmod p$，即 $p$ 属于固定二次域的分裂素数。若 $P$ 是 $n$ 的最大素因子，则由[固定模数的算术级数素数定理](https://math.mit.edu/~drew/PrimeGapsOberwolfach1.pdf#page=3)，这类素数至 $P$ 的 $\log p$ 之和为 $(\tfrac12+o(1))P$：二次特征在可逆剩余类中恰有一半取值 $+1$，而 $p\mid 2D$ 的总贡献有固定上界。由 $r_2$ 每个指数至多为 2，得到 $\log R\le (1+o(1))P$，从而当 $y\to\infty$，$P\ge(1-o(1))\log\log y$。若 $N$ 还是无平方因子的，则得到 $P\ge(2-o(1))\log\log y$。这不证明不同范数的素因子彼此重叠，也不证明每个范数的素因子个数必须增长。

## 与其他进展的关系

[有界范数的整点分类](../computations/MordellBoundedNorm.md)在实际范围可给出更强的常数，但这里的范数下界随分母增大而无界。要由范数恒等式得到 $\eta<6$，近根分支仍需要统一的幂次增益，例如 $|N|\gg_D y^\delta$（$\delta>0$）。本页没有给出那一步，也未处理一般代数整数 $\alpha$。
