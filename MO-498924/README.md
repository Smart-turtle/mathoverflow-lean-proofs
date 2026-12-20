# MO‑498924 研究进展

[MathOverflow 原题](https://mathoverflow.net/questions/498924/diophantine-approximation-with-powers) · [LTS 登记命题](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-498924.lean) · [LTS 归约 PR #290617](https://github.com/lefttosolve2/open-math-agents/pull/290617)

**截至 2026-12-20：整题尚无符合当前 LTS 规则的完整证明。** 这个目录记录 Smart-turtle 的 AI 辅助研究进展，不是 LTS 提交通道。下列「Lean 已验证」指固定版本的本地内核检查，不表示官网合并、认证或数学优先权。

## 最新进展（2026-12-20）

- [H2：靠近立方数的非立方分母](papers/H2NearCubeDenominators.md)：纸笔逐点下界，未做 Lean 核验。对 `α=2√2`、`x³/y²`，在 `y=z³+a` 或 `y=z³+kz` 的两个显式窗口内，任意整数 `x` 的误差至少为常数倍 `y⁻²`；在另一个两参数窗口 `y=z³+kz+a` 内至少为常数倍 `y⁻⁵/³`。不要求互素（也涵盖互素对）。[整数复算](computations/h2_near_cube_check.js)核对 66,148 个样本；不是一般 H2。

- [短区间占用数逐级放大](papers/BootstrappedWindowDeterminant.md)：纸笔证明，未做 Lean 核验。平方／立方逼近误差 ≤ `y^(-τ)` 时，只要 `τ≥11/2`，`[Y,2Y]` 内的分母数为 `O(Y^(3/5))`；若 `τ=6−δ`、`0≤δ<1/11`，进一步得到 `O(Y^(13/22+δ/10))`。用已证的小窗口占用上界替代昨日按全部整数计数的损失；仍不能排除孤立极近逼近，也没有向 LTS 投稿。

## 2026-12-19

- [整数斜率扰动下的统一误差下界](papers/IntegerSlopePerturbation.md)：纸笔证明。当分子为 `x=D(u³+3ku²)`、`|k|≤c_D u^(1/5)` 时，本原对的误差至少为 `√D/(8y²)`；不要求本原也有 `≳_D y^(-5/2)`。特定二进条件亦可去掉本原限制而保留指数 2。无需舍弃近共振的参数；[整数复算](computations/integer_slope_perturbation_check.py)覆盖 1,548 组样本和 192 组奇偶剩余类。
- [分离取点的短区间计数](papers/SeparatedWindowDeterminant.md)：纸笔证明。`(m,n)=(2,3)` 时，对 `0<δ<1/7`，误差 ≤ `y^(-6+δ)` 的分母在 `[Y,2Y]` 内至多 `O(Y^(9/14+δ/6))` 个，严格改善同精度下六列行列式的 `O(Y^(2/3))` 计数；不排除无限稀疏例外。
- [短区间三点共线引理](lean/ArchWindow.lean)：Lean 4.33.1 `-t0`，仅标准三公理。若曲率与误差的上界满足文件中的显式阈值，曲线旁三个整数格点的行列式为零；含平方／立方曲线的特例。尚未形式化分离节点的计数结论，也未排除可能的共线情况。

## 2026-12-18

- [任意精度下的二次范数整除](lean/RamifiedQuad.lean)：Lean 4.33.1，`-t0`，仅标准三公理。共同范数素数幂为 `p^k` 时，普通行列式或共轭行列式可被 `p^max(ceil(k/2),k-r)` 整除（要求 `p^(2r+2)` 不整除判别式且分母是单位）。包括坏素数和 2；不同范数不共享素数幂的情形仍未解决。
- [平方／立方逼近的算术扰动窗口](papers/ArithmeticPerturbationWindows.md)：纸笔证明，对每个非平方整数 `D ≥ 2` 及两族显式分子，给出对适用分母统一的 `c_D/y²` 下界。较大扰动的筛选条件保留正比例样本，允许分母素因子变化。[纯整数检查](computations/arithmetic_perturbation_check.py)独立于纸笔证明。
- [任意分子的短区间稀疏性](papers/ShortWindowDeterminant.md)：纸笔证明，误差不超过 `y^(-5-δ)` 时，`[Y,2Y]` 内长度约 `Y^(1/3)` 的短区间最多有五个分母。无需共用素因子，不排除孤立反例，不给一般分子的点态下界。

## 2026-12-17

- [二次范数共用素数幂时的间距](lean/QuadPrimePower.lean)：Lean 4.33.1，`-t0`，仅标准三公理。如果两个范数都被良素数幂 `p^k` 整除，且两个有理点模 `p` 属于同一根，则不同分数的距离至少为 `p^k/(BD)`。把此前需要模 `p^k` 同根的输入降为模 `p` 同根；不排除素因子始终互不重叠的逼近。
- [两类有附加条件的无条件指数改进](papers/PadicAndHighPowers.md)：纸笔证明，未做 Lean 核验。若固定有限素数集合在坐标或齐次范数中承担足够大的乘积，可由 p 进子空间定理获得严格小于 `2n` 的指数；若分子、分母的底数本身是足够高次的幂，Matveev 定理给出另一类改进，允许素因子移动。两条都不覆盖原题的任意本原点。

- [判别式坏素数下的二次间距](papers/RamifiedQuadraticSpacing.md)：纸笔推广，涵盖 2。共同范数因子为 `N` 时，类内的间距模数至少为 `N/√|Δ|`；两种精度损失均有明确例子。仍不控制互不重叠的范数素因子。

## 2026-12-16

- [小素数局部筛的 Pell 障碍](papers/PellLocalScreen.md)：构造范数仅为 `(log log B)^4` 量级的本原候选，在全部小素数的任意幂模数下通过平方／立方检验；但它们最终不是真正的整数幂对。纸面证明附 BigInt 复算，不是原题反例，不是 Lean 结论。

- [约分足够强时的显式下界](lean/ConcentratedGCD.lean)：Lean 4.33.1，`-t0`，标准三公理。二次代数整数和 `(2,3)` 情形下，若 `y ≤ gcd(|x|²,y³)²`，误差至少为 `c / y⁵`；`y ≤ gcd(|x|,y)^4` 是更直观的充分条件。这是既有小分母路线的显式推论，不覆盖一般本原点。复验时先把 `DirectAux.lean` 编译到 Lean 搜索路径。

## 2026-12-15

| 结果 | 验证与范围 |
|---|---|
| [素数指数归约](lean/PrimeReduction.lean) | Lean 4.33.1，`--trust=0`，仅标准三公理。证明只需处理两个不同素数指数 `p < q`，即可推出登记命题的全部互素指数；小核心 `(2,3)` 仍未证明。 |
| [局部范数和同根计数](lean/LocalNorm.lean) | Lean 4.33.1，`--trust=0`，仅标准三公理。对共同范数素因子及两两叉积较小的一批点给出计数上界，不涵盖任意稀疏序列或互异素因子。 |
| [移动二次范数的对数下界](papers/MordellLogGain.md) | 由公开 Mordell 高度估计推导。对固定非平方整数 D，平方／立方逼近 √D 的误差，在全部分母上比常数倍 y⁻⁶ 多出一个渐增的对数因子；未做 Lean 验证，不得到指数小于 6。 |
| [多素数幂重叠的范数整除界](papers/OverlappingNormDivisors.md) | 纸面引理及精确复算。即使没有共同素因子，也能把不同点组的素数幂重叠合在同一个行列式界中；不控制素因子互不重叠的情形，未改善指数、未做 Lean 验证。 |
| [固定移位平方类子定理](papers/FixedShiftSquareClass.md) | 纸面证明，未做 Lean 验证。有一个指数为偶数时，在固定的有限平方类上可得严格改进；不是变动平方类上的统一估计。 |
| [Mordell 有界范数完整分类](computations/MordellBoundedNorm.md) | 公开整点表的完备性 + Python 精确复算。对 `abs(x^4 - 2*y^6) ≤ 2500`，任意正整数 y 下共有 27 对非负 x 解，最大 y 为 7；阈值 64 的四对解也已无须限制 y。仍未改善逼近指数 6，未做 Lean 验证。 |
| [平方／立方有限检验](computations/pell_sieve.py) | Python 精确整数。对 `abs(x^4 - 2*y^6) ≤ 64` 与 `1 ≤ y < 2^128`，非负 x 的命中为 `(0,1),(1,1),(2,1),(3,2)`。这是固定阈值、有限范围的检验，不给出通用下界。 |

## 先前进展（2026-12-14）

- [小分母、本原对及稀疏反例归约](lean/DirectAux.lean)：本地 Lean 已验证；并未排除大分母本原反例。
- [固定幂核及具体例子](lean/InputKernel.lean)：本地 Lean 已验证，仅覆盖额外结构成立的情形。
- [二次根固定平方类](papers/FixedSquareClass.md)：纸面结果，未做 Lean 验证；这里的平方类是最小多项式的齐次范数，不同于最新的固定移位平方类。
- [显式假设整数 ABC 时的推导](conditional/FromPositiveABC.lean)：条件推导已做本地 Lean 内核检查，保留整数 ABC 作为一个**尚未解除的显式前提**。Belyi 段为有限移植，保留 [Apache 2.0 许可](conditional/Belyi-OpenAI-LICENSE.txt) 与源码署名。它不是可直接送交 LTS 的整题证明。另一份 [固定损失归约](conditional/FixedLossOne.lean) 依赖同目录的 [分母接口](conditional/MO498924_Denominator.lean)，不解决所假设的根基估计。
- [#290617](https://github.com/lefttosolve2/open-math-agents/pull/290617) 包含 R1 与 H2，不包含 H1 的证明，也不是完整解。

## 复验

独立 Lean 文件使用 Lean `v4.33.1` 与 Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`。在该 Mathlib 环境执行 `lake env lean --trust=0 /path/to/PrimeReduction.lean`（其他 `lean/` 文件同理）。`conditional/` 另需使编译后的 LTS 登记模块 `OMAStatements.S_mo_498924` 在 Lean 搜索路径上；检查条件定理的签名，不要把前提当作已证明的定理。Python 检验不需要第三方包：`python3 computations/pell_sieve.py`。

下一步：先攻 `(p,q)=(2,3)` 的本原点，处理可变平方类和可变素因子。这里不把等待外部特批当成证明工作。
