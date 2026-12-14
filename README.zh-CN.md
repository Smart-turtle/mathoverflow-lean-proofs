# 两道 LTS 题的 Lean 复核记录

截至 2026 年 12 月 14 日，本地外部库环境完整闭合 2 题，LTS 规定环境完整闭合 0 题，公开提交 0 题。未向平台申请增加依赖。

| 题目 | Lean 4.34.1 完整证明 | Lean 4.33.1 仅 Mathlib 的等价归约 |
|---|---|---|
| [MO-361461](https://mathoverflow.net/questions/361461) | [证明](P1/verified/Mo361461.lean) · [公理](P1/verified/Mo361461.log) | [等价定理](P2/Equiv361461.lean) · [公理](P2/Equiv361461.log) |
| [MO-510844](https://mathoverflow.net/questions/510844) | [证明](P1/verified/LogSine510844.lean) · [公理](P1/verified/LogSine510844.log) | [等价定理](P2/Equiv510844.lean) · [公理](P2/Equiv510844.log) |

## 优先级 1

[复核说明](P1/README.md)列出证书来源、哈希与复现方法。两份证明分别重放了 [21,958](P1/FourExponentials.clean.log) 和 [21,675](P1/HoffmanBasis.clean.log) 条新增声明，随后编译解题源码。原题、OMA.solution、checkOriginal 均只依赖标准三公理。MO-510844 第 240 行显式展开编译器生成的 match_1，固定版本下通过，有一条跨版本稳定性警告。复现脚本由实测命令整理而成，未在另一台干净机器整套重跑。

## 优先级 2

在 Lean 4.33.1、Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 中，两份 Equiv 文件都只导入 Mathlib。

- **MO-361461** 等价于以下整数情形。若整数 x,y 大于 1，log x / log y 无理，实数 t 无理，则 x^t 和 y^t 不可能同时为自然数。正向证明将 x,y 及两个输出分别写成非完全幂底数的正整数次幂，以四个底数构造违反原题的比值。反向证明见 main。仍需独立证明这个整数情形。
- **MO-510844** 已证明积分等于 3πζ(3)/16，且积分无理当且仅当 πζ(3) 无理。Lean 使用复值 ζ 函数的实部，并通过级数证明这里虚部为零。仍需独立证明这个乘积无理。单独证明两个因子无理不足以推出乘积无理。

### 兼容性检查

1. [LTS 检查器](https://github.com/lefttosolve2/open-math-agents/blob/6c5dab6706d9a89471fea20defabb7e1202877d1/tools/lint.py#L854-L895) 要求题目模块之后只能导入 Mathlib。[本地 lint 输出](P2/lint.log)记录了两个适配稿的外部导入被拒。
2. 尝试在旧版环境重新检查相同的证明项。[四指数日志](P2/FourExponentials.log)显示 Monoid.mk 参数位置不兼容，[Hoffman 日志](P2/HoffmanBasis.log)显示 AddMonoid.toAdd 的投影类型不兼容。两次都在内核拒绝后停止，未修改内核或引入公理。
3. [体积记录](P2/sizes.log)前两行是新版重建模块的原始字节数和 Zstandard 9 级压缩字节数。后两行是 graph.py 和 size.py 对 openai/math 源码包中可识别的 OAI 导入关系的估计，列为模块、文件数、总字节数、未找到的模块数和样例。二进制大小及源码统计均不能证明最短证明超过 LTS 的 512 KiB 限额。

### 复现旧版测试

在 P2 目录将 mathlib4 仓库放到 mathlib 子目录，切换到上述旧版提交并在其中执行 lake exe cache get。回到 P2 后在 PowerShell 7 中执行以下命令。最后两条是预期失败的跨版本试验，要求先按 P1 说明准备并核对证书。

~~~powershell
lake build verify
. ./old.ps1
lean -j3 --trust=0 -DmaxHeartbeats=800000 Equiv361461.lean
lean -j3 --trust=0 -DmaxHeartbeats=800000 Equiv510844.lean
./port.ps1 FourExponentials
./port.ps1 HoffmanBasis
~~~
