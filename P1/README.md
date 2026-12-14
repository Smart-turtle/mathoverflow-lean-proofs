# 独立复核两道 MathOverflow 题

## 文件和证明路线

- [MO-361461](verified/Mo361461.lean) 先证明不同的非完全幂正整数的对数之比无理。若题中比值为正有理数 m/n，当 a 或 b 等于 c 时约分即得矛盾。其余情形下 a、b 都不同于 c。取两行 log b、log c，两列 n log a / log c、1。两对数分别在有理数上独立，而四个指数值都是整数，依次为 d^m、b、a^n、c。这与四指数定理矛盾。
- [MO-510844](verified/LogSine510844.lean) 在对数的幂级数中引入半径 r，在 r < 1 时交换求和与积分，通过控制收敛和 Abel 定理令 r 从左趋于 1。积分恰为 3πζ(3)/16。若 πζ(3) 是有理数 q，代数独立性迫使多项式 X₀X₁ 等于常数 q。分别代入全零与全一得到矛盾。
- 两个文件各自声明 OMA.solution，应分别编译。checkOriginal 逐字使用相应原题的命题类型。可在此目录用 python match.py 跟上原题 statements 目录路径核对，须看到两个 True。不要在证明中引入带占位的原题答案。

## 复核环境

Lean 4.34.1，Mathlib 提交 d13f23b723b8a846827a245b89c10fc7d3f11612。外部定理来自 [openai/math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence)，使用 MIT 发布的 [FourExponentials](https://math.mit.edu/~drew/schanuel/#FourExponentials) 与 [HoffmanBasis](https://math.mit.edu/~drew/leopoldt/#HoffmanBasis) 的 solution 导出文件。只重建解题所需的证明模块。没有从头构建整个 OpenAI 源码库。

1. 在 Windows 安装 PowerShell 7、Git、elan、Python 和 Python 的 requests、zstandard。用 elan toolchain install leanprover/lean4:v4.34.1 安装 Lean。
2. 在本目录将 https://github.com/leanprover-community/mathlib4.git 克隆到 mathlib 并切换到上述提交。在 mathlib 目录运行 lake exe cache get 后返回。
3. 在本目录执行 ./run.ps1。脚本会下载并解压约 2.86 GB 的证明数据，核对 [SHA-256](hashes.txt)，构建读取程序，逐题重放，再编译两份证明。若单独运行某一环节，须先进入本目录。两份大型证书和 Mathlib 缓存没有随资料重复打包。
4. [读取器](replay/Parse.lean) 改自 Lean 4.36.0 的 LeanExport/Parse.lean，按连续序号存储表达式。[重放程序](replay/Main.lean) 使用固定版本 Mathlib 的已有常量，拒绝新增公理、unsafe 和 partial 声明，调用 Lean 4.34.1 自带的 Kernel.Environment.replay 检查新增声明，确认目标存在后写出模块。外部证书只提供证明项。最终检查同时依赖固定版本的 Lean 和 Mathlib。
5. 检查两个 .clean.log 末行是否为 Replayed，再看 verified 下两个 .log。每题 main、OMA.solution 和 checkOriginal 都应仅依赖 propext、Classical.choice 和 Quot.sound。若出现 sorryAx、error 或 PANIC，则不可视为通过。

