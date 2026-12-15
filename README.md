# Two irrationality proofs in Lean 4

[MO‑498924 研究进展 / Research log](MO-498924/README.md)

[中文说明与兼容性记录](README.zh-CN.md) · [复现步骤](P1/README.md)

This repository presents AI-assisted Lean formalizations by [Smart-turtle](https://github.com/Smart-turtle). Both results were checked locally with Lean 4.34.1 using proof terms from the OpenAI mathematics library. The separate Mathlib-only files prove equivalences on Lean 4.33.1. Neither solution has been submitted to Left to Solve.

| MathOverflow question | Full proof | Axiom report | Mathlib-only equivalence |
|---|---|---|---|
| [361461](https://mathoverflow.net/questions/361461) | [Ratio of products of logarithms](P1/verified/Mo361461.lean) | [Log](P1/verified/Mo361461.log) | [Integer outputs of two powers](P2/Equiv361461.lean) |
| [510844](https://mathoverflow.net/questions/510844) | [Second log-sine moment](P1/verified/LogSine510844.lean) | [Log](P1/verified/LogSine510844.log) | [Irrationality of πζ(3)](P2/Equiv510844.lean) |

## Mathematical results

For positive integers $a,b,c,d$ that are not perfect powers and satisfy $\{a,b\}\ne\{c,d\}$, the first proof uses the four exponentials theorem to establish

$$\frac{\log a\,\log b}{\log c\,\log d}\notin\mathbb Q.$$

The second proof integrates a regularized Fourier series, passes to the limit and applies algebraic independence of π and the odd zeta values to obtain

$$\int_0^{\pi/2}\theta^2\log(2\sin\theta)\,d\theta=\frac{3}{16}\pi\zeta(3)\notin\mathbb Q.$$

## Reproducing the checks

Use PowerShell 7 on Windows with Git, elan and Python. From the repository root run

~~~powershell
elan toolchain install leanprover/lean4:v4.34.1
python -m pip install requests zstandard
Set-Location P1
git clone https://github.com/leanprover-community/mathlib4.git mathlib
Set-Location mathlib
git checkout d13f23b723b8a846827a245b89c10fc7d3f11612
lake exe cache get
Set-Location ..
./run.ps1
~~~

The [script](P1/run.ps1) downloads two MIT-hosted solution exports, checks their [uncompressed hashes](P1/hashes.txt) and [replays](P1/replay/Main.lean) the additional declarations against the pinned Mathlib environment. Each proof is compiled separately because both define the name OMA.solution. The local checks used the individual commands. A clean-machine run of the bundled script remains untested.

Both checkOriginal declarations report only propext, Classical.choice and Quot.sound. The second proof explicitly unfolds an automatically generated matcher, which may change across versions. The [older toolchain tests](README.zh-CN.md) document two failed replay attempts and the LTS import restrictions.

## Sources and attribution

- The problem statements are adapted from [Open Math Agents](https://github.com/lefttosolve2/open-math-agents/tree/6c5dab6706d9a89471fea20defabb7e1202877d1/statements), with credits in the Lean files. The adaptations add proofs and standalone type checks. See the [Apache 2.0 terms](P1/replay/LICENSE).
- The arithmetic inputs come from [openai/math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence). The [four exponentials](https://math.mit.edu/~drew/schanuel/#FourExponentials) and [Hoffman](https://math.mit.edu/~drew/leopoldt/#HoffmanBasis) verification pages provide the proof exports. The large exports are downloaded separately.
- Both copies of Parse.lean adapt the [Lean 4.36.0 export reader](https://github.com/leanprover/lean4/blob/v4.36.0/src/lean/LeanExport/Parse.lean) to use consecutive expression indices and report progress. The original notices and license are included.
