# 论文档案与研究项目 · Papers and research projects

[中文](#中文) | [English](#english)

## 中文

各篇论文共用根目录的 Lake 项目。在仓库根目录运行 `./verify.ps1`，即可核对陈述、快照和证明依赖。目录按论文归档，每篇的证明范围以对应的覆盖表为准。

| 论文 | Lean 入口 | 证明范围 |
| --- | --- | --- |
| [MAD 拉回谱](Formalizations/PullbackSpectrumMAD/README.md) | [Formalizations.PullbackSpectrumMAD](Formalizations/PullbackSpectrumMAD.lean) | 实际双塔构造、固定共轭映射、精确 P/Q 谱及 ADS/Chang 接口；核心模型覆盖与力迫一致性为显式外部输入。 |
| [Katětov maximal MAD families from the splitting number](Formalizations/KatetovMaximalMADSplitting/README.md) | [Formalizations.KatetovMaximalMADSplitting](Formalizations/KatetovMaximalMADSplitting.lean) | 在 𝔰=ℵ₁ 或 𝔰=𝔟 下，构造连续统大小、完全可分、弱紧、Katětov-uniform 且 Katětov 极大的 MAD 族；两条组合证明均已形式化。Cohen 名层与宿主组合结论的范围见说明。 |
| [Meeting Principles, MAD Families, and the Katětov Order](Formalizations/MeetingMADSeries/README.md) · [hexagon:2612.08935v1](https://hexagonmath.org/2612.08935) | [Formalizations.MeetingMADSeriesFull](Formalizations/MeetingMADSeriesFull.lean) | 统一可测内模型下界、固定 dyadic 理想的相对一致性与同一模型中的命名否定结论；任意 tall analytic P-ideal 的一般一致性结果尚未完成 Lean 形式化。详见[验证范围](Formalizations/MeetingMADNegativeInner/README.md)。 |
| [连续统与方括号划分](Formalizations/CHBracket/README.md) | [Formalizations.CHBracket](Formalizations/CHBracket.lean) | 假设 Lean 环境中有可测基数，证明 YesMetaZFC 的 ZFC 对原蕴含双向不可证。即使固定 $2^{\aleph_0}=\aleph_2$，全色着色的存在性仍然独立。 |
| [普遍零测集的加性](Formalizations/UniversalNull/README.md) | [Formalizations.UniversalNull](Formalizations/UniversalNull.lean) | [严格分离的布尔值证明](Formalizations/UniversalNull/MATHLIB_SEPARATION.md)及 Lean 元理论中的一致性定理。[完整基数配置](Formalizations/UniversalNull/PRODUCT.md)无需地模算术假设。 |
| [R0 · Replacement, traces and extensions](Formalizations/R0/README.md) | [Formalizations.R0](Formalizations/R0.lean) | [论文对应表](Formalizations/R0/PAPER_COVERAGE.md)列出规模谱、替换、迹集和扩张定理。[原始快照](Formalizations/R0/Snapshot/)与论文放在一起。 |
| [FI MAD 独立性 · Weak separation and finite-trace coding](Formalizations/FIMAD/Manuscript/FI_MAD_independence.pdf) | [Formalizations.FIMAD](Formalizations/FIMAD.lean) | 已证 CH 下的存在性及 s < ap 下的不存在性。完整独立性还需要相对一致性等步骤，详见[覆盖表](Formalizations/FIMAD/README.md)和[论文源码](Formalizations/FIMAD/Manuscript/main.tex)。 |

原有的 Lean 导入名继续可用。

~~~lean
import R0
import Formalizations.R0.Paper
import Formalizations.FIMAD.Main
~~~

## English

**Paper formalizations**

The papers use the root Lake project. Run `./verify.ps1` there to check statements, snapshot integrity and proof dependencies. Public Lean imports are unchanged.

| Paper | Entry and scope |
|---|---|
| [Countably many Katětov self-reductions of a MAD family](Formalizations/PullbackSpectrumMAD/README.md) | [Lean entry](Formalizations/PullbackSpectrumMAD.lean): actual two-tower realization, fixed conjugate maps, exact profile, ADS and Chang interfaces; deep inner-model and forcing consistency results are external inputs. |
| [Katětov maximal MAD families from the splitting number](Formalizations/KatetovMaximalMADSplitting/README.md) | [Lean entry](Formalizations/KatetovMaximalMADSplitting.lean): continuum-sized completely separable, weakly tight, Katětov-uniform and Katětov-maximal MAD under either 𝔰=ℵ₁ or 𝔰=𝔟. Both combinatorial constructions are checked; see the README for the exact Cohen-name scope. |
| [Meeting Principles, MAD Families, and the Katětov Order](Formalizations/MeetingMADSeries/README.md) · [hexagon:2612.08935v1](https://hexagonmath.org/2612.08935) | [Lean entry](Formalizations/MeetingMADSeriesFull.lean): native uniform measurable-inner-model lower bounds, fixed-dyadic relative consistency with named negative consequences in one model, and explicit method boundaries. The arbitrary tall analytic P-ideal consistency result remains a mathematical proof. [Verification scope](Formalizations/MeetingMADNegativeInner/README.md). |
| [The continuum and square-bracket partitions](Formalizations/CHBracket/README.md) | [Lean entry](Formalizations/CHBracket.lean). Assuming a measurable cardinal in the metatheory, YesMetaZFC leaves the strong colouring undecided even at $2^{\aleph_0}=\aleph_2$. |
| [Additivity of universal nullity](Formalizations/UniversalNull/README.md) | [Lean entry](Formalizations/UniversalNull.lean). [Boolean-valued proof of strict separation](Formalizations/UniversalNull/MATHLIB_SEPARATION.md) and consistency in Lean’s metatheory. The [full spectrum](Formalizations/UniversalNull/PRODUCT.md) uses no ground arithmetic hypotheses. |
| [R0](Formalizations/R0/README.md) | [Paper](Formalizations/R0/Paper.lean) covers the spectrum, replacement, traces and extension. See the [snapshot](Formalizations/R0/Snapshot/) and [expanded R0 checks](Formalizations/R0/CheckR0.lean). |
| [FI MAD](Formalizations/FIMAD/README.md) | [Main](Formalizations/FIMAD/Main.lean) proves existence under CH and nonexistence under 𝔰 < ap. The [paper](Formalizations/FIMAD/Manuscript/FI_MAD_independence.pdf) uses additional relative consistency results. The coverage table separates these from the Lean proofs. |

## 研究项目 · Research projects

[Sh:805, §2.7](Research/Sh805/README.md) uses the native PCF core. Its independent entry records checked intermediate results, not a formalization of the full theorem.
