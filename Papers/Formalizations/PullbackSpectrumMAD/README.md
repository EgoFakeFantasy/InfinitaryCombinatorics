# Countably many Katětov self-reductions of a MAD family

[中文](#中文) | [English](#english)

## 中文

本目录形式化 Haoxuan Ye 提供的研究稿件 *Countably many Katětov self-reductions of a MAD family: The cardinalities of simultaneous pullbacks* 的组合论核心。稿件为独立数学工作；本目录的 Lean 实现由 AI 辅助完成并进行内核逐项检查。本文档不将稿件的作者身份、已发表状态或外部定理的证明归于形式化执行者。

**统一入口：** `import Formalizations.PullbackSpectrumMAD`。

实际对象为自然数上的普通无限极大几乎不交族，且只用两个预先固定的点映射。定义中的拉回必须为无限集并在模有限意义下落入唯一生成元；`selfReduction_ideal_iff` 将这一标签条件与真实有限生成理想的成员关系等价起来。

| 稿件结果 | Lean 核验的端点与范围 |
|---|---|
| A、E | `fixed_b_KB`：真实双塔和外层移位构造，自然数上的 MAD、连续统大小、每个无限 θ≤c 的 P/Q 同时最大值 F(θ)、最终分离、统一有限坐标标签；固定置换 a 将族映到自身且满射，固定单射 b 保持生成理想，拉回由共轭 aⁿba⁻ⁿ 给出。输入是所有相关奇异基数的 IndexS。 |
| A、C | `cofinal_ADS_receiver`：同一个谱见证满足每个相关奇异基数处的遗传逐点分离跳跃，且固定 a 置换该族到自身；`separatedAt_iff_cofinalADS` 给出单个奇异基数处的共尾 ADS 形式与实际 MAD 配置的等价。 |
| B | `woodin_lower_interface`：以 Jensen–Steel 核心模型及 Matet 的 square* 到 ADS 接口为显式外部前提，非存在推出 Woodin 内模型；`chang_no_spectrum`：在 c≥ℵω+1 且 Chang 的可数组合反射接收条件下不能存在目标谱族。 |
| D | `spectrum_iff_allIndexS`：全谱的 ZFC 精确组合判据；`indexS_alephOmega_iff_not_compression`：第一跳的稀疏/压缩等价。可数覆盖保持的组合步骤单独核验，而非完整力迫模型形式化。 |
| F | `spectrum_from_coordinate_tests` 与 `SpectrumWitness.coordinate_return`：在真实坐标语义下核验常量上界、可变池下界、标准支撑提取和反向最大值。适用于每个非主超滤与任意趋向无穷的指标序列；coordinate_return_uniform 先选定同一个标准池 D，再对所有超滤与指标序列成立。 |
| 额外边界 | `SpectrumWitness.not_weakTight_at_jump`、`SpectrumWitness.no_positive_powers_at_jump`：有真正跳跃时排除弱紧致 MAD 和单一映射正幂方案。 |
| 非标准扩张接口 | `standard_support_wellFounded`、`indexS_of_stage_support`、`stage_profile_max` 对任意良基阶段的标准支撑/有限证书推理作条件化核验。不是对所有任意指标超幂的完整模型构造。 |

**外部输入：** 本目录不手工构造 Woodin 内模型、核心模型覆盖、完整 square*→ADS 证明、Chang 猜想的力迫模型或任意高度的全部模型论语义。它将这些深层背景与新组合论证的 Lean 内核证明严格分开。两个一致性界不宣称等一致；相对一致性上界的力迫 theorem 仍为文献输入。

## English

This directory formalizes the combinatorial core of Haoxuan Ye's author-provided research draft *Countably many Katětov self-reductions of a MAD family: The cardinalities of simultaneous pullbacks*. The mathematical draft is independent work; the Lean implementation and kernel-focused audit are AI-assisted. The implementation does not claim authorship of the manuscript or its cited external theorems.

**Unified entry:** `Formalizations.PullbackSpectrumMAD`.

### Scope and main declarations

- `Foundations` defines ordinary infinite MAD families, their actual finite-union generated ideals, and self-reductions with infinite almost-containment in a unique generator.
- `Distinguished`, `Transversals`, `RowGeometry`, `RowCompletion`, `HeightGeometry`, `HeightCompletion`, `InnerFamilies`, `TransitionGeometry`, and `InnerData` implement the actual separated-range, equivariant two-tower realization. The restricted and shift-invariant Zorn completions, sparse gap extraction, row and height completions, splitting of the glued generators, and every transition pullback are proved.
- `Horizontal`, `OuterGeometry`, `OuterMaps`, `OuterData`, `Profiles`, `CardinalBridge` and `Theorems` construct the single ordinary MAD on the natural numbers and the two fixed maps, including the exact table labels, injective default labels away from the possible exceptional row, continuum-many constant cases, and both simultaneously attained maxima.
- `Index`, `IndexCompression`, `IndexTable`, `IndexGlobal`, `IndexADS` and `Support` formalize the sparse-support index criterion, prefix reconstruction, disjoint blocks and tags, the cofinal ADS receiver and coordinate-level finite certificates.
- `Separated`, `External`, `Boundaries`, `Endpoints` provide the paper-facing results, and `SupportIteration` checks the abstract well-founded stage and finite-certificate extension beyond the single countable ultrapower.

The full spectrum is represented by `SpectrumWitness`. Its `r` is a genuine sequence of injective point maps and unique supporting generator labels, not merely an abstract label table. For every infinite θ≤c, the two maxima are exactly `spectrumF θ`; the same set D realizes both. The definition includes the eventual-difference clause and a single common label for **all** finite-coordinate tests.

| Result | Checked theorem |
|---|---|
| A/E: full actual existence with one fixed permutation and one fixed injection | `fixed_b_KB` (from `AllIndexS`) |
| A/C: full profile, all hereditary separated jumps and literal permutation onto the same family | `cofinal_ADS_receiver` (from standard cofinal ADS at the eligible cardinals) |
| C: single-jump equivalence with cofinal ADS | `separatedAt_iff_cofinalADS` |
| D: exact index criterion; first jump compression threshold | `spectrum_iff_allIndexS`; `indexS_alephOmega_iff_not_compression` |
| B: Woodin lower interface; Chang nonexistence | `woodin_lower_interface`; `chang_no_spectrum` |
| F: standard return and converse in coordinate semantics (one common constant pool before every filter and diverging sequence) | `spectrum_from_coordinate_tests`; `SpectrumWitness.coordinate_return_uniform` |
| §6.2 and §8.3 method boundaries | `SpectrumWitness.not_weakTight_at_jump`; `SpectrumWitness.no_positive_powers_at_jump` |

The inner-model premise in `woodin_lower_interface` is explicitly the external statement that absence of a proper class inner model with a Woodin cardinal implies the relevant cofinal ADS instances (Jensen–Steel core model successor correctness and square, followed by Matet). It is a supplied premise, **not** a new Lean axiom and **not** a formalized core model existence theorem. Likewise, `ChangForCountableMaps` is the countable-coordinate reflection consequence of the indicated two-cardinal Chang conjecture, from which the negative combinatorial conclusion is proved. No relative consistency or model-theoretic forcing construction is claimed as kernel-checked here. The separate `standard_support_wellFounded` and stage-certificate theorems verify the specified return interfaces; they do not assert an unconditional general support theorem for arbitrary external index ultrapowers. The countable-cover results are explicit combinatorial receivers, not a forcing metatheory proof of ccc absoluteness.

Primary background references (external):
- R. Jensen and J. Steel, [K without the measurable](https://math.berkeley.edu/~steel/papers/knombljune2013.pdf), Theorem 1.1.
- E. Schimmerling and M. Zeman, [Square in core models](https://doi.org/10.2307/2687750), Theorem 2.
- P. Matet, [arXiv:2308.14787](https://arxiv.org/abs/2308.14787), Fact 1.7.
- M. Eskew and Y. Hayut, [arXiv:1812.11768](https://arxiv.org/abs/1812.11768), Theorem 15 and Lemma 3 (from GCH and a κ^{+ω+1}-supercompact κ obtain the first-jump Chang pair; a subsequent ccc enlargement of the continuum preserves the required Chang statement, as cited by the draft).
- Y. Hayut, [Magidor–Malitz reflection](https://arxiv.org/abs/1512.09299), Theorem 17 (a (+ω+1)-subcompact κ with κ^{+ω} strong limit is a weaker local sufficient upper hypothesis). No equality of consistency strengths is asserted.

### Verification

Use the root-pinned Lean **4.37.1** and Mathlib **v4.37.1**. The new code uses Mathlib only. No private collaboration repository material is imported. Build and audit:

```sh
lake build Formalizations.PullbackSpectrumMAD
lake env lean Papers/Formalizations/PullbackSpectrumMAD/Checks.lean
```

`Checks.lean` prints the dependencies of the named article endpoints and checks every declaration in the project namespace using Lean's dependency collector. The permitted dependency list is exactly `propext`, `Classical.choice`, and `Quot.sound`. The root umbrella and verification audit also include this project. The additional theorem-specific external assumptions are visible in the statements.


For an independent cold replay with no cached project oleans, populate the pinned Mathlib dependency cache, then run from the repository root:

```powershell
./Papers/Formalizations/PullbackSpectrumMAD/replay.ps1
```

Optional parameters are `-DependencyRoot` (an already populated, revision-matching package directory), `-LeanExe`, and `-OutputDir` (must not exist). The replay writes per-module logs and a source/pin manifest to a new output directory.
