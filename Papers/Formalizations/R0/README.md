# R0：迹集、替换与非 fin-intersecting AD / MAD 族

[中文](#中文) | [English](#english)

## 中文

本目录形式化论文 *Replacement, traces and extensions in non-fin-intersecting almost disjoint families*（Haoxuan Ye，2026-09-28，[Zenodo v3](https://doi.org/10.5281/zenodo.22998055)）的数学结果。完整入口为 [Paper.lean](Paper.lean)；旧最小规模接口保留在 [Main.lean](Main.lean)。

- 非 FI 的无限 AD 族在自然数上的最小规模为分裂数 s；可实现的规模恰为闭区间 [s,c]。
- 统一构造自然数上规模恰为连续统 c 的非 FI MAD 族，对应原 Question 4.6 的不分基数情形的构造要求；最小规模结果对应 Question 4.9。
- 证明精确迹集实现、局部替换、正交类及扩张费用不变性、可数 AD 完备化、局部到整体费用界、可数交叠转移、放置公式与迹集分裂替换。
- 验证显式二进制编码及三角形附录。

**Question 4.10 已形式化。** 仅假设 s ≤ a，即存在自然数上大小恰为 a 的非 FI 无限 MAD 族；并证明此条件必要且充分。新增 [CellFinite](CellFinite.lean) 和 [Predecessor](Predecessor.lean) 复用已有可数补全与迹集分裂替换，未改动旧 R0 快照，也未加入额外公理。

### 证明导航

见 [论文—定理对应表及语义审查](PAPER_COVERAGE.md)，其中列出每条数学结论、入口及实现差异。

| 模块 | 内容 |
| --- | --- |
| [Main](Main.lean) | 原 R0 下界、最小值达到及最小元 |
| [BinaryCoding](BinaryCoding.lean)、[Selectors](Selectors.lean)、[TraceRealization](TraceRealization.lean) | 显式大端二进制编码、逐块选择、精确迹集实现 |
| [Spectrum](Spectrum.lean) | 规模谱 [s,c] |
| [Local](Local.lean)、[BinarySplitting](BinarySplitting.lean) | Zorn 扩张、局部替换、有限分裂、迹集判据及障碍 |
| [Remainder](Remainder.lean)、[BranchComparison](BranchComparison.lean) | 实际最小扩张余族、费用及分支比较 |
| [UniformMAD](UniformMAD.lean) | 规模 c 的统一非 FI MAD 构造 |
| [CountableParts](CountableParts.lean)、[CountableCompletion](CountableCompletion.lean) | 有限差异配对、实际基数 a、可数族完备化 |
| [LocalGlobal](LocalGlobal.lean)、[CountableTransfer](CountableTransfer.lean)、[Placement](Placement.lean) | 费用界、保持原集合的转移、精确放置公式 |
| [Triangle](Triangle.lean)、[Consequences](Consequences.lean) | 三角形显式构造、首个不同位阈值、单点块障碍 |

原始快照由[源哈希清单](../../../docs/r0-source-hashes.json)固定。主证明与树构造原样移至本目录的 `SnapshotMain.lean` 与 `SnapshotTreeConstruction.lean`。旧模块路径保留转发。公共层只引用 R0 的定义、下界、分裂数和搬运模块。

### 验证

工具链为 `leanprover/lean4:v4.30.0`，mathlib 锁定于 `c5ea00351c28e24afc9f0f84379aa41082b1188f`。运行：

```text
lake exe cache get
pwsh -File verify.ps1
```

`verify.ps1` 执行完整构建、使用示例、展开的主陈述检查、所有模块的入口覆盖、原 R0 快照哈希、禁止构造及空白检查，并审计全部项目声明的传递公理依赖。只允许 `propext`、`Classical.choice`、`Quot.sound`。

- [GitHub 自动验证](https://github.com/EgoFakeFantasy/InfinitaryCombinatorics/actions/workflows/lean.yml)
- [当前本地验收清单与源哈希](../../../verification/manifest.json)
- [R0 快照展开检查](CheckR0.lean)及[应用陈述检查](../../../CheckFormalizations.lean)
- [全声明公理审计](../../../Audit.lean)及[日志](../../../verification/axiom-audit.log)

CI 对推送版本重新运行相同验收并保存证据附件。验证链接须与具体提交对应；浮动分支页面本身不是成功验证的证据。

### 语义及来源

`ADFamily` 允许有限或空的局部族；`R0.AlmostDisjoint` 与 `MAD` 要求无限的族。所有 AD 成员均无限。`MaximalOn` 允许有限局部极大家族。正交类包括有限集合，扩张费用允许零及有限值，并证明最小值实际达到。FI 删除有限的限制迹后，对每个非空有限子族要求无限交。

论文的文献来源为 Corral–Rodrigues, *Fin-intersecting MAD families*, Filomat 38(7) (2024), 2563–2578，DOI [10.2298/FIL2407563C](https://doi.org/10.2298/FIL2407563C)。相对余族观点参考 Fuchino–Geschke–Guzmán–Soukup, *How to drive our families mad*。

Rodrigues 于 2026 年 9 月告知作者，他此前已借助 GPT-5.6-Sol 获得相同最小规模结论及相近的未发表证明；本项目不主张优先于该观察，其沟通不构成对本文或扩展结果的核验或背书。

核心论证及初始 Lean 证明由 GPT-6 Astra 生成；本次扩展由 Codex 根据完整论文生成并通过 Lean 内核验收。Haoxuan Ye 已人工核验除 Q4.10 新证明外的论文证明，并提出问题、协调研究、承担论文责任。本次更新将 Q4.10 也补入 Lean 形式化。自动形式验证不等同于独立人类同行审稿，也不认证文献优先权。

## English

**R0. Traces, replacement and non-fin-intersecting AD and MAD families**

This directory accompanies Haoxuan Ye's [paper, version 3](https://doi.org/10.5281/zenodo.22998055). Import [Paper](Paper.lean) for all results or [Main](Main.lean) for the original minimum theorem.

- The minimum size of a non-FI infinite AD family on ℕ is 𝔰. The exact spectrum for such AD families is [𝔰,𝔠]. [UniformMAD](UniformMAD.lean) constructs a non-FI MAD family of size 𝔠.
- For Question 4.10, [CellFinite](CellFinite.lean) and [Predecessor](Predecessor.lean) prove that 𝔰 ≤ 𝔞 is necessary and sufficient for a non-FI MAD family of size 𝔞.
- The [coverage table](PAPER_COVERAGE.md) identifies the coding, trace realization, replacement, orthogonal-class invariance, minimum extension costs, countable completion, transfer, placement and triangle proofs.

Local AD families can be finite. The global MAD convention requires infinitely many infinite members. Orthogonal classes include finite sets. The FI condition discards finite traces and tests every nonempty finite family of retained traces for infinite intersection.

Run `lake exe cache get` and `pwsh -File verify.ps1` at the repository root. [CheckR0](CheckR0.lean) unfolds the snapshot statements. [Application checks](../../../CheckFormalizations.lean), [snapshot hashes](../../../docs/r0-source-hashes.json), [audit](../../../Audit.lean) and the [verification manifest](../../../verification/manifest.json) document the remaining checks.

The paper builds on Corral–Rodrigues and the relative remainder perspective of Fuchino–Geschke–Guzmán–Soukup. Rodrigues reported a similar unpublished proof of the minimum result in September 2026. No priority over that observation is claimed. The initial proof and extensions used AI assistance. Haoxuan Ye checked the paper arguments apart from the new Question 4.10 proof. The kernel checks do not establish priority or independent peer review.
