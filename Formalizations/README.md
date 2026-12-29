# 基于本库的无穷组合问题形式化

[中文](#中文) | [English](#english)

## 中文

本目录专门收录基于本仓库的基础工具、定义和已证定理完成的无穷组合相关问题形式化。每个问题使用独立子目录，提供可编译入口、数学陈述、来源说明和验收方法。

各篇论文归在[论文档案](../Papers/README.md)，各自的覆盖表区分已证内容和未形式化部分。下表保留旧项目入口，并单列仍在研究的 Sh:805。

### 已收录项目

| 项目 | 数学内容 | Lean 入口 | 状态 |
| --- | --- | --- | --- |
| [MAD 拉回谱](../Papers/Formalizations/PullbackSpectrumMAD/README.md) | 普通 MAD 的 Katětov 自约化与精确谱 | [Formalizations.PullbackSpectrumMAD](../Papers/Formalizations/PullbackSpectrumMAD.lean) | 双塔、固定映射、ADS/Chang 组合接口均形式化；大基数与力迫 theorem 为外部输入。 |
| [Katětov 极大 MAD](../Papers/Formalizations/KatetovMaximalMADSplitting/README.md) | 𝔰=ℵ₁ 或 𝔰=𝔟 下的连续统大小、完全可分、弱紧且 Katětov-uniform、极大 MAD | [Formalizations.KatetovMaximalMADSplitting](../Papers/Formalizations/KatetovMaximalMADSplitting.lean) | 两条组合构造完成；不涉及 Katětov 最大元。Cohen 名层与集合论解释分列。 |
| [Meeting MAD](../Papers/Formalizations/MeetingMADSeries/README.md) · [预印本 2612.08935v1](https://hexagonmath.org/2612.08935) | Meeting 原则、Katětov 序、MAD 族的可测内模型下界及相对一致性 | [Formalizations.MeetingMADSeriesFull](../Papers/Formalizations/MeetingMADSeriesFull.lean) | 已形式化统一可测内模型下界及固定 dyadic 理想的同一模型否定结论；任意 tall analytic P-ideal 的一般相对一致性仍为论文中的数学证明。详见[验证范围](../Papers/Formalizations/MeetingMADNegativeInner/README.md)。 |
| [CHBracket](../Papers/Formalizations/CHBracket/README.md) | 连续统假设与第二个不可数基数上的方括号划分关系 | [Formalizations.CHBracket](../Papers/Formalizations/CHBracket.lean) | 在 Lean 环境的可测基数假设下，证明原蕴含在 YesMetaZFC 中双向不可证。 |
| [UniversalNull](../Papers/Formalizations/UniversalNull/README.md) | 普遍零测集的加性 | [Formalizations.UniversalNull](../Papers/Formalizations/UniversalNull.lean) | [单个强迫上的严格分离](../Papers/Formalizations/UniversalNull/MATHLIB_SEPARATION.md)，Lean 元理论中的一致性。[完整基数配置](../Papers/Formalizations/UniversalNull/PRODUCT.md)无需地模算术假设。一阶内部推导仍待完成。 |
| [Roitman](Roitman/README.md) | 𝔡 = ℵ₁ 推出 𝔞 = ℵ₁，及非 FI MAD 见证 | [Bridge](Roitman/Bridge.lean)、[NonFI](Roitman/NonFI.lean) | 第一种构造与本库不变量、R0 对接 |
| [经典结果](Classics/README.md) | Ψ 空间、区间分裂、𝔟 的正则性与 cf(𝔡) | [Ψ](Classics/Psi.lean)、[区间](Classics/Intervals.lean)、[共尾度](Classics/Cofinality.lean) | 主库验收，含单独陈述检查 |
| [R0](../Papers/Formalizations/R0/README.md) | 最小规模 s、完整规模谱、统一 MAD 构造、迹集实现、替换及条件转移 | [Formalizations.R0.Paper](../Papers/Formalizations/R0/Paper.lean) | 保留原始快照，含大小为 a 的非 FI MAD 族存在当且仅当 s ≤ a |
| [A1](A1/README.md) | 固定深度一类型猜测推出 KA；显式三倍抽稀及逐梯反染色；两个内部附录引理 | [Formalizations.A1.Main](A1/Main.lean) | 内部组合证明完成；外部相容性结果不在形式化范围内 |
| [A2](A2/README.md) | 任意序数长度的单色四点定理、omega 长度三角形定理、锐性及颜色集边界 | [Formalizations.A2.Paper](A2/Paper.lean) | 论文编号结果、内部引理与显式反例完成；无穷及不可数分支问题不在结论内 |
| [FIMAD](../Papers/Formalizations/FIMAD/README.md) | 有限迹编码、弱分离与基数不变量 | [Formalizations.FIMAD.Main](../Papers/Formalizations/FIMAD/Main.lean) | 已证明 CH 下的构造和 s < ap 下的不存在性，模型假设见项目说明 |
| [Sh:805 §2.7](../Papers/Research/Sh805/README.md) | 局部行谱、切点超滤和梯级投影 | [Formalizations.Sh805](../Papers/Formalizations/Sh805.lean) | 仅收录已核中间结果，不宣称证明完整定理 |

R0 的原始本地证明先于基础库完成，其定义和引理随后纳入本库。本条目是该证明在本库中的应用入口，不表示重新证明了一个新的数学结果。

### 使用与验证

```lean
import Formalizations.R0.Paper
-- 导入全部已收录项目时可使用 import Formalizations
open InfinitaryCombinatorics.Formalizations.R0
```

在仓库根目录运行：

```text
lake build
lake env lean CheckFormalizations.lean
lake env lean Audit.lean
```

Windows 可运行 `./verify.ps1` 完成统一验收。当前证据见 [验收清单](../verification/manifest.json)、[应用陈述检查](../verification/formalizations-statements.log) 和 [公理审计](../verification/axiom-audit.log)。这些是本地 Lean 内核检查记录。

### 后续贡献

新增应用目录请在 lakefile.toml 的 Formalizations 库 globs 中登记模块前缀。归档论文使用独立源码根 PaperResults，公共导入名保持不变。

每个问题放入 `Formalizations/<项目名>/`，至少包含中英双语 `README.md` 和一个 Lean 入口；README 写明主定理、所有附加假设、使用的基础库模块、来源与尚未形式化的部分。

通用工具放在 `InfinitaryCombinatorics/`，问题专属证明放在本目录。声明使用 `InfinitaryCombinatorics.Formalizations.<项目名>` namespace，并在根目录 `Formalizations.lean` 加入入口 import。基础库不反向导入应用项目，以免形成依赖循环。

贡献需接入 `CheckFormalizations.lean` 的语义陈述检查与 `Audit.lean` 的必需声明清单，运行完整构建、源码缺口扫描和传递公理审计。允许的公理依赖为 `propext`、`Classical.choice`、`Quot.sound`；不能将研究目标作为额外公理加入。文献优先权、数学意义与 Lean 内核通过是不同的证据，应分别说明。

### FI MAD trace coding

[FIMAD](../Papers/Formalizations/FIMAD/README.md), entry `Formalizations.FIMAD.Main`, proves uniform finite-trace coding, ap <= b <= a, the exact FI cutoff and nonexistence under s < ap alone, and the full CH construction of an infinite FI MAD family of size aleph_1. A pinned YesMetaZFC dependency checks a generic consistency-to-independence schema. Forcing constructions, relative consistency of CH, the object-language semantic bridge, the stronger published positive result, and the full independence theorem remain unverified; see the coverage table.

## English

**Formalized applications**

These applications import the public library. Each directory gives its mathematical assumptions, provenance, Lean entry point and coverage. The paper projects share a separate [archive](../Papers/README.md) and keep their public imports.

| Project | Results and entry points |
|---|---|
| [MAD pullback spectrum](../Papers/Formalizations/PullbackSpectrumMAD/README.md) | Exact simultaneous Katětov self-reduction profile | [Formalizations.PullbackSpectrumMAD](../Papers/Formalizations/PullbackSpectrumMAD.lean) | Actual tower, fixed maps, index equivalences and coordinate return checked; deep large-cardinal and forcing theorems are external inputs. |
| [Katětov-maximal MAD](../Papers/Formalizations/KatetovMaximalMADSplitting/README.md) | [Entry](../Papers/Formalizations/KatetovMaximalMADSplitting.lean). Both 𝔰=ℵ₁ and 𝔰=𝔟 yield a continuum-sized completely separable, weakly tight and Katětov-uniform/maximal MAD. Maximal is not greatest. |
| [Meeting MAD](../Papers/Formalizations/MeetingMADSeries/README.md) · [Preprint 2612.08935v1](https://hexagonmath.org/2612.08935) | [Unified entry](../Papers/Formalizations/MeetingMADSeriesFull.lean). Native uniform measurable-inner-model lower bounds and fixed-dyadic relative consistency with named negative consequences in one model; the arbitrary tall analytic P-ideal result is a paper-level mathematical proof. [Verification scope](../Papers/Formalizations/MeetingMADNegativeInner/README.md). |
| [CHBracket](../Papers/Formalizations/CHBracket/README.md) | [Entry](../Papers/Formalizations/CHBracket.lean). Independence of the square-bracket question at ℵ₂ in YesMetaZFC, assuming a measurable cardinal in the Lean universe. |
| [UniversalNull](../Papers/Formalizations/UniversalNull/README.md) | [Entry](../Papers/Formalizations/UniversalNull.lean) and [Boolean proof of strict separation](../Papers/Formalizations/UniversalNull/MATHLIB_SEPARATION.md). The consistency result uses Lean’s metatheory. The [full spectrum](../Papers/Formalizations/UniversalNull/PRODUCT.md) uses no ground arithmetic assumptions. The first-order derivation remains incomplete. |
| [Roitman](Roitman/README.md) | [Bridge](Roitman/Bridge.lean) proves 𝔡 = ℵ₁ implies 𝔞 = ℵ₁. [NonFI](Roitman/NonFI.lean) obtains a non-FI MAD witness. |
| [Classics](Classics/README.md) | Ψ spaces, splitting by intervals, regularity of 𝔟 and a bound on cf(𝔡). |
| [R0](../Papers/Formalizations/R0/README.md) | [Paper](../Papers/Formalizations/R0/Paper.lean) covers the minimum 𝔰, the spectrum, replacement and trace realization. The original proof predates this library. |
| [A1](A1/README.md) | [Main](A1/Main.lean) derives KA from depth-one type guessing. External consistency results are outside the proof. |
| [A2](A2/README.md) | [Paper](A2/Paper.lean) covers finite monochromatic sets, sharpness and colour bounds. Infinite branches remain outside the statements. |
| [FI MAD](../Papers/Formalizations/FIMAD/README.md) | [Main](../Papers/Formalizations/FIMAD/Main.lean) proves existence under CH and nonexistence under 𝔰 < 𝔞ₚ. See the coverage table for the remaining consistency inputs. |
| [Sh:805 §2.7](../Papers/Research/Sh805/README.md) | [Formalizations.Sh805](../Papers/Formalizations/Sh805.lean) provides checked intermediate results, not the full theorem. |

Import `Formalizations` for all projects. Run `./verify.ps1` at the repository root. The [manifest](../verification/manifest.json), [statement checks](../verification/formalizations-statements.log) and [audit](../verification/axiom-audit.log) document local verification.

For a new application, register its module prefix in `lakefile.toml`, add the import to `Formalizations.lean`, and include a bilingual README and checks in `CheckFormalizations.lean` and `Audit.lean`. Keep reusable lemmas in the public library. Use the namespace `InfinitaryCombinatorics.Formalizations.<Project>` and document all assumptions. The audit permits only `propext`, `Classical.choice` and `Quot.sound`.
