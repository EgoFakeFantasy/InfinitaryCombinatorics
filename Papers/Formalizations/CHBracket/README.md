# 连续统与方括号划分 / The continuum and square-bracket partitions

**Haoxuan Ye**

[中文论文](Manuscript/bracket-zh.pdf) · [中文源码](Manuscript/bracket-zh.tex) · [English paper](Manuscript/bracket-en.pdf) · [English source](Manuscript/bracket-en.tex) · [Lean](../CHBracket.lean)

## 中文

### 与公开稿的对应

[《A Two-Color Bound for Pairs at the Second Uncountable Cardinal》](https://hexagonmath.org/2612.08403v1) 的定理 1.1 从可测基数出发。在具体偏序的布尔完备化中，配套证明对任意有限着色名字给出两色界，再对可数着色名字推出模三遗漏。在宿主可测基数假设下，`Object.independence` 证明了强着色句相对于 ZFC 加“连续统为 ℵ₂”的独立性。本目录另附可测基数版本的中英文稿。公开稿第 9 节将假设减弱为 strongly Ramsey 基数，这一步尚未形式化。

原问题见 Todorčević 与 Zhang 的 [Stepping up to higher dimensions](https://arxiv.org/abs/2611.35292) 第 10 节，问题 10.1。令 $R$ 表示存在一个着色 $c:[\omega_2]^2\to\omega$，使每个势为 $\aleph_1$ 的子集都出现所有自然数颜色。问题问 $\neg\mathrm{CH}\Rightarrow R$ 是否成立。

[Independence.lean](Independence.lean) 的 `Object.independence` 在 Lean 的环境宇宙中假设存在一个不可数基数 $\kappa$，其初始序数上有非主的 $\kappa$ 完备超滤子。结论同时包含以下三项。每项都给出正反两种扩展的一致性，以及对应句子及其否定均不可导。

| YesMetaZFC 中的理论 | 未决定的句子 |
| --- | --- |
| $\mathrm{ZFC}+2^{\aleph_0}=\aleph_2$ | $R$ |
| $\mathrm{ZFC}+\neg\mathrm{CH}$ | $R$ |
| $\mathrm{ZFC}$ | $\neg\mathrm{CH}\Rightarrow R$ |

[QuestionSentence.lean](QuestionSentence.lean) 用纯集合论语言写出 `strong`、`ch` 和 `question`。颜色关系在不同顶点上对称且唯一，子集和颜色均在模型内量化。[Statement.lean](Statement.lean) 的 `question_iff` 另行核对基础库的方括号记号。用环境宇宙中的大基数构造模型与在弱元理论中从一个一致性命题推出另一个一致性命题是两个不同目标。这里证明前者。

### 证明导航

* [Measure](Measure.lean)、[Chain](Chain.lean)、[Collapse](Collapse.lean) 和 [NewContinuum](NewContinuum.lean) 处理基数、链条件、坍缩与连续统。[Plan](Plan.lean) 和 [Family](Bundle.lean) 使用连续地址和可数支撑直接定义偏序。证明只需该偏序自身的性质。此处未形式化它与手稿第 2 节所述迭代的等价性。
* [PureTransfer](PureTransfer.lean)、[Palette](Palette.lean)、[Limits](Limits.lean) 和 [Graph](Graph.lean) 将两次提升得到的有限约束化为匹配历史上的两色界。[HistoryFusion](HistoryFusion.lean)、[Play](Play.lean) 和 [Hits](Hits.lean) 处理长为 $\omega_1$ 的构造、融合与选择。
* [FiniteColors](FiniteColors.lean) 和 [Residues](Residues.lean) 在布尔完备化中对任意有限着色名字给出两色界，再对可数着色在同一大集上省去一个完整的模三剩余类。[MeasurableModel](MeasurableModel.lean) 将遗漏颜色的结论送入 YesMetaZFC。
* [ProductModel](ProductModel.lean) 以可数闭坍缩和有限条件着色的乘积得到 $R$。这一侧无需大基数或环境宇宙的 CH 假设。[SentenceModels](SentenceModels.lean) 把两个构造放到同一语句下比较。

## English

### Relation to the public preprint

The companion manuscripts here cover the measurable-cardinal argument in [*A Two-Color Bound for Pairs at the Second Uncountable Cardinal*](https://hexagonmath.org/2612.08403v1). For the measurable-cardinal case of §1, the Lean development proves the two-colour bound for all finite colouring names in the Boolean completion of a concrete forcing and derives omission of a residue class for countable colourings. The object-language statements concern the continuum and the strong colouring relation. The reduction to a strongly Ramsey cardinal in §9 of the public preprint remains unformalized.

Todorčević and Zhang ask in [Stepping up to higher dimensions](https://arxiv.org/abs/2611.35292), §10, Question 10.1, whether failure of CH implies that a single colouring of pairs from $\omega_2$ by natural numbers takes every colour on every subset of size $\aleph_1$. Write $R$ for the existence of such a colouring.

Assuming an uncountable cardinal carrying a nonprincipal cardinal-complete ultrafilter in the ambient Lean universe, `Object.independence` gives consistency of each sign and nonderivability of both signs for each row of the table above. The first two rows concern $R$ and the last concerns the implication. The project uses the actual YesMetaZFC derivation relation. The hypothesis supplies a measure in the metatheory. A proof from the syntactic consistency of a large-cardinal theory alone would require a further formalization.

The negative model uses a countably supported forcing of continuous charts and countable partial collapse maps. The argument establishes its required properties directly. The equivalence of this presentation to the iteration in §2 of the manuscript lies outside the Lean development. Two lifts, finite decisions, fusion, and the closed-graph selection argument bound every finite colouring name by two colours on a set of size $\aleph_1$. Reduction modulo three omits a whole residue class for countably many colours. The positive model uses a countably closed collapse times a finite-condition colouring. It requires no ambient CH assumption. Both models satisfy $2^{\aleph_0}=\aleph_2$.

## 检验 / Verification

从库根目录运行下列命令，使用锁定的 Lean 4.37.1、Mathlib 4.37.1 和 [YesMetaZFC](https://github.com/lanxinge/YesMetaZFC/tree/7c3c00a3e12d30cc6026a53c7613f764ed708cc8)。

Run these commands from the repository root with its pinned Lean 4.37.1, Mathlib 4.37.1 and YesMetaZFC dependencies.

```sh
lake build Formalizations.CHBracket
lake env lean CheckFormalizations.lean
pwsh -NoProfile -File ./verify.ps1
```

[Main.lean](Main.lean) 汇总项目。[CheckFormalizations.lean](../../../CheckFormalizations.lean) 展开主要量词。[Audit.lean](../../../Audit.lean) 检查依赖。The full verification checks import coverage, unfolded statements and axiom dependencies, and writes a source-hash manifest.
