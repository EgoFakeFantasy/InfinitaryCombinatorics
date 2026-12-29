# Katětov maximal MAD families from the splitting number

[中文](#中文) | [English](#english)

## 中文

Lean 入口：[Formalizations.KatetovMaximalMADSplitting](../KatetovMaximalMADSplitting.lean)。

这里只讨论 Katětov **极大**元（maximal），不讨论 Katětov **最大**元（top）。两个充分条件分别形式化：

* `katetov_maximal_of_s_eq_aleph_one`：若 𝔰 = ℵ₁，则存在大小为连续统的 MAD 族，同时完全可分、弱紧、Katětov-uniform，且为 Katětov 极大元。无需 𝔟 = 𝔠 或连续统正则。
* `katetov_maximal_of_s_eq_b`：若 𝔰 = 𝔟，则得到完全相同的结论。包括 𝔰 = 𝔟 < 𝔠 的情形；当 𝔰 = 𝔟 = 𝔠 时，利用 𝔟 的正则性处理极限阶段。
* `exists_katetov_maximal_splitting`：展开的两条条件之一推出同一组合定理。

证明在自然数的实际无限子集、生成理想和 Katětov 序上进行。没有把极大元替换为最大元，也没有以可数近似代替连续统规模。

### 证明导航

| 论文环节 | Lean 模块与关键内容 |
|---|---|
| §1：约化对与理想闭包 | [Algebra](Algebra.lean)：有限误差等价、约化像的几乎不交性、生成理想在像与逆像下闭合、左右消去及右因子公约数。 |
| §2：幺半群扩张 | [MapClasses](MapClasses.lean)、[Blocks](Blocks.lean)、[NormalForms](NormalForms.lean)、[RightGCD](RightGCD.lean)：真实递增映射的模有限商、稀疏逆映射、约化块、唯一正规形及最大公右因子；旧种子的独立性及有限逆像不变量。 |
| §§3–5：分裂树、分支与种子 | [Nodes](Nodes.lean)、[TreeHistory](TreeHistory.lean)、[LedgerJobs](LedgerJobs.lean)、[FreshBranch](FreshBranch.lean)、[BranchRead](BranchRead.lean)：有限层同时分裂、全部祖先任务的可数调度、初始标签计数与新鲜分支。 [TailAvoid](TailAvoid.lean)、[SparseSelection](SparseSelection.lean)、[SingleChoice](SingleChoice.lean)、[RowChoice](RowChoice.lean)：统一有限误差、单集稀疏选择、行选择、有穷列与尾列记录。 |
| 补充 A–D：𝔰 = 𝔟 | [SmallRefinement](SmallRefinement.lean)、[HighBranchRead](HighBranchRead.lean)、[HighReadAdapters](HighReadAdapters.lean)：少于 𝔟 个谓词的共同细化、整块分裂、少于 𝔟 个活动映射的树构造、原集与行的统一尾部修剪。 |
| §6：完整递归 | [StageState](StageState.lean)、[StageSetExtension](StageSetExtension.lean)、[StageRowExtension](StageRowExtension.lean)、[Steps](Steps.lean)、[Construction](Construction.lean)：真实阶段扩张接口及两条条件的实例。 [FinalRecursionSchedule](FinalRecursionSchedule.lean)、[FinalRecursionTrim](FinalRecursionTrim.lean)、[FinalRecursionSize](FinalRecursionSize.lean)：长度连续统的良基递归、极限并集、实际代表的文字包含及大小等式。 |

### Cohen 推论范围

`cohen_name_countable_exceptions` 和 `cohen_splitting_value` 是库中实际 Cohen 完备布尔代数的名称及分裂值定理。`splitting_eq_aleph_one_of_countable_exceptions` 和 `katetov_maximal_of_countable_exceptions` 则在宿主集合论中严格证明：若至少有 ℵ₁ 个坐标，且对每个无限集只有可数多个坐标不分裂它，则 𝔰 = ℵ₁，并获得上述完整 MAD 族。因此标准 Cohen 扩张的共同支撑论证与本构造精确对接。未宣称将整个组合证明自动翻译成任意 ZFC 模型中的一阶语法证明；也未重新定义 Cohen 强迫或替换其布尔代数。

## English

Entry point: [Formalizations.KatetovMaximalMADSplitting](../KatetovMaximalMADSplitting.lean).

The following statements concern Katětov **maximality**, not the existence or nonexistence of a Katětov greatest element.

* `katetov_maximal_of_s_eq_aleph_one`: if 𝔰 = ℵ₁, there is a MAD family of size continuum which is completely separable, weakly tight, Katětov-uniform and Katětov-maximal. Neither 𝔟 = 𝔠 nor regularity of the continuum is assumed.
* `katetov_maximal_of_s_eq_b`: the same conclusion under 𝔰 = 𝔟, including 𝔰 = 𝔟 < 𝔠. At 𝔰 = 𝔟 = 𝔠, regularity of the bounding number supplies the limit-stage cardinal budget.
* `exists_katetov_maximal_splitting`: both sufficient hypotheses imply the explicit native MAD conclusion.

The formalization constructs the actual finite-error increasing-map classes and their extended monoids, verifies reduced-image disjointness and closure of the generated ideal, carries out both splitting tree constructions and executes the continuum-long recursion. Literal containment in complete separability is obtained by trimming distinct selected actors while preserving the ideal; cardinality is proved by injection from the reals. See the module table above.

The Cohen Boolean-name endpoints `cohen_name_countable_exceptions` and `cohen_splitting_value` use the native Cohen completion. The host-set-theoretic endpoints `splitting_eq_aleph_one_of_countable_exceptions` and `katetov_maximal_of_countable_exceptions` derive the full conclusion from the explicit countable-exception criterion for coordinate splitters. This records the standard fresh-coordinate argument separately from the new combinatorial proof. It does not claim a syntactic internalization of the whole host proof into arbitrary object-language models of ZFC.

### References / 文献

* Mildenberger, Raghavan and Steprāns, [Splitting families and complete separability](https://arxiv.org/abs/1204.1810), Theorem 6. The simultaneous row-splitting and positive-splitting input is already formalized in this library.
* Hrušák and García-Ferreira, [Ordering MAD families a la Katětov](https://doi.org/10.2178/jsl/1067620190), Corollary 3.8; also Guzmán, [Katětov order on MAD families](https://doi.org/10.1017/jsl.2023.25), Proposition 30. The implication from weak tightness and uniformity to maximality uses the native checked theorem `WeaklyTight.maximal_of_uniform`.

### Verification / 验证

Use the pinned Lean 4.37.1 and Mathlib dependency of the repository.

```sh
lake build Formalizations.KatetovMaximalMADSplitting
lake env lean --root Papers Papers/Formalizations/KatetovMaximalMADSplitting.lean
```

The entry is registered in the umbrella library and its two hypotheses are restated against the native predicates in the repository statement checks. The expected axiom set is restricted to the standard Lean axioms `propext`, `Classical.choice` and `Quot.sound`. See the [verification record](VERIFICATION.md) for the precise checked scope.
