# Shelah 猜测与 ccc 保持 · Shelah guessing and ccc preservation

[总入口 / Import](../InfinitaryCombinatorics/ShelahGuessing.lean) ·
[原生定义 / Native definitions](../InfinitaryCombinatorics/Principles/ShelahGuessing/Defs.lean) ·
[对象公式 / Object formulas](../InfinitaryCombinatorics/InnerModel/Guessing/Principle.lean) ·
[力迫应用 / Forcing applications](../InfinitaryCombinatorics/InnerModel/Guessing/CCC/Applications.lean)

```lean
import InfinitaryCombinatorics.ShelahGuessing

open InfinitaryCombinatorics InfinitaryCombinatorics.DoddJensen.Guessing
open Cardinal ShelahGuessing

universe u
example (ssh : PCF.ShelahStrong.{u}) {κ μ : Cardinal.{u}}
    (hk : ℵ₁ < κ) (hm : κ < μ) (hc : ℵ₀ < κ.ord.cof) : Pr μ κ :=
  above_of_ssh_from_derivation ssh κ μ hk hm hc
```

## 读法 / Reading order

箭头从输入指向使用它的定理。箭头两端的 `Pr` 使用相同的序型、累积点和相邻区间条件。
Arrows lead from hypotheses to their consumers. The interpretations of `Pr`
agree on order type, accumulation points and intervals between consecutive club points.

```text
               pp-SSH → CountableCoverFormula → H ℵ₁
                                                  ↓
    H θ on [θ, μ) → pr_of_meeting → Pr μ κ       │
                                                  │
WeakSquare → CoherentLists → W ────────────────(H)→ G ⇄ Pr χ⁺ ℵ₁
                   ↑                                  ↑
            regular χ > ℵ₁                  G → Pr uses H

    StrongADLadders ⇄ ¬G          Ground → Cardinals → Basic
                                         ↙             ↘
                         InclusionSentence     Sequence → Guessing
                                       ↘              ↙
                                         LocalForce
                                             ↓
                                    Sentence → Native → Applications
```

| 层 / Layer | 先读 / Start | 结论 / Results |
| --- | --- | --- |
| 原生 / Native | [Defs](../InfinitaryCombinatorics/Principles/ShelahGuessing/Defs.lean), [LocalDefs](../InfinitaryCombinatorics/Principles/ShelahGuessing/LocalDefs.lean) | [Global](../InfinitaryCombinatorics/Principles/ShelahGuessing/Global.lean), [LocalEquiv](../InfinitaryCombinatorics/Principles/ShelahGuessing/LocalEquiv.lean), [Lists](../InfinitaryCombinatorics/Principles/ShelahGuessing/Lists.lean) |
| PCF | [ShelahGuessingCover](../InfinitaryCombinatorics/PCF/ShelahGuessingCover.lean) | [Global](../InfinitaryCombinatorics/PCF/ShelahGuessingGlobal.lean), [Local](../InfinitaryCombinatorics/PCF/ShelahGuessingLocal.lean), [Regular](../InfinitaryCombinatorics/PCF/RegularGuessing.lean), [Ladders](../InfinitaryCombinatorics/PCF/ShelahGuessingLadders.lean) |
| 对象推导 / Kernel | [Principle](../InfinitaryCombinatorics/InnerModel/Guessing/Principle.lean), [Systems](../InfinitaryCombinatorics/InnerModel/Guessing/Systems.lean) | [Global](../InfinitaryCombinatorics/InnerModel/Guessing/Global.lean), [LocalSentence](../InfinitaryCombinatorics/InnerModel/Guessing/LocalSentence.lean), [WeakSentence](../InfinitaryCombinatorics/InnerModel/Guessing/WeakSentence.lean), [LadderSentence](../InfinitaryCombinatorics/InnerModel/Guessing/LadderSentence.lean) |
| 读回 / Full graph | [NativePr](../InfinitaryCombinatorics/InnerModel/Guessing/NativePr.lean), [NativeSystems](../InfinitaryCombinatorics/InnerModel/Guessing/NativeSystems.lean) | [NativeGlobal](../InfinitaryCombinatorics/InnerModel/Guessing/NativeGlobal.lean), [NativeLocal](../InfinitaryCombinatorics/InnerModel/Guessing/NativeLocal.lean), [NativeLadderSentence](../InfinitaryCombinatorics/InnerModel/Guessing/NativeLadderSentence.lean) |
| ccc | [Basic](../InfinitaryCombinatorics/InnerModel/Guessing/CCC/Basic.lean), [Sequence](../InfinitaryCombinatorics/InnerModel/Guessing/CCC/Sequence.lean) | [InclusionSentence](../InfinitaryCombinatorics/InnerModel/Guessing/CCC/InclusionSentence.lean), [Sentence](../InfinitaryCombinatorics/InnerModel/Guessing/CCC/Sentence.lean), [Native](../InfinitaryCombinatorics/InnerModel/Guessing/CCC/Native.lean) |

## 假设和量词

- 在 `noMeasurableTheory` 下，[后继定理](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/Successor.lean)对每个 χ > ℵ₁ 同时给出 W 和局部 Pr。χ 可以是奇异基数。[原生接口](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/NativeSuccessor.lean)给出 W、G、Pr，保留两条闭句的双向解释。

- `pr_of_meeting` 要求 ℵ₀ ≤ θ < κ < μ、cf κ > ω 和每个 θ ≤ ρ < μ 上的 `H θ ρ`。μ 可以奇异。测试集有指定序型，累积点之前就要有可用行，相邻区间中的见证表必须落在开区间内。
- `ShelahStrong.pr` 取 θ = ℵ₁。可数覆盖公式在可数共尾的奇异基数上给出 pp 等式。`shelahStrong_iff_countable_and_uncountable` 单列不可数共尾的 pp 等式。
- 在 χ ≥ ℵ₁、μ = χ⁺ 时，Pr 推出 G。H ℵ₁ χ 给出反向和 W 到 G。G 只要求无限相交，W 要求覆盖指定共尾集的每个可数无限子集，且覆盖表在目标点以下。相干列表给出 W。
- 强 AD 梯系要求驻集上的梯子共尾、序型 ω₁、两两有限交。2^ω < μ 时它推出 ¬G。μ^ω = μ 且 ω₁^ω < μ 时 ¬G 给出梯系。GCH 提供这些算术条件和 H。
- `global_derives`、`weak_with_meeting_derives` 和 `gch_ladders_derives` 都在 ZFC 中，所需前提写在句内。`above_derives` 和 `local_derives` 使用额外排除内模型可测基数的 `noMeasurableTheory`。
- ccc 保持分别处理可数覆盖和所有无限宽度的覆盖。反射 G 时用一张地模型图同时覆盖扩张中的整列可数集，保留各行索引。¬G 的保持无需 SSH。¬Pr 的保持只用地模型 χ 上的 H。原生应用在每个条件处断言对象力迫谓词，五个标准名分别指向 ω、χ、χ⁺、ω₁、cf χ。

## Hypotheses and quantifiers

- Under `noMeasurableTheory`, the [successor theorems](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/Successor.lean) give W and local Pr for every χ > ℵ₁, including singular χ. The [native interface](../InfinitaryCombinatorics/InnerModel/Lists/Hulls/NativeSuccessor.lean) gives W, G and Pr and reads both closed sentences in both directions.

- `pr_of_meeting` assumes ℵ₀ ≤ θ < κ < μ, cf κ > ω and `H θ ρ` for every θ ≤ ρ < μ. The height μ can be singular. A test set has prescribed order type. A witnessing row must be available before an accumulation point, and interval witnesses lie strictly between the endpoints.
- `ShelahStrong.pr` takes θ = ℵ₁. The countable covering formula recovers the pp equation at singulars of countable cofinality. `shelahStrong_iff_countable_and_uncountable` states the remaining pp equations separately.
- For χ ≥ ℵ₁ and μ = χ⁺, Pr gives G. The hypothesis H ℵ₁ χ gives the converse and W → G. G asks for an infinite hit. W covers every countably infinite subset of a chosen cofinal set with a row entirely below the target. Coherent lists give W.
- Strong AD ladders are cofinal of order type ω₁ at stationary many points, with pairwise finite intersections. They yield ¬G under 2^ω < μ. The converse uses μ^ω = μ and ω₁^ω < μ. GCH supplies those bounds and H.
- `global_derives`, `weak_with_meeting_derives` and `gch_ladders_derives` put their hypotheses inside the ZFC sentences. `above_derives` and `local_derives` use `noMeasurableTheory`, which also excludes an inner model with a measurable cardinal.
- The ccc proof treats countable and unrestricted infinite widths separately. Reflection of G uses one ground graph covering the entire new sequence at the same indices. Preservation of ¬G needs no SSH. Preservation of ¬Pr uses only H at χ in the ground model. Native applications conclude the internal forcing predicate at each condition, using check names for ω, χ, χ⁺, ω₁ and cf χ.

## 可数覆盖、强 AD 梯系与下界 / Countable covers, strong AD ladders and a lower bound

设 χ ≥ ℵ₁，μ = χ⁺，且 2^ω < μ。[可数覆盖公式](../InfinitaryCombinatorics/PCF/ShelahGuessingLadders.lean)给出每个不可数正则 ρ 上的 ρ^ω = max(ρ, 2^ω)。分别取 ρ = μ 和 ρ = ℵ₁，再用已有的 H ℵ₁ χ，就得到 **StrongADLadders χ ↔ ¬Pr(μ, ℵ₁)**。pp-SSH 蕴含这里用到的覆盖公式。等价本身没有断言两侧成立。

Let χ ≥ ℵ₁, μ = χ⁺ and 2^ω < μ. Under the countable covering formula, ρ^ω = max(ρ, 2^ω) for each uncountable regular ρ. Apply it at μ and ℵ₁ and use H ℵ₁ χ to obtain **StrongADLadders χ ↔ ¬Pr(μ, ℵ₁)**. The countable covering hypothesis follows from pp-SSH. The equivalence leaves existence open.

[对象推导](../InfinitaryCombinatorics/InnerModel/Guessing/CountableLadders.lean)在 ZFC 句内分别保留可数覆盖公式或全宽度包含公式。[双向读回](../InfinitaryCombinatorics/InnerModel/Guessing/NativeCountableLadders.lean)只在全图宇宙中把后者解释为 pp-SSH。若再有 **χ > ℵ₁**，则在上述连续统界下，强 AD 梯系本身就[推出存在含可测基数的内模型](../InfinitaryCombinatorics/InnerModel/Guessing/LadderBound.lean)。这一步用 Dodd–Jensen 的后继猜测结论消去覆盖假设。

The ZFC derivations put the countable and full inclusion formulas in separate antecedents. Their full-graph readings identify the latter with pp-SSH. For **χ > ℵ₁**, the same continuum bound and strong AD ladders alone imply the existence of an inner model with a measurable cardinal. This lower bound uses the Dodd–Jensen successor theorem and requires no covering assumption.

[ccc 应用](../InfinitaryCombinatorics/InnerModel/Guessing/CCC/LadderFailure.lean)中，地模型的 ¬G 直接给出强制 ¬Pr。连续统界只在地模型把强 AD 梯系转为 ¬G 时使用。对每个 ccc 偏序，[同一个表示](../InfinitaryCombinatorics/InnerModel/Guessing/CCC/Applications.lean)同时适用于所有满足假设的 χ、所有正条件和 ¬G、¬Pr 两种目标。每个条件下，五个检查名在两个结论之前一次选定。这里没有声称扩张仍满足原来的连续统界或保留了原梯系的全部性质。

In the ccc application, ground-model ¬G suffices to force ¬Pr. Only the step from strong AD ladders to ¬G uses the ground continuum bound. One presentation of each ccc preorder works simultaneously for all eligible χ, all positive conditions and both negative targets. At each condition the same five check names witness both targets. The conclusion concerns the forcing predicate for ¬G and ¬Pr. It does not require the extension to retain the ground continuum bound or the full ladder property.

## 同一组名字上的排除结论 / Joint exclusions at the checked ordinals

取 χ ≥ ℵ₁。若地模型满足可数覆盖公式且 Pr(χ⁺, ℵ₁) 失败，每个 ccc 偏序的每个条件都强迫同一个五元公式。五个名字依次表示 ω、χ、χ⁺、ω₁ 和 cf(χ)。扩张里仍有可数覆盖公式及 H(ℵ₁,χ)，而 Pr、G、W、晚列表、相干列表和弱平方都失败。χ > ℵ₁ 时还推出 cf(χ) < χ 以及存在有可测基数的内模型。强 AD 梯系只在**扩张中**满足 2^ℵ₀ < χ⁺ 时推出。

For χ ≥ ℵ₁ assume the countable cover formula and failure of Pr(χ⁺, ℵ₁) in the ground model. Every ccc condition forces a single formula at the checked ω, χ, χ⁺, ω₁ and cf(χ). The countable cover law supplies a meeting family again in the extension. This rules out new witnesses to Pr, G, W, late lists, coherent lists and weak square. For χ > ℵ₁ the formula also gives singularity and an inner model with a measurable cardinal. The sufficient bound 2^ℵ₀ < χ⁺ for strong AD ladders is tested **in the extension**.

- [Exclusions](../InfinitaryCombinatorics/InnerModel/Guessing/CCC/Exclusions.lean) → [ExclusionForce](../InfinitaryCombinatorics/InnerModel/Guessing/CCC/ExclusionForce.lean) · 原核推导 / kernel derivations `countable_exclusions_derives`, `inclusion_exclusions_derives`.
- [NativeExclusions](../InfinitaryCombinatorics/InnerModel/Guessing/CCC/NativeExclusions.lean) → [ExclusionApplications](../InfinitaryCombinatorics/InnerModel/Guessing/CCC/ExclusionApplications.lean) · `exclusions_native_iff`, `ForcesJoint.truth`, `ccc_joint_preservation`, `boolean_joint_preservation`, `random_joint_preservation`.

`ForcesJoint.truth` 要求给定包含该条件的泛滤子。这里只传递已有的局部失败。
`ForcesJoint.truth` takes a generic containing the condition. An initial failure of Pr remains a hypothesis throughout.

## Completely separable MAD families / 完全可分 MAD 族

The meeting tables below use ordinary subsets of ℕ. They do not identify the classical MAD invariant with a minimum taken modulo an arbitrary ideal. / 本节使用 ℕ 上的普通几乎不交族，保留经典 𝔞 和模一般理想下极小势的区别。

- [MeetingMasks](../InfinitaryCombinatorics/MAD/MeetingMasks.lean) turns a countable meeting set of arbitrary order type into at most 𝔟 rows of order type ω. / 把任意可数序型的猜测集转为至多 𝔟 个序型恰为 ω 的行。
- [AlephPlanks](../InfinitaryCombinatorics/MAD/AlephPlanks.lean) → [MeetingBracket](../InfinitaryCombinatorics/MAD/MeetingBracket.lean) → [ParallelRows](../InfinitaryCombinatorics/MAD/ParallelRows.lean) → [MeetingSchedule](../InfinitaryCombinatorics/MAD/MeetingSchedule.lean). At each step the block is at least as large as its prefix but smaller than the order being decomposed. This handles singular sizes and leaves an actual row below the test supremum. / 每块大小至少是它之前的初段大小，又严格小于当前分解的基数。递归包括奇异基数，安排出的行严格早于测试集上确界。
- [CompleteSSH](../InfinitaryCombinatorics/MAD/CompleteSSH.lean). Fix θ < 𝔟. If H(θ,κ) holds for every 𝔟 ≤ κ < 𝔰, each countable infinite AD seed extends to a completely separable MAD of size 𝔠. In particular SSH, or just its countable covering formula, suffices when ℵ₁ < 𝔟. No upper bound on 𝔰 is required. / 固定 θ < 𝔟。只要每个 𝔟 ≤ κ < 𝔰 都满足 H(θ,κ)，每个可数无限 AD 族都可扩张为大小 𝔠 的完全可分 MAD 族。特别地，当 ℵ₁ < 𝔟 时，SSH 或仅其可数覆盖公式就够了，无需给出 𝔰 的上界。

Under SSH, failure of such an extension forces 𝔟 = ℵ₁, 𝔞 < 𝔰, 𝔰 ≥ ℵ_(ω+1) and failure of P(𝔟,𝔰). This implication does not assert that failure is consistent. / 若在 SSH 下扩张失败，则必有 𝔟 = ℵ₁、𝔞 < 𝔰、𝔰 ≥ ℵ_(ω+1) 且 P(𝔟,𝔰) 失败。该逆否方向未断言这种失败的一致性。

## Countable spectra and stationary high points / 可数乘积的谱与高伪幂驻集

[Club thinning](../InfinitaryCombinatorics/PCF/CountablePcfClub.lean) · [Spectrum](../InfinitaryCombinatorics/PCF/CountablePcfObstruction.lean) · [Generators](../InfinitaryCombinatorics/PCF/CountablePcfGenerators.lean) · [Finite columns](../InfinitaryCombinatorics/PCF/FiniteColumnThinning.lean)

For a countable family of regular cardinals above ℵ₁, an uncountable part
of its PCF spectrum at or below κ forces a singular L ≤ κ of cofinality ℵ₁
with stationarily many singular μ < L of cofinality ω satisfying pp(μ) > L.
Stationarity is taken on the initial ordinal of L. `QuietThrough κ` excludes
these stationary sets. SSH at countable cofinality below κ suffices, as does
countability of each exceptional set. Neither an exponent bound on the factors
nor a bound by the first fixed point is required.

对任意可数个大于 ℵ₁ 的正则基数，若其 PCF 谱中不超过 κ 的部分不可数，
则在某个共尾数为 ℵ₁ 的奇异基数 L ≤ κ 处，满足 cf(μ) = ω 且 pp(μ) > L
的奇异基数 μ < L 在 L 的初始序数中成驻集。`QuietThrough κ` 排除这些驻集。
只需在 κ 以下的可数共尾数奇异基数处假设 SSH，或要求各例外集可数。
不需要指数下界或首个不动点限制。

Under this local assumption `QuietThrough.countable_generators` gives an
inclusion-cofinal countable family in the cut ideal at κ⁺. For a finite
number of columns with regular entries in (ℵ₁, κ], `QuietThrough.finite_columns`
retains uncountably many rows on which every countably supported cofinality
is at most κ. `QuietThrough.countable_rows` extracts one countably infinite
rectangle with this bound on its entire spectrum.

在该局部假设下，κ⁺ 处的截断理想有可数个按包含关系共尾的生成集。
对每项为 (ℵ₁, κ] 内正则基数的有限多列，能同时保留不可数多行，
使任意可数支撑上的可能共尾数都不超过 κ。再取可数无限多行，
就得到整个谱都受此界控制的子矩阵。

## From a club to countable meeting tables / 从闭无界集到可数命中表

[Cut reading](../InfinitaryCombinatorics/PCF/SimultaneousCountableCuts.lean) →
[Refinement](../InfinitaryCombinatorics/PCF/CellRefinement.lean) →
[Layers](../InfinitaryCombinatorics/PCF/MeetingLayers.lean) →
[Meeting](../InfinitaryCombinatorics/PCF/MeetingThrough.lean) →
[MAD extensions](../InfinitaryCombinatorics/MAD/StationarySSH.lean)

For ℵ₁ ≤ κ, `QuietThrough.meeting_tables` fixes at most κ countably infinite
tables on any set of size at most κ. Every uncountable subset meets some
table infinitely. The proof first selects candidates for each possible
domain. At each step of the descent it reads one common cut on at most ℵ₁
requested domains, using finite unions of agreement sets on each countable
support. The layers are chosen before the points are known.
`stationary_high_of_not_meeting` gives a stationary obstruction to
H(ℵ₁, ρ) at some L ≤ ρ. No uncountable set has to be contained in a table.

给定 ℵ₁ ≤ κ 且满足上述局部非驻集条件，对任意大小不超过 κ 的底集，
可预选至多 κ 张可数无限表，使每个不可数子集与某张表有无穷交。
构造先为每个可能的子域选出候选函数，再对实际需要的至多 ℵ₁ 个子域同步取界，
在每个可数支撑上用有限个一致集恢复信息。所有层均在目标点给出之前选定。
若 H(ℵ₁, ρ) 失败，则某个 L ≤ ρ 处有上述高伪幂驻集。

With ℵ₁ < 𝔟, local nonstationarity just for L < 𝔰 suffices to extend every
countably infinite almost disjoint family on ω to a completely separable
MAD family of size 𝔠. The proof goes through the existing meeting schedule.
The case 𝔟 = ℵ₁ remains outside this implication.

在 ℵ₁ < 𝔟 下，只检查 L < 𝔰 的局部非驻集条件，即可沿用既有命中表调度，
把任意可数无限几乎不交族扩张为大小为 𝔠 的完全可分 MAD 族。
此推论保留严格不等式，未覆盖 𝔟 = ℵ₁。

### Early meeting tables at regular limits / 正则极限处的提前命中表

[EarlyCutReading](../InfinitaryCombinatorics/PCF/EarlyCutReading.lean) → [TimedLabels](../InfinitaryCombinatorics/PCF/TimedLabels.lean), [TimedRefinement](../InfinitaryCombinatorics/PCF/TimedRefinement.lean) → [TimedChains](../InfinitaryCombinatorics/PCF/TimedChains.lean) → [TimedGuessing](../InfinitaryCombinatorics/PCF/TimedGuessing.lean).

Let ν > ℵ₁ be a regular limit cardinal. Assume that for each singular L < ν of cofinality ℵ₁ the singulars of countable cofinality below L with pp above L form a nonstationary set in L. Fix a table E with at most ℵ₁ candidates per entry. There is one list D of countably infinite sets and a club C. If γ ∈ C admits a cofinal map of length ζ < γ whose every countable restriction is covered pointwise by some E-row before γ, every uncountable subset of γ meets some Dᵢ infinitely with i < γ. The approximating row may depend on the restriction. / 设 ν > ℵ₁ 为正则极限基数。对每个共尾数为 ℵ₁ 的奇异 L < ν，假定 L 以下共尾数为 ω 且 pp 超过 L 的奇异基数集在 L 中非驻。给定每格至多 ℵ₁ 个候选的表 E，可统一取可数无限集列 D 和 club C。若 γ ∈ C 有长度 ζ < γ 的共尾映射，且它在每个可数位置集上的值可由 γ 之前的某行 E 逐点覆盖，则 γ 的每个不可数子集都与某个 i < γ 的 Dᵢ 有无限交。不同的可数限制可用不同行。

[TimedPrefixes](../InfinitaryCombinatorics/PCF/TimedPrefixes.lean) → [TimedLevels](../InfinitaryCombinatorics/PCF/TimedLevels.lean) → [TimedApproachability](../InfinitaryCombinatorics/PCF/TimedApproachability.lean) → [TimedGraphs](../InfinitaryCombinatorics/PCF/TimedGraphs.lean).

For cofinal tests of order type ω₁, approachability on that cofinality class, suitably short coherent rows or locally small families of prefix graphs supply the approximation. Failure under the same PCF hypothesis forces stationary failure for each fixed scheme. The stationary set can depend on the scheme. At χ⁺ the definition of `TimedG` agrees with `ShelahGuessing.G χ`. The regular-limit proof does not apply to successors. / 对序型 ω₁ 的共尾检验，可由该共尾类上的可逼近性、足够短的相干行或局部小的前缀图族提供近似。同一 PCF 假设下，若局部猜测失败，每个固定的方案都在驻集上失效，驻集可以依赖方案。在 χ⁺ 上 `TimedG` 就是 `ShelahGuessing.G χ`，此处正则极限的证明不适用于后继基数。

### Inclusion-cofinal tables and double successors / 包含共尾表与二次后继

[TimedCovering](../InfinitaryCombinatorics/PCF/TimedCovering.lean) → [TimedCofObstruction](../InfinitaryCombinatorics/PCF/TimedCofObstruction.lean) → [TimedSSH](../InfinitaryCombinatorics/PCF/TimedSSH.lean) → [TimedDoubleSuccessors](../InfinitaryCombinatorics/PCF/TimedDoubleSuccessors.lean).

For regular ν > ℵ₁, `EarlyCofinalTables ν` asks for a single sequence of countably infinite sets. At every cut γ of uncountable cofinality on a club, every countable subset of γ must be contained in a table with index and elements below γ. This is equivalent to cof([ρ]^{ℵ₀}, ⊆) < ν for every singular ρ < ν of countable cofinality. For ν ≤ ℵ_{ω₁} the test is equivalently pp(ρ) < ν at the same bases. / 对正则 ν > ℵ₁，`EarlyCofinalTables ν` 要求一列可数无限集。在某条 club 上，每个不可数共尾的切点 γ 之下，每个可数子集都被编号与元素均早于 γ 的一项包含。这等价于每个共尾数为 ω 的奇异 ρ < ν 都满足 cof([ρ]^{ℵ₀}, ⊆) < ν。在 ν ≤ ℵ_{ω₁} 的范围，还等价于这些 ρ 都满足 pp(ρ) < ν。

Testing these tables at ρ⁺⁺ for singular ρ of cofinality ω recovers the entire countable covering formula. The full Strong Hypothesis additionally requires the pseudopower equation at the remaining singulars. The formula yields tables at uncountable regular limits and, for χ > ℵ₀, at χ⁺ exactly when cf(χ) > ω. The obstruction at cf(χ) = ω concerns inclusion, leaving ordinary infinite hits separate. The example applies the double-successor test to completely separable MAD extensions under ℵ₁ < 𝔟. / 只检验共尾数为 ω 的奇异 ρ 的二次后继，就能恢复整个可数覆盖公式。完整 SSH 的刻画另列其他奇异基数处的伪幂等式。由该公式可在不可数正则极限处得到提前表，对 χ > ℵ₀ 则在 χ⁺ 处恰当 cf(χ) > ω 时成立。cf(χ) = ω 时的障碍针对包含关系，仍可另行研究无限交。示例在 ℵ₁ < 𝔟 下把二次后继检验接入完全可分 MAD 扩张。

### Local guessing and almost disjoint extensions / 局部猜测与几乎不交扩张

[SingularSlices](../InfinitaryCombinatorics/PCF/SingularSlices.lean) → [SingularWeakCover](../InfinitaryCombinatorics/PCF/SingularWeakCover.lean) → [SingularApproximation](../InfinitaryCombinatorics/PCF/SingularApproximation.lean). [WeakApproachability](../InfinitaryCombinatorics/PCF/WeakApproachability.lean) → [LadderApproachability](../InfinitaryCombinatorics/PCF/LadderApproachability.lean) → [SingularLadderFailures](../InfinitaryCombinatorics/PCF/SingularLadderFailures.lean).

At χ⁺ with χ singular of countable cofinality, cover countable subsets of one cofinal subset of each approximated cut. Each row can have its own width bound below χ. With SSH, early approximation on the cofinality-ℵ₁ part of a club yields Pr(χ⁺, ℵ₁). Under the countable covering formula and 𝔠 < χ⁺, failure of Pr gives one stationary support of pairwise almost disjoint ladders. On that support the approachability ideal coincides with the nonstationary ideal. Every sequence of schemes with narrow slices has nonstationary diagonal success there. / χ 为可数共尾奇异基数时，在 χ⁺ 上对每个可提前近似的切点，覆盖其某个共尾子集中的全部可数子集。不同近似行可各自有低于 χ 的宽度界。SSH 加上一条 club 中共尾数为 ℵ₁ 的点均可提前近似，推出 Pr(χ⁺, ℵ₁)。若满足可数覆盖公式且 𝔠 < χ⁺，Pr 的失败给出同一驻集上的两两几乎不交梯子。该驻集上的可逼近理想与非驻理想相同。任意一列可分成窄片的近似方案在这里的对角成功集均非驻。

[MeetingObstruction](../InfinitaryCombinatorics/PCF/MeetingObstruction.lean) → [CompleteLocalCovers](../InfinitaryCombinatorics/MAD/CompleteLocalCovers.lean).

For ℵ₁ < 𝔟 it suffices to bound cof([ρ]^{ℵ₀}, ⊆) by max(𝔟, ℵ_{ω₁}, ρ⁺) at singulars of countable cofinality with ρ⁺ < 𝔰. Every countably infinite AD seed then extends to a completely separable MAD of size 𝔠. A failed extension supplies one common failed meeting instance with both a stationary high-pp witness and a first covering obstruction. / 当 ℵ₁ < 𝔟，只需在共尾数为 ω 且 ρ⁺ < 𝔰 的奇异 ρ 处要求 cof([ρ]^{ℵ₀}, ⊆) ≤ max(𝔟, ℵ_{ω₁}, ρ⁺)，即可把任意可数无限 AD 种子扩张为大小 𝔠 的完全可分 MAD。若扩张失败，则同一个命中失败实例兼有驻集高伪幂见证和首个覆盖障碍。

### The successor of the first singular cardinal / 首个奇异基数的后继

[ParallelSegments](../InfinitaryCombinatorics/MAD/ParallelSegments.lean) → [TimedPlate](../InfinitaryCombinatorics/MAD/TimedPlate.lean) → [GapPlate](../InfinitaryCombinatorics/MAD/GapPlate.lean) → [FirstLimitPlate](../InfinitaryCombinatorics/MAD/FirstLimitPlate.lean)

For 𝔰 ≤ ℵ_{ω+1}, every countably infinite ordinary AD family extends to a completely separable MAD family of size 𝔠 provided G(ℵ_ω) holds in the single case 𝔞 < 𝔰, 𝔟 = ℵ₁, 𝔰 = ℵ_{ω+1}. At 𝔟 = ℵ₁ and 𝔰 = ℵ_{ω+1}, HasP is equivalent to G(ℵ_ω) and to Pr(𝔰,ℵ₁). The equivalence concerns the guessing principles. The MAD conclusion uses the forward construction. / 当 𝔰 ≤ ℵ_{ω+1}，每个可数无限普通 AD 族都能扩张成大小为 𝔠 的完全可分 MAD 族，只在 𝔞 < 𝔰、𝔟 = ℵ₁、𝔰 = ℵ_{ω+1} 同时成立时要求 G(ℵ_ω)。在后两个等式下，HasP、G(ℵ_ω) 和 Pr(𝔰,ℵ₁) 等价。等价仅针对猜测原则，MAD 的结论由正向构造得到。

Weak square at ℵ_ω, coherent lists, W and the stated approachability condition each suffice. Even the choice of a narrow approximation scheme can vary below each cut on a club. Failure gives a stationary set of cuts of cofinality ℵ₁ escaping all earlier schemes, for each sequence of schemes. / ℵ_ω 上的弱平方、相干列、W 或文中的可逼近性条件分别足够。还可在一条闭无界集上逐截点选取编号更早的窄近似方案。若扩张失败，则对每列方案，驻集多个共尾数为 ℵ₁ 的截点同时逃出其前全部方案。

### Local guesses below the splitting number / 分裂数之下的局部猜测

[LowerPlate](../InfinitaryCombinatorics/MAD/LowerPlate.lean) → [PlateAssembly](../InfinitaryCombinatorics/MAD/PlateAssembly.lean) → [PlateIntervals](../InfinitaryCombinatorics/MAD/PlateIntervals.lean) → [PlateCuts](../InfinitaryCombinatorics/MAD/PlateCuts.lean) → [PlateLevels](../InfinitaryCombinatorics/MAD/PlateLevels.lean) → [SingularPlate](../InfinitaryCombinatorics/MAD/SingularPlate.lean) → [CompleteSingularGuesses](../InfinitaryCombinatorics/MAD/CompleteSingularGuesses.lean)

Assume 𝔟 = ℵ₁ < 𝔰 and the countable cover formula. Then HasP is equivalent to G(χ) for every countable-cofinality singular χ < 𝔰. Under SSH one may use Pr(χ⁺,ℵ₁) at the same cardinals. For 𝔰 < ℵ_{ω₁} the Pr characterization requires no covering assumption. The proof constructs schedules on arbitrary initial orders and fills gaps along the way. / 设 𝔟 = ℵ₁ < 𝔰 且可数覆盖数公式成立。则 HasP 等价于每个小于 𝔰 的可数共尾奇异基数 χ 都满足 G(χ)。在 SSH 下也可用相同各点的 Pr(χ⁺,ℵ₁)。若 𝔰 < ℵ_{ω₁}，Pr 刻画无需覆盖数假设。证明在任意初始序型上安排各行，并逐段填补间隙。

In either range, a countably infinite AD seed extends to a completely separable MAD family of size 𝔠 if these G guesses hold whenever 𝔞 < 𝔰 and 𝔟 = ℵ₁. Failure yields a least bad χ as above. There Pr, G, W, coherent lists and weak square all fail, with a stationary diagonal obstruction to approachability. The narrow-slice obstruction is stated separately under the countable cover formula. / 在任一范围内，若 𝔞 < 𝔰 且 𝔟 = ℵ₁ 时有这些 G 猜测，则每个可数无限 AD 种子都能扩张到大小 𝔠 的完全可分 MAD 族。失败时有首个坏点 χ，其上 Pr、G、W、相干列和弱平方全都失效，并有针对可逼近性的对角驻集障碍。窄切片的障碍另用可数覆盖数公式。

### Where meeting can first fail / 首次相遇失败的位置

[GuessingMeeting](../InfinitaryCombinatorics/PCF/GuessingMeeting.lean) → [MeetingCofinality](../InfinitaryCombinatorics/PCF/MeetingCofinality.lean) → [CriticalPlate](../InfinitaryCombinatorics/MAD/CriticalPlate.lean) → [CompleteCriticalGuesses](../InfinitaryCombinatorics/MAD/CompleteCriticalGuesses.lean) → [CriticalObstruction](../InfinitaryCombinatorics/MAD/CriticalObstruction.lean)

For χ ≥ ℵ₁ the test G(χ) already implies H(ℵ₁,χ), hence is equivalent to Pr(χ⁺,ℵ₁). Distinct copies of χ labels are placed cofinally, and the tables below a single closed guessing point suffice for every uncountable test. The first failure of H can occur only at a singular χ of cofinality ℵ₁ with a smaller singular ρ of countable cofinality satisfying cof([ρ]^ω,⊆) > χ. Call this last inequality a lower covering gap at χ. / 对 χ ≥ ℵ₁，G(χ) 本身已推出 H(ℵ₁,χ)，因而等价于 Pr(χ⁺,ℵ₁)。把 χ 个标签的不同副本共尾放置，一个满足闭包条件的猜测点以下的表就足以处理全部不可数测试。H 首次失败只能在共尾数为 ℵ₁ 的奇异 χ 处，且须有更小的可数共尾奇异基数 ρ 满足 cof([ρ]^ω,⊆) > χ。下文称此为 χ 下方的覆盖数跳跃。

Suppose 𝔟 = ℵ₁ < 𝔰 < ℵ_{ω₂}. HasP is equivalent to G at smaller singulars of countable cofinality and at smaller singulars of cofinality ℵ₁ with a lower covering gap, plus H at 𝔰 itself only if its cofinality is ℵ₁ and it has such a gap. For 𝔟 > ℵ₁ only ordinary H at the smaller exceptional heights is needed for a completely separable extension of a countably infinite AD seed, with no upper bound on 𝔰. Failure of H and failure of G with H available have separate obstruction statements. / 设 𝔟 = ℵ₁ < 𝔰 < ℵ_{ω₂}。HasP 等价于对较小的可数共尾奇异点及下方有跳跃的 ℵ₁ 共尾奇异点检验 G，并且仅当 𝔰 共尾为 ℵ₁ 且下方有跳跃时再检验顶端 H。若 𝔟 > ℵ₁，可数无限几乎不交种子的完全可分扩张只需在较小的异常高度检验普通 H，𝔰 无上界要求。H 失败与 H 成立时 G 失败的障碍分别陈述。
