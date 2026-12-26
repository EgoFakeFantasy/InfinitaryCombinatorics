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
