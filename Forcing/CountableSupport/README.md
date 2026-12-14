# Countable-support iterations · 可数支撑迭代

[CountableSupport.lean](CountableSupport.lean) works in an arbitrary model of ZFC with the [YesMetaZFC internal forcing API](https://github.com/lanxinge/YesMetaZFC/tree/7b7a99ed15fc877936e71d97396066f94c7c4fea/YesMetaZFC/Model/Forcing/Iteration).
The model may have nonstandard natural numbers. The iteration, cofinalities, names and countable covers all use its own sets.

[入口模块](CountableSupport.lean) 在任意 ZFC 模型中直接使用 YesMetaZFC 的内部力迫。允许模型具有非标准自然数。迭代、共尾数、名称及可数覆盖均在对应模型内部解释。

## Using the theorems · 使用方法

* [NamedStep](NamedStep.lean) takes a formula for the names of a factor's carrier, order and top. Prove existence, uniqueness of the three codes, and the forced preorder, top and properness assertions. The theorem `rules` constructs the two rule proofs required by YesMetaZFC. It uses `row_system_successor_l` for the actual two-step order.
* [NamedStep](NamedStep.lean) 接收定义因子条件集、序和顶元名称的公式。调用者证明三个名称编码存在唯一，并证明前阶段强制它们满足前序、顶元和 proper 性。定理 `rules` 调用 `row_system_successor_l` 构造实际两步偏序，给出上游需要的两项规则证明。
* `iterate` invokes `row_iteration_proper_exists_l` at length γ+1, so the system includes the forcing at γ. For cf(γ) > ω, `read_reals` applies to every generic at γ. Only `extension`, which also constructs a generic, requests an external enumeration of the ground.
* `iterate` 使用上游 `row_iteration_proper_exists_l`，取长度 γ+1 以包含第 γ 阶段。若 cf(γ) > ω，`read_reals` 适用于第 γ 阶段任意泛型。只有实际构造泛型的 `extension` 需要地模型的外部枚举。

## Reading a real · 实数读取

For each real X in the final extension, there is a strict prefix and a name over it whose value in the final quotient is exactly X. The name and cut may depend on the generic. The argument requires neither CH nor regularity of γ.

对终扩张中的每个实数 X，存在严格早于 γ 的阶段和该阶段的名称，使它在终扩张名称商中的值恰为 X。阶段和名称都允许依赖泛型。证明无须 CH 或 γ 的正则性。

1. [RealTrace](RealTrace.lean) forms the ground decision relation. Internal choice in the extension selects one positive condition per member of X. 在地模型中组成决定关系，在扩张内为 X 的每个成员选取一个肯定其隶属的泛型条件。
2. [SupportBound](SupportBound.lean) uses `row_countable_coords_l` to bound the union of supports of an old countable cover. The inclusion is a regular embedding and the restricted filter is generic. 对旧可数覆盖使用上游的可数支撑并定理，得到共同的严格界。阶段包含是正则嵌入，泛型限制仍为泛型。
3. [Reading](Reading.lean) obtains the cover from `row_iteration_preserves_l`. It constructs a prefix name from the old decision relation, then proves equality by the atomic truth lemma in both directions. 由上游保持定理取得旧可数覆盖，在前段构造名称，用原子真值定理双向证明其解释准确。

[CohenCheck](CohenCheck.lean) instantiates the construction on the upstream Cohen names. The [native Miller and Mathias successors](../../docs/InvariantForcing.md) use Boolean completions. Each still needs an internal factor formula and a proof of `ProperFactor` before these theorems apply to its model.

[CohenCheck](CohenCheck.lean) 以已有的 Cohen 名称实例化整条构造。原生 Miller、Mathias 后继步使用布尔完备化，分别还需给出内部因子公式和 `ProperFactor` 证明才能得到相应模型。

## Verification · 验证

Run `bash verify.sh` here. Set `YESMETA_ROOT` to an existing checkout at the pinned revision to reuse its compiled modules. CI shares the checkout and cache with the Suslin project. [Audit](Audit.lean) checks the transitive axiom dependencies of local declarations.

在本目录执行 `bash verify.sh`。可将 `YESMETA_ROOT` 指向固定版本的已有检出目录，复用编译产物。CI 与 Suslin 子项目共用上游及缓存。[公理审计](Audit.lean) 检查本地声明的传递公理依赖。
