# Jensen 凝聚与 L 中的钻石原理

独立项目固定 [YesMetaZFC 269c978](https://github.com/EgoFakeFantasy/YesMetaZFC/tree/269c978a279e123ff328a7a5b0c684a798335567) 和 Lean 4.33.1。主库与论文项目沿用 4.30.0。两个构建分开执行。

## 结果

[源文件](Jensen.lean) 中 `diamondSentence` 是纯隶属语言的闭句。量词要求存在模型内部的 ω、其 Hartogs 数 κ、P(κ) 和一个定义域为 κ 的集合函数 D。每个 D(δ) 都是 δ 的子集。对于任意 x ⊆ κ 和任意 club c ⊆ κ，存在 δ ∈ c 使 D(δ) = x ∩ δ。`ClubIn` 用严格无界和在非零极限点闭合表述。公式与语义对应由 `diamond_sat` 和 `diamondSeq_sat` 证明。

| 声明 | 结论 |
|---|---|
| `diamond_sequence` | 在满足 ZFC 且每个集合均可构造的模型中，对给定内部 ω、ω₁ 和幂集构造钻石序列 |
| `diamond_in_L` | 任意 ZF 结构的 Jensen 内模型满足上述闭句 |
| `diamond_derives` | `Derives ZFL diamondSentence`，其中 ZFL 为 ZF 加 V=L |
| `diamond_in_L_derives` | `Derives ZF diamondInL`，其中 `diamondInL` 由上游的 `l_rel_m` 对完整闭句相对化得到 |

两条推导使用原库 [ProjectCompleteness](https://github.com/EgoFakeFantasy/YesMetaZFC/blob/269c978a279e123ff328a7a5b0c684a798335567/YesMetaZFC/SetTheory/InnerModel/FiniteTruth/Foundation/ProjectCompleteness.lean) 将任意结构上的结论送回 Hilbert 推导核。模型证明对任意 universe 成立，调用完备性时实例化在 0。相对化使用 `l_rel_sat_l`，其中原子部分由传递性保证。没有引入外部标准自然数、真实良基性或可传递模型假设。

## 阅读顺序

1. `pair_capture_in_L` 是双参数小层界。后面的证明直接使用原 Σ₁ 壳和凝聚图，保留壳、初段与坍塌的对应。
2. `hull_delta`、`hull_pick` 用同一矩阵再查询一次，将壳内见证作为参数带回传递的环境层。`hull_downward` 用 α 到 ω 的内部单射和逆像唯一性证明 X ∩ ω₁ 向下封闭。种子包含内部 ω 的每个元素。
3. `capture_hull` 构造 δ = X ∩ ω₁。坍塌图固定 δ 的成员，把 ω₁ 映到 δ，并把目标集映到实际初段。由 `collapse_injections`，坍塌后的 J 层里没有从 δ 到 ω 的单射。该条件只依赖 δ 和层本身。
4. `countable_level` 反向使用凝聚，固定 δ 和 ω，把一个计数见证带到可数 J 层。由层的单调性，这一层包含该阶段的全部候选。`numberings` 用内部选择同时编号。
5. `bad_family` 在模型中统一选取假想反例，`code_targets` 用 κ × ω 到 κ 的单射把所有目标编成一个子集。壳包含编码映射和反例族。每个内部 n 对应的反例 club 都在壳中，故 δ 落在每个这样的 club 上。坍塌后得到的候选编号给出矛盾，`good_column` 从而得到单列。最后分离和统一选择构造 D。

## 验收

本目录运行 `./verify.ps1`，或使用已构建的固定版本运行 `./verify.ps1 -YesMetaPath <上游目录>`。本次采用第二种方式。[记录](verification.json) 给出实际源码和核验报告。

[Audit.lean](Audit.lean) 检查 31 条定理，包括两条对象推导。上游的八个固定公理闭合性计算在原依赖图中仍有原生计算常量。审计对每个精确命题另用 Eq.refl 构造独立证明并由内核核验，未改写上游证明项。新增未列明的依赖会中断验收。
