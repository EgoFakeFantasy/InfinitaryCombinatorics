# 固定指标集的 PCF

上游仓库 [EgoFakeFantasy/PCFAlephOmega4](https://github.com/EgoFakeFantasy/PCFAlephOmega4/tree/1425aaf31aa9168ccbde6a41bcf5a7d2302f4b1b) 是这组基础模块的来源，原许可见 [Apache 2.0](PCF-LICENSE)。

| 本库模块 | 来源与改动 |
|---|---|
| `PCF.IdealProduct`、`PCF.TcfScale` | 对应原仓库同名模块。保留 `PcfProject` 声明，调整文件头、依赖路径和行尾。 |
| `PCF.Stationary`、`PCF.StationaryIdeal` | 提取固定底集上的驻集、非驻理想、正规函数、对角交及压低论证。省略在全体序数的区间上工作的专用应用。 |
| `PCF.Indexed`、`PCF.Bounds`、`PCF.Threshold` | 本库的同层表示、尺度极小性、主超滤子、谱及上下界。 |

## 表示与使用

令 `I : Type u`，用 `a : I → Cardinal.{u}` 给每个坐标标记一个基数。取值于该基数的初始序数的同层表示 `(a i).ord.ToType`。`PCF.Section a`、`PCF.Point κ` 和 `SetIdeal I` 都在 `Type u` 中。基数参数本身仍使用 mathlib 的 `Cardinal.{u}`。判断成员时写 `PCF.Possible a κ`，无需将全体基数的子类型作为指标。模型数据可以重复标记同一个基数。

```lean
import InfinitaryCombinatorics.PCF
open InfinitaryCombinatorics
universe u

example {I : Type u} [Finite I] (a : I → Cardinal.{u})
    (h : ∀ i, (a i).IsRegular) (κ : Cardinal.{u}) :
    PCF.Possible a κ ↔ ∃ i, a i = κ :=
  PCF.finite_possible_iff a h κ
```

- `PCF.tcf_of_scale` 从正则长度的尺度构造极小性证明。把任意共尾族的每个成员送到覆盖它的尺度位置。这些位置必共尾，故其大小至少是该正则基数。
- `PCF.principal_tcf` 在选定坐标变化，其他坐标固定。有限指标上，超滤子从有限覆盖选出单点，所以谱恰为值域，空指标时谱为空。
- `PCF.section_bound` 对小于每个正则坐标的族逐点严格控制。`Possible.lower` 给出某个坐标不超过谱值，`Possible.upper` 给出谱值不超过截面全体的基数。
- `PCF.constant_tcf` 对任意适当理想证明常值积的真共尾度，其中指标集大小严格小于常值正则基数。`constant_possible_iff` 另需非空指标。
- `PcfProject.Scale` 的严格关系是最终预序的非对称部分。`PointwiseStrictScale` 使用几乎处处逐点严格的不等式，迁移到更大理想时应选后者。

## 阈值理想

`belowIdeal a κ` 的小集是满足如下条件的指标子集 B。对每个集中在 B 上的超滤子，约化积都有大小严格低于 κ 的共尾族。这个定义直接量化共尾族，不要求事先选出尺度。`cofBelow_iff` 在给定真共尾度 μ 时将条件化为 μ < κ。

`below_mono` 给出理想随阈值增大而扩大。`threshold_proper` 由一个不小于阈值的谱元素推出适当性。有限正则坐标上的 `finite_threshold` 逐点刻画小集，`finite_generator` 证明标签等于 κ 的纤维在模掉旧理想后生成下一层。

## 一般 progressive 乘积

设每个 a(i) 都正则，且 |I| < a(i)。下表不要求幂集间隙、标签单射或 I 无限。最大谱值的结论要求 I 非空。记 J<θ 为 `belowIdeal a θ`，J≤θ 为 `belowIdeal a (Order.succ θ)`。

| 入口 | 结论 |
|---|---|
| [progressive_directed](../InfinitaryCombinatorics/PCF/Progressive.lean) | 对任意阈值 θ，大小小于 θ 的截面族在模 J<θ 的逐点严格序下有上界。 |
| [progressive_fundamental](../InfinitaryCombinatorics/PCF/LocalScale.lean) | 若 μ 是最大谱值，则模 J<μ 的真共尾数为 μ。定理同时给出 μ 的存在性。 |
| [pointwise_cof](../InfinitaryCombinatorics/PCF/PointwiseCover.lean) | 全乘积在逐点序下的普通共尾数等于最大谱值。`pointwise_maximum` 把这个共尾数直接代入谱和尺度。 |
| [progressive_generator](../InfinitaryCombinatorics/PCF/ProgressiveGenerators.lean) | 对 θ ∈ pcf(a)，存在 B，使每个 S 满足 S ∈ J≤θ ↔ S ∖ B ∈ J<θ。 |
| [progressive_enumeration](../InfinitaryCombinatorics/PCF/GeneratorSystem.lean) | 以 `Set I` 编码全谱，给出闭生成元和局部真共尾数。`closed_generators_for` 也接受任意同层标签族，谱外取空集。 |
| [transitive_generators](../InfinitaryCombinatorics/PCF/TransitiveGenerators.lean) | 给出原坐标的生成元 B(j)，满足 i ∈ B(j) → B(i) ⊆ B(j)。该定理与全谱闭生成元定理分别选取见证。 |

### 证明路线

1. [Sh:580 第 8 节](https://shelah.logic.at/files/198873/580.pdf#page=20) 的区间论证在 `interval_bound` 中实现。若 θ > |I|⁺ 且论证失败，就能造出 |I|⁺ 组逐坐标互不相交的区间。θ 的正则性给出一行同时击中这些区间，迫使 |I|⁺ 单射到 I。临界值 θ = |I|⁺ 用等值纤维的对角尺度处理。
2. `scale_supports` 把上界的例外集转成局部尺度。由超滤子紧致性，正则 θ 时 `carries_iff` 将 J≤θ 刻画为可承载局部逐点严格尺度的支集。对 J<θ 小集，局部理想不适当。只有正支集才能据此得到真共尾数。
3. [Abraham 与 Magidor 的 Cardinal Arithmetic](https://www.winterschool.eu/files/3-Cardinal_Arithmetic.pdf) 第 4.2 定理的矩阵论证给出 [universal_sequence](../InfinitaryCombinatorics/PCF/Universal.lean)。同一序列对每个给出 θ 的超滤子都共尾。再按第 2.19 引理的思路，沿固定小梯列加入逐点控制。`large_club_guess` 通过逐次向下投影得到大子集猜测。`ladder_club` 找到连续截点，`stabilizes` 把模理想递增的支集链化为实际包含的严格链，利用坐标数迫使其稳定。前三个后继标签由 `low_labels` 单独处理。
4. `OnSupport a S θ` 要求存在集中在 S 的超滤子见证 θ。`support_test` 将它等价为 S 与 θ 生成元的交在 J<θ 下为正。`finite_cover` 用 S 自身谱中的有限多个标签覆盖 S。`support_maximum` 给出每个非空支集的最大谱值及局部真共尾数。
5. [Closure](../InfinitaryCombinatorics/PCF/Closure.lean) 用 Fubini 和比较两层乘积。`possible_of_possible` 需要外指标数小于每个内因子。`pcfClosure a S` 收集标签属于支集谱的原坐标。`onSupport_closure` 保持整个支集谱，进而得到闭包幂等和生成元闭化。
6. [Characteristic](../InfinitaryCombinatorics/PCF/Characteristic.lean) 用 |I|⁺ 长的闭包链同时控制各局部尺度与共尾位置。只在链给出的截点使用最小上界的唯一性。传递性证明对所有有限路径的复合先取界，再选取高于这些界的特征截面。路径用 `List I` 编码。把两条路径连接起来就得到实际集合包含。

### 奇异基数与伪幂

[Singular](../InfinitaryCombinatorics/PCF/Singular.lean) 的 `singular_factors` 从 κ 的初始序数中选大小为 cf κ 的共尾子集，以更大的正则后继为标签。对任意奇异 κ，`singular_spectrum` 得到这样的 progressive 乘积，且其最大谱值 μ 满足 κ⁺ ≤ μ ≤ κ^(cf κ)。`Factors.tail_lower` 对每个包含有界集的适当理想给出下界。若 κ 还是强极限，`singular_strong_limit_power` 证明 κ^(cf κ) = 2^κ。

[Pseudopower](../InfinitaryCombinatorics/PCF/Pseudopower.lean) 采用 [Sh:666 定义 1.2](https://shelah.logic.at/files/94979/666.pdf#page=2) 的理想版本。对奇异 κ 和 cf κ ≤ ρ < κ，`Represented κ ρ μ` 用大小至多 ρ 的严格递增正则标签族、包含有界集的适当理想和真共尾数 μ 作见证。标签的定义域是 `Point κ` 的子集。`ppAt κ ρ` 取这些 μ 的上确界，`pseudopower κ` 令 ρ = cf κ。`represented_exists`、`ppAt_bounds` 和 `ppAt_mono` 分别给出见证、κ⁺ 到 κ^ρ 的上下界以及关于 ρ 的单调性。若 κ^(cf κ) = κ⁺，则 `pseudopower_of_sch` 得到 pp(κ) = κ⁺。

这组结果沿用主库的 Lean/mathlib 浅嵌入。它们不调用 Jensen 子项目或 L 中的平方假设。

## 完备理想与一般 PCF

沿用正则坐标与逐点的 |I| < a(i)。以下结果都允许先固定指标集 I，再改变支集和理想。

- [SigmaComplete](../InfinitaryCombinatorics/PCF/SigmaComplete.lean) 的 `local_pcf` 从任意 J-正集 S 取出 J-正子集 T，在 J 局部化到 T 后得到逐点严格尺度。此时局部理想适当，因而尺度给出真共尾数。对正则 σ，`below_completion_iff` 刻画 S 何时在阈值理想的 σ-完备化中为正。等价条件是存在集中在 S 上的适当 σ-完备理想，其尺度长度达到该阈值。
- [GammaBounds](../InfinitaryCombinatorics/PCF/GammaBounds.lean) 的 `gamma_cofinal_iff` 取正则 σ 和无限 M。存在大小至多 M 的截面族，使任意截面在任意大小至多 θ 的支集上能由少于 σ 个成员逐坐标支配，当且仅当所有集中在此类支集上的适当 σ-完备理想所给出的正则真共尾数都至多为 M。所选成员可以随截面和支集变化，各坐标也可以使用不同的成员。
- [GammaRepresentation](../InfinitaryCombinatorics/PCF/GammaRepresentation.lean) 的 `GammaRep ν θ σ τ` 表示 τ 属于 Γ(θ⁺,σ) 谱。见证使用至多 θ 个彼此不同、严格低于 ν 的正则基数，模适当 σ-完备理想趋向 ν，乘积的真共尾数为 τ。`ppGamma` 取这些 τ 的上确界。`GammaRep.cof_bounds` 从表示本身推出 σ ≤ cf ν ≤ θ。

### σ 完备谱与生成元覆盖

[CompleteSpectrum](../InfinitaryCombinatorics/PCF/CompleteSpectrum.lean) 提供 [Eisworth §1.4、§2.1](https://arxiv.org/abs/2101.12687) 使用的 σ 完备谱，沿用同一 universe 的指标与理想。

- `CompletePossible a σ τ` 用适当的 σ 完备理想见证 τ 是真共尾数。`CompleteOn a S σ τ` 要求理想集中在 S 上，等价于在 S 上计算完备谱。σ = ℵ₀ 时两者分别等价于 `Possible`、`OnSupport`，无需假设任意 σ 完备理想有 σ 完备的超滤延拓。
- `CompleteOn.compose`、`CompletePossible.compose` 允许把少于每个内层因子的多个完备谱标签合成；先取依赖和理想，再把同指标的坐标并回原积，保持 σ 完备。
- 对 progressive 族和正则 σ，`Generates.completeOn_iff` 用阈值理想的 σ 完备化检验生成元与 S 的交。`complete_cover` 仅从 S 的 σ 完备谱中选出少于 σ 个生成元覆盖 S。`completeOn_cofinal` 给出少于 σ 个标签组成的共尾族，不声称有最大值；`completeOn_bounded` 在上界的共尾度至少 σ 时将逐个严格界统一为一个更小的界。

### 严格大小界与最大谱

[GammaStrict](../InfinitaryCombinatorics/PCF/GammaStrict.lean) 对应 [Eisworth, *The Pseudopower Dichotomy*, 定义 1.4.1–1.4.2](https://arxiv.org/abs/2101.12687)。`GammaRepresentable μ θ σ τ` 明确要求 μ 奇异、τ > μ 正则、支集大小严格小于 θ、每个标签均大于支集大小，且 τ 同时是模原理想的真共尾数和整个支集的最大谱值。`tcf_iff_strict_sequence` 逐点展开文献中的两个严格比较。

- `gammaRepresentable_iff`：μ 奇异且 θ ≤ μ 时，严格表示等价于存在 ρ < θ 满足 `GammaRep μ ρ σ τ`。先删去过小标签，再用 `Generates.eventually_of_tcf` 限制到一个生成元。两次都只去掉原理想中的小集，保留 σ-完备性和同一个 τ。没有推断原支集无需缩小就有 τ 为最大谱值。
- `GammaRepresentable.mono` 与 `ppGammaStrict_mono` 对应式 (1.4.8)：大小上界放宽、完备度要求降低。极限参数用 `ppGammaStrict_eq_sSup`，后继参数用 `ppGammaStrict_succ` 对接原来的 `ppGamma`。
- `tcf_pushforward_of_small_fibres` 允许合并重复标签，要求每个纤维的大小小于相应正则基数。用它按初始序数重排可得 `gammaRepresentable_aleph0_iff` 和 `ppGammaStrict_aleph0`；取 ρ = cf μ 时，`ppGammaStrict_cof` 与 `pseudopower μ` 一致。

### Γ 表示的复合与连续性

[GammaContinuity](../InfinitaryCombinatorics/PCF/GammaContinuity.lean) 给出 [Eisworth, *The Pseudopower Dichotomy*](https://arxiv.org/abs/2101.12687) 中两条伪幂运算规则。这里 θ 正则、θ ≤ μ；σ 只需满足相应的完备度条件。

- `sumIdeal_complete`、`tcf_sumIdeal`：外指标 i 上每个内积域 T i 可以不同。对不交并上的理想，外层和各内层的 σ-完备性传到总积；各内积的真共尾数作为外层因子时，外积和总积的真共尾数相同。不要求理想是超滤的对偶。
- `GammaRepresentable.of_product` 先删小坐标再合并重复标签。`GammaRepresentable.compose` 因而允许各个内表示的支集重叠、大小在 θ 以下无预定共同界。θ 正则用于保证不交并仍有大小 < θ。
- `GammaRepresentable.closed`（式 1.4.10）：同一 μ 处的 Γ(θ,σ) 可表基数集对大小 < θ 的 σ-完备 pcf 运算封闭。`GammaRepresentable.continuous`（命题 1.4.4）：若 σ ≤ cf μ < θ、正则 τ > μ 在无界多个 ν < μ 处可表，则它在 μ 处可表。使用命题正文的共尾数条件，不采用式 (1.4.13) 中自相矛盾的连写。连续性通过取标签有界理想和常值外积得到，不依赖无洞定理。

### Γ 表示的无空隙与逆单调性

[GammaNoHoles](../InfinitaryCombinatorics/PCF/GammaNoHoles.lean) 对应 [Eisworth, *The Pseudopower Dichotomy*, §1.4](https://arxiv.org/abs/2101.12687)，包括 (1.4.9) 和命题 1.4.3。这里使用严格大小界 < θ 和 σ 完备理想。

- `GammaRepresentable.no_holes`：若 τ 可表示，则 (μ, τ] 内每个正则基数都可表示，保留相同的 θ、σ。先从真共尾数得到严格有向性，作阶梯插值，再规整到单射坐标和最大谱。不要求 2^|I| < τ。`GammaRep.no_holes` 与 `Represented.no_holes` 给出原先非严格大小界的版本。
- `GammaRepresentable.succ`：当 μ 奇异且 σ ≤ cf μ < θ 时，μ⁺ 总可表示。结合 `gammaRepresentable_nonempty_iff` 与 `ppGammaStrict_lower` 得到非空的精确范围和下界。`GammaRepresentable.of_lt_pp` 要求严格小于上确界；对后继目标 ν⁺，`gammaRepresentable_succ_target_iff` 精确刻画能否取到端点。
- `GammaRepresentable.inverse_mono`、`ppGammaStrict_inverse_mono`：η 奇异，θ 正则且 θ ≤ η < μ ≤ ppΓ(θ,σ)(η) 时，μ 处整个表示谱包含于 η 处的谱，上确界也逆单调。

### 伪幂二分定理

[GammaDichotomy](../InfinitaryCombinatorics/PCF/GammaDichotomy.lean) 对应 [Eisworth, *The Pseudopower Dichotomy*, 定义 3.1.2、4.2.1 和引理 4.1.1](https://arxiv.org/abs/2101.12687)。

- `GammaClosedBeyond μ θ σ ξ` 要求 ξ < μ，且 (ξ,μ) 内每个满足 σ ≤ cf η < θ 的奇异基数 η 都有 ppΓ(θ,σ)(η) < μ。`EventuallyGammaClosed` 断言存在这样的 ξ。
- `pseudopower_dichotomy`：μ 奇异，θ 正则，σ ≤ cf μ < θ < μ。μ 不是最终 Γ 闭的，当且仅当 μ 是 `gammaPoints μ θ σ` 的极限。其中每个 η 都最终 Γ 闭，σ ≤ cf η < θ < η < μ，且 **整个** PPΓ(μ) 恰为 PPΓ(η) 中大于 μ 的部分，不仅是上确界相等。证明不需 σ 正则。
- `gamma_eventual_descent` 由最小缺失正则目标、无空隙和连续性给出统一的谱下降阈值；`exists_gammaClosedBeyond` 用逆单调性说明每个截点以上最早破坏闭性的基数本身是最终闭的。`ppGammaStrict_eq_of_mem_gammaPoints` 单独输出伪幂相等。

### 最终 Γ 封闭与 PCF 不可达性

[GammaInaccessibility](../InfinitaryCombinatorics/PCF/GammaInaccessibility.lean) 对照 [Eisworth, *The Pseudopower Dichotomy*, Lemma 3.1.3](https://arxiv.org/pdf/2101.12687#page=10)。这里显式写出原证明中用到的大小条件 |A| < θ，不主张可以对任意大 A 删去它。

若 μ 奇异，θ 正则，σ ≤ cf μ < θ < μ，则 `eventuallyGammaClosed_iff_inaccessible` 给出：最终 Γ(θ,σ) 封闭等价于存在界 ξ < μ，使得对 (ξ,μ) 内每个在 μ 下有界的、大小 < θ 的正则基数集 A，pcfσ(A) 中每个值都严格小于 μ。ξ ≥ θ 时，同一 ξ 上还等价于每个 ξ < η < μ 都不能表示 μ⁺（`gammaClosedBeyond_iff_excludes_succ`）；逆单调性处理 ppΓ(η) = μ 的边界，不假定上确界取到。

`GammaInaccessibleBeyond.tails` 允许有重复标签。若 σ 完备见证的真共尾数 ≥ μ，且所有标签都高于界 ξ ≥ θ，则原理想已包含所有标签有界的子集。`GammaInaccessibleBeyond.representable` 在标签全都 < μ 时给出 μ 处的严格表示。

### 乘积中的连续截面与尺度读出

[ContinuousCuts](../InfinitaryCombinatorics/PCF/ContinuousCuts.lean) 是处理两层乘积的辅助工具，背景见 [Eisworth, *The Pseudopower Dichotomy*, §2](https://arxiv.org/pdf/2101.12687#page=7)。这里的连续截面构造不是对该文黑箱定理的重新表述。

- `continuous_history` 在各坐标都是 > δ 的正则基数、δ 正则时，对任意依赖全部过去和当前截面的操作给出坐标逐一正规、并在后续步骤逐点超过该操作的 δ 长链。链的每个坐标有共尾数 δ 的严格上确界。
- `club_envelope` 先为每个截点选定一个包络，再对任意通往该截点的正规道路在闭无界集上逐点控制。`diagonal_envelope` 在 ℵ₀ < δ 且 |I| < δ 时允许按每批 < δ 个动态指定行，不要求所有行合起来仍少于 δ。
- `read_continuous_cut` 对原理想上的逐点严格尺度，在 |I| < δ < τ、δ 和尺度长 τ 都正则时给出两个固定映射。只要截面链从某步起对第一个操作的像严格低于极限，第二个映射就在原理想模下从单个尺度位置读出极限。不要求任意截点都有精确上界。

### 由梯子选取自适应比较序列

[AdaptiveLadders](../InfinitaryCombinatorics/PCF/AdaptiveLadders.lean) 的 `adaptive_envelope` 在 δ 正则、ℵ₁ < δ、|I| < δ、两侧坐标正则且严格高于 δ 时适用，另一侧的行空间 X 不受大小限制。这是为 [Eisworth, *The Pseudopower Dichotomy*, §2](https://arxiv.org/pdf/2101.12687#page=8) 的大小约化问题提供的组合工具。

先固定包络，再允许第 n 步从前 n 对截面选择 < δ 个行。每一步都能使第二个截面逐点超过第一个截面的给定秩，且选中行上的成功比较传到最终截点。两个额外的闭包条件可由整条可数序列决定。证明只对有限历史取对角交，再由 `bounded_ladder_guess` 找到落入这个闭无界集的一条梯子。不要求 δ 对可数幂封闭，也没有把一条成功序列上的结论提升到所有序列。

### 自适应投影与完备谱

`CompleteProjection.lean` 将完整比较链上的坐标覆盖转为真正的 σ-完备余终数。设 τ 由原积上一个 σ-完备理想表示，δ 是高于 ℵ₁ 和原指标数、低于两积所有正则因子的正则基数。每段有限历史可选择 <δ 行，整个行空间不必小。若每次尊重秩的运行都使每个原坐标至少一次被所选行严格超过，`complete_projection` 就给出一次运行，其访问行上的 σ-完备谱含有 ν ≥ τ。

核心是 `cut_obstruction`：沿固定投影推前原理想，并在正集上局部化，从而保留 σ-完备性。在投影谱全部偏低的假设下，读出连续截口所用的短尺度被原积的有向性压住，产生对最终截口比较的反证。若行标签来自原 pcf 且 τ 为普通最大值，`complete_projection_max` 保留最大值本身，并给出访问行的基数界。这里尚需由具体的覆盖问题提供有限历史上的选行策略；未假定所有 pcf 标签构成渐进集。

### 完备表示的缩域定理

`SizeReduction.lean` 的 `complete_size_reduction` 对应 Eisworth《The Pseudopower Dichotomy》定理 2.2.1。设由正则因子组成的渐进积以 R 为指标被任意子族覆盖，σ 正则，τ 是普通 pcf 最大值且属于全积的 σ-完备谱，但不属于任何覆盖块的 σ-完备谱。则存在至多 |R| 个互异标签，每个取自某一块的 σ-完备谱，且新积的 σ-完备谱仍含 τ，普通最大值仍是 τ。输入不要求块互斥，也不额外要求 |A|⁺ < min(A)。

证明不用假设整个 pcf(A) 渐进。若块数小于原指标数，σ-完备性给出 σ ≤ |R|，由低标签引理在原见证理想上删去首个可能碍事的后继，再用同一套生成元反复覆盖各块剩下的坐标。对某一行比较失败的余集落在该行标签以下的理想中；若某个坐标永不成功，选覆盖它的最小标签就得到矛盾。应用 `complete_projection_max` 后去掉重复标签。这个论证替代了原文所用的初等子模型步骤，并不主张已构造定理 2.1.3 的整套内部反射生成元。

### 最终闭合基数上的最小表示

`GammaReduction.lean` 将缩域定理用于 Eisworth 定理 3.2.1。当 μ 最终 Γ(θ,σ)-闭合且 σ ≤ cf μ < θ < μ，σ、θ 正则时，`EventuallyGammaClosed.spectrum_iff` 给出每个 τ 在 Γ(θ,σ) 与 Γ((cf μ)⁺,σ) 下可表示性的等价，`pp_eq` 再取上确界。这里右端用严格阈值 (cf μ)⁺，即指标至多 cf μ 个；由终段条件不能更少。证明先在闭合阈值上方取尾积，按 cf μ 个有界片覆盖并缩域，再对缩域所得的同一个理想验证全部终段条件，未将该理想等同于有界理想。

`unbounded_gammaPoints_of_pp_lt` 和 `spectrum_iff_of_small_cof_points` 分别对应推论 4.1.2、命题 4.2.2：严格的伪幂差迫使具有同一伪幂的最终闭合点无界；若二分法中共尾度不超过 cf μ 的点无界，则连续性也给出最小表示，毋需在 μ 处假设最终闭合。

### 对所有子覆盖同时缩域

`simultaneous_projection` 把投影结论加强为同一次运行上所有仍能覆盖原坐标的访问行子族都有效。`simultaneous_size_reduction` 给出 Eisworth 引理 3.2.2 所需的组合步骤：设 δ 正则且高于 ℵ₁、原指标数和块数，所有原因子大于 δ，σ 正则且不超过块数。若普通最大值 τ 属于原积的 ρ-完备谱，则可给每块一次选定 <σ 个来自块内 σ-完备谱的标签；任意子覆盖所选标签的并仍以 τ 为普通最大值，并保持原来的 ρ-完备表示。这里有意区分选行参数 σ 与最终理想的完备性 ρ。

每次比较只产生 <σ 个子任务，未解决坐标对应的标签严格下降。对标签做良基归纳，可将每一块所需的所有行限制到 <σ 个；这在 σ = ℵ₀ 时给出的是有限集，而不是可数并界。旧的单次投影和缩域 API 保持原签名。

### 可在任意充分多行上读取的表示

`GammaRows.lean` 给出 Eisworth 引理 3.2.2 的数组接口。原表示的理想完备性记作 ρ，最终闭合的参数记作 σ。先由 `GammaRepresentable.organized` 得到 cf μ 行、互异的正则标签和每行 <σ 的界。任取 cf μ 行，所选标签并集的普通 pcf 最大值不变，且仍由 ρ-完备理想表示它（`GammaRows.full_spec`）；少于 cf μ 行的所有 σ-完备余终数都低于 μ（`GammaRows.small`）。同一标签可以出现在多行；以 cf μ 的初始序数编号时，满基数子集恰为无界子集。

原文陈述写 σ ≤ cf μ，证明中抽取统一宽度时使用 σ < cf μ。`GammaRepresentable.organized_uniform` 在此严格条件下给出共同宽度 w < σ，足以用于随后定理 3.3.1；等号情形只断言逐行 <σ 的版本，不将正则性误用为等号端点的常值抽取。

### 提高表示理想的完备度

Eisworth《The Pseudopower Dichotomy》定理 3.3.1：`EventuallyGammaClosed.upgrade_iff` 在 μ 最终 Γ(θ, σ)-闭、σ ≤ ρ ≤ υ 及每个 ρ ≤ η < υ 满足 cov(η, η, σ, 2) < cf μ 时，将 Γ(θ, ρ) 表示谱化为 Γ((cf μ)⁺, υ) 表示谱。这里 ρ 是原文的 τ。证明并不要求各行等宽：若 <υ 个小集能覆盖 cf μ 行，`row_completion` 用覆盖数界同时缩减一大批行用到的集合数，直至与原 ρ-完备阈值矛盾。高真余终度由阈值理想的完备化产生，原最大元再把它钉在目标值上。

定理 4.2.3：`spectrum_iff_of_upgrade_points` 和 `pp_eq_of_upgrade_points` 在无界多个局部点 η ∈ XΓ(θ,σ)(μ) 上逐一检查 cf η < χ 及每个 σ ≤ ζ < υ 的 cov(ζ, ζ, σ, 2) < cf η。先提升局部完备度，再用连续性回到 μ。这里比较的是 **cf η**，无需擅加 cov(ζ, ζ, σ, 2) < υ。

### 表示谱的并与覆盖数分解

`GammaUnion` 给出 Eisworth《The Pseudopower Dichotomy》§§5.1、5.2、7.1 的主要公式。μ 奇异，σ ≤ υ ≤ cf μ < θ < μ，σ、υ、θ 正则。若每个 σ ≤ η < υ 都有 cov(η, η, σ, 2) < cf μ，则：

- `gamma_spectrum_choice` 在所有目标上统一选一边：要么都能改用 cf μ 个因子，要么都能把理想完备度提升到 υ。`gamma_union_iff` 是 (5.2.1) 的逐点等价；`ppGammaStrict_add` 是对应的基数和公式 (5.2.3)。
- `gamma_union_finite`、`ppGammaStrict_add_finite` 消去有限次后继区间的覆盖假设。正则 η 用真初段覆盖，σ = ℵ₀ 时即使 η 奇异也可用有限子集覆盖。
- `represented_union_iff`、`ppAt_add` 使用原来的 **≤θ** 接口，其中 cf μ ≤ θ < μ，θ 不必正则。严格参数是 θ⁺，与原文 (5.1.1)、(5.1.3) 和证明一致。
- 当 ℵ₀ < σ 时，`strictCov_add` 将相同的分解传给 cov(μ, μ, θ, σ)，`strictCov_add_succ` 给出 (7.1.5)，`strictCov_add_cof` 给出 (7.1.9)。后二者沿用 §7.1 的范围 (7.1.1)，不把公式延伸到 θ ≥ μ。

### 最小基数与伪幂有限值域

固定开下界 κ，`gammaCrossings μ κ θ σ` 由 κ < η ≤ μ 中满足 σ ≤ cf η < θ、ppΓ(θ,σ)(η) ≥ μ 的奇异 η 组成。随 θ 增大这些集合递增，故非空时最小元只有有限多种（`finite_least_crossings`）。θ ≤ κ 正则时，最小元在 κ 以上 Γ 闭，否则逆单调性会使更早的 η 也达到 μ。`pp_of_least_crossing` 由此把最小元处的值化为与 θ 无关的 ppΓ((cf η)⁺,σ)(η)，并证明它控制开区间中全部相关值。

对应 [Eisworth 定理 5.3.1](https://arxiv.org/pdf/2101.12687#page=20) 的不可数共尾数情形：`ppGammaStrict_finite` 在 μ 奇异、ℵ₀ < cf μ、σ 正则且 σ ≤ cf μ 时证明正则 θ ∈ (cf μ, μ) 对应的伪幂值域有限。`ppGammaStrict_finite_all` 还允许奇异 θ。这里先对任取的可数多个 θ 及其下降阈值求共同上界，再取同一开区间上的最小元；并未假设各自从不同下界取出的最小元单调。cf μ = ℵ₀ 时没有使用这一步，也不据此断言该端点的有限性。

### 奇异基数上的尺度（无额外基数算术假设）

- `singular_scale` 给每个奇异 μ 选出长度 cf μ 的严格递增正则基数列 a，逐项大于 cf μ，在 μ 中共尾。乘积的逐点共尾度是 μ⁺，且在**有界理想**上有长度 μ⁺ 的尺度。这里断言存在这样的列，不是任意共尾列都可以。参见 Lambie-Hanson, *Good and bad points in scales* §1 和 Eisworth, *The Pseudopower Dichotomy* §1.4。
- 依赖顺序：`GammaRepresentable.succ` 给谱顶为 μ⁺ 的族 → `singular_sequence` 递归抽稀并用 PCF 复合保留谱上界 → `Factors.scale_of_spectrum` 用对角定向性把阈值理想压进有界理想。`tailScale_iff_threshold` 刻画渐进乘积何时在真尾部实现谱顶；`tailScale_iff_tcf` 对接 tcf 与原 `TailScale`。
- `singular_veryGood_of_square`、`singular_bad_of_transfer` 分别由全平方或原 `OrderedTransfer` 产生很好尺度或指定共尾度上的驻集坏点，不假设 GCH。若因子预先给定，仍可用原 `Factors.veryGood_of_gch_square` 等。

### 有界理想上的完整表示

[BoundedRepresentation](../InfinitaryCombinatorics/PCF/BoundedRepresentation.lean) 对照 [Eisworth, *The Pseudopower Dichotomy*, Corollary 3.2.3（Shelah）](https://arxiv.org/pdf/2101.12687#page=13)。

- `Represented.by_bounded`：ℵ₀ < cf μ ≤ θ < μ，且对充分大的奇异 ν < μ 有 cf ν ≤ θ ⇒ ppθ(ν) < μ，则每个 τ ∈ PPθ(μ) 均能用次序型 cf μ 的严格递增正则基数列在有界理想上表示。θ 不必正则。`represented_iff_bounded` 给出全谱等价；不将 cf μ = ℵ₀ 纳入此结论。
- 证明链：`GammaRepresentable.organized_uniform` 的等宽有限行 → `finite_positive_column`、`GammaRows.column` 对一列的每个大子集保留谱顶 → `singular_sequence` 抽稀并用 `onSupport_image_iff` 运输支集谱 → `belowIdeal_eq_tail` 识别整个阈值理想 → `GammaRows.bounded_sequence`。可经 `BoundedRepresentation.gamma` 回到 cf μ 完备谱。

### 好点、统一精确上界与逐点阶梯

[LocalExact](../InfinitaryCombinatorics/PCF/LocalExact.lean) 对应
[Lambie-Hanson, *Good and bad points in scales*](https://arxiv.org/abs/1311.5522)
命题 5.1、引理 7.2 与第 7 节的两类障碍。

- `good_iff_interleaved`、`good_iff_uniform_exact`：对原有序尾部递增列，若坐标数严格小于列的共尾度，
  有好子列、与逐坐标严格递增的阶梯双向交错、存在逐坐标共尾度均为列共尾度的精确上界三者等价。
  取初段 `Iio β` 即得尺度的好点判据。阶梯的逐点上确界就是所求上界。
- `OrdinalProduct.uniform_exact_iff_interleaved` 对任意理想有效。上界和比较取模，
  但阶梯严格增长以及共尾度等式要求每个坐标都满足。`ExactUpper.mono`、
  `ExactUpper.unique` 处理局部化及唯一性；`UniformLadder.obstructions` 区分上界本身失效和某级阶梯逃逸。

### 可数片上的精确上界拼接

[ExactGluing](../InfinitaryCombinatorics/PCF/ExactGluing.lean) 对应
[Lambie-Hanson 引理 7.1](https://arxiv.org/pdf/1311.5522#page=19)。
`OrdinalProduct.glue_exact`：θ 不可数正则，θ < 𝔟 或 𝔡 < θ，原列在并集上模有限严格递增；
若每片有共尾度逐点为 θ 的精确上界，则有并集的子集 B，几乎包含每一片，且在 B 上仍有这样的精确上界。
不要求并集是整个 ℕ，甚至无需各片递增。用片间交集上的唯一性拼合，再用同一张对角表同时处理双向交错。

`glue_exact_iff_diagonal`、`diagonal_obstructions` 不预设 θ 与 𝔟、𝔡 的次序。
固定候选上界若在所有对角集上失效，则有一种障碍在每个对角集上成立，见证行可以随对角集而变。

### 很好尺度与同时反射

[ScaleReflection](../InfinitaryCombinatorics/PCF/ScaleReflection.lean) 对应
[Cummings–Foreman–Magidor, *Squares, scales and stationary reflection*](https://www.math.cmu.edu/users/jcumming/papers/jpaper.pdf#page=13)
定义 3.3(4)、3.11、定理 5 及注 3.12。

- `EverywhereVeryGood` 在所有符合共尾度条件的点要求很好性；`VeryGoodScale` 仅在一个 club 上要求。
  `VeryGoodScale.reflection_obstruction` 使用后一条件：对任意驻集 T，先交该 club，再逐坐标取常值驻集纤维。
  在每个高共尾度点，能在那里反射的纤维指标都有界。
- `TailScale.few_reflections`、`TailScale.not_simultaneous`：在奇异 κ 的后继上，同一组 cf κ 个驻集在每个
  共尾度 > cf κ 的点至多有严格少于 cf κ 个指标能反射，故 Refl(cf κ,T,≥(cf κ)⁺) 失败。这并不排除较短组的同时反射。
  `not_simultaneous_of_square` 将此与无 GCH 的 Jensen 方块应用相接。

### 有界宽度的方块与全点很好性

[NarrowSquare](../InfinitaryCombinatorics/PCF/NarrowSquare.lean) 对应
[Cummings–Foreman–Magidor 定理 4](https://www.math.cmu.edu/users/jcumming/papers/jpaper.pdf#page=13)。
`TailScale.follow_rows` 允许一行内按坐标选择控制集；
`TailScale.follow_families` 在每个坐标合并所有装得下的短行。
`veryGoodAt_of_cuts` 只用指定 club 的真初段，因此容许整个 club 的序型恰为 κ。

`singular_everywhereVeryGood_of_square`：κ 奇异，固定 μ < κ，□(κ,≤μ) 推出存在一条
在每个共尾度 > cf κ 的点都很好的尺度。不假定 GCH、不要求 μ 小于首项。
`not_simultaneous_of_squareAtMost` 合并定理 4 和 5 得到同时反射限制。
这里要求统一的 μ，不能把宽度逐点小于 κ 或弱方块直接代入。

### 很好尺度的连续化

[ContinuousVeryGood](../InfinitaryCombinatorics/PCF/ContinuousVeryGood.lean) 对应
[Cummings–Foreman–Magidor 定义 3.16 与定理 6](https://www.math.cmu.edu/users/jcumming/papers/jpaper.pdf#page=14)。
`TailScale.tighten` 在同一组因子上逐点下调一条全点很好尺度，保持低共尾度行不变，
在每个高共尾度点使该行成为新初段的精确上界。这里的测试函数任取序数值，不预设属于乘积。

`ClubColumn.unique`、`ClubColumn.trace` 分别处理不同 club 的列上确界和嵌套极限点。
`ExactAt.tail_cof` 确定新行在尾部的逐点共尾度；首段小因子不作虚假的全称保证。
`singular_tight_of_square` 从统一宽度小于 κ 的方块一次构造因子和连续的全点很好尺度。

### 局部精确上界的首种障碍：逃逸行

[《Good and bad points in scales》§7，Lemma 7.3](https://arxiv.org/pdf/1311.5522#page=19)
在 𝔟 = ℵ₁ 下的结论为 `OrdinalProduct.escaping_rows_alephOne`。
更一般的 `escaping_rows` 直接取长度 𝔟：对递增且相邻差集无限的 Aₙ，
在各差集取有限前缀。长度 𝔟 的递增无界族使前缀之并在每个 Aₙ 内有限，
但每个模有限覆盖全部 Aₙ 的集合都与某行的前缀之并有无限交。
将该行在这些位置移至更高的序数块，局部的同一常值精确上界不变。
在任一共同覆盖上，哪怕对它作局部有限修改也不能得到上界；
由局部唯一性可知，甚至没有任何精确上界。无须假设 ⋃ₙ Aₙ = ℕ 或 𝔟 = 𝔡。
这是单个序列的结论，不宣称驻集多个坏点或解决好尺度理想的 P-理想问题。

### 局部精确上界的第二种障碍：上界仍在，梯子逃逸

[同文 §7，Lemma 7.8](https://arxiv.org/pdf/1311.5522#page=21)。
`OrdinalProduct.escaping_ladders` 在 𝔡 = ℵ₁ 下取长度 ω₁，显式使用序数积 ω₁ · ω₁。
同一常值现在是全域严格上界，并在每个 Aₙ 上精确；但每个共同的模有限覆盖上
都有一个固定的块起点不受任何一行最终严格控制，因而不存在精确上界。
`escaping_ladders_diagonal` 还允许任意局部精确的候选上界及其任意一致梯子；
台阶依赖于对角集，却同时反驳全部行。
证明改用 `Delays`：每个时刻只有有限多前驱激活，推迟激活的时刻在行间
只容许有限多个例外。取最早激活标记的秩为第一分量、行号为第二分量，
既保持模有限严格递增，又让支配族挑出的标记永远处于低块。

### 驻多初段与全局精确上界

[同文 §7，Fact 7.13](https://arxiv.org/pdf/1311.5522#page=23) 对应
`OrdinalProduct.stationary_uniform_iff`。任意理想 J、任意良序长度 ζ、
模 J 严格递增的序数函数列，以及正则 |I| < θ < cf ζ：
驻集多个共尾度为 θ 的初段有各坐标共尾度**等于** θ 的精确上界，
当且仅当全列有各坐标共尾度**至少** θ 的精确上界。
从右往左用 `Good.sandwich` 在任意 club 上构造逐点严格递增的夹逼梯子；
从左往右用 `sparse_cofinal` 跳过每个投影失败见证，在所取序列的极限点反证，
再接 `Projects.good`。这里无需假定 ζ 正则；有限坐标另由
`Increasing.good_finite` 逐一处理非小单点，包含 θ = ℵ₀ 的边界。

### 强增、任意共尾子列与投影

[Abraham–Magidor, *Cardinal Arithmetic*, §2](https://www.winterschool.eu/files/3-Cardinal_Arithmetic.pdf#page=14)。
`OrdinalProduct.StronglyIncreasing` 依 Definition 2.4 为每行选一个固定小集，
一对行只排掉这两行的小集；`FreeEarlier` 是只能排后行的更强版本（2.5）。
`strong_iff_exact` 和 `strong_iff_interleaved` 处理 2.6 的三个等价条件：
长度为正则 θ > |I| 时，存在同长度强增子列、存在模理想几乎处处共尾度
等于 θ 的精确上界、与逐点递增列共尾交错。这里不要求 θ > |I|⁺。
`BoundingProjection` 按 2.10 仅要求坐标上确界模 J 严格控制各行；
`projects_iff_sup` 证明它与处处严格控制、原全定义网格等价。
`Star.boundingProjection` 是 2.12。对全列共尾度 λ > |I|⁺ 及正则 |I| < θ ≤ λ，
`star_iff_bounding_projection` 给出 2.15：每个共尾集可抽取序型 θ 的强增列、
模理想投影性质、存在模理想几乎处处共尾度至少 θ 的精确上界，三者等价。

### 限制生成元与小谱上的光滑系统

[Abraham–Magidor §6](https://www.winterschool.eu/files/3-Cardinal_Arithmetic.pdf)
与 [Eisworth §2.1](https://arxiv.org/abs/2101.12687) 的生成元采用同一个阈值理想等式。
`completeOn_image_iff` 在支撑上只要 |S| < b(g i) 即保留 σ 完备谱，允许 g 重复坐标。
`below_image_iff`、`Generates.comap` 与 `closed_preimage` 分别给出阈值、生成元与闭性的限制。

对渐进列 a 和任意清单 b : X → pcf(a)，若 |X| < 每个 a(i)，
`smooth_enlargement` 把两列并在同一渐进乘积里且不改变谱。
`smooth_labels` 同时在原列上取两类标签的光滑生成元；同值标签共享生成元，
成员关系 i ∈ B(x) 等价于 B(a(i)) ⊆ B(x)。
`smooth_generators_for` 只保留所需标签，`SmoothOn.reindex` 可再任意限制。
这不假定整个 pcf(a) 渐进，也不声称给出了初等子模型内部的同时覆盖或同一系统的闭性。

### 光滑生成元的截尾与端点

沿用 [Eisworth §2.1](https://arxiv.org/abs/2101.12687) 的传递性定义。
`Generates.extend_support` 将生成元从支撑 S 原样推回原乘积，要求 S 的补集在该标签的下阈值理想中小。
据此，`smooth_of_finite_initial` 只要求 ≤ |X| 的坐标**取值**有穷多种，不限制它们的重复次数。
对低标签用整个初段，对高标签在删去初段后的乘积上用光滑生成元，两部分支撑不交。
这包含 `smooth_endpoint` 的 |X| = min(a) 情形。

`smooth_spectral_set` 允许直接使用高一层的基数集合 Λ，大小条件是 |Λ| ≤ lift(σ)，
其中 ≤ σ 的坐标取值有穷。若 ≤ 2^|I| 的坐标取值有穷，`smooth_full_spectrum`
便同时对整个 pcf(a) 的标签在 **a 上** 给出光滑生成元。例子允许 2^|I| = min(a)。
结论既不要求把整个谱当作渐进乘积，也不包括无条件的全谱光滑或闭且光滑生成元。

### 闭且光滑的同一套生成元

`ClosedSmooth` 对应 Shelah [Sh:430](https://shelah.logic.at/papers/430/) Claim 6.7。
`closed_smooth_generators` 只要求每个 aᵢ 正则且 |I| < aᵢ。它在原坐标上同时给
出生成理想等式、传递性和 Bⱼ = {i | aᵢ ∈ pcf(Bⱼ)}，标签可重复。由此
aᵢ ∈ pcf(Bⱼ) 当且仅当 Bᵢ ⊆ Bⱼ。没有预设幂集间隙。
`closed_smooth_extension` 对其余基数标签也给闭生成元，传递性仍只在原标签上。

证明用 `tight_club_envelope` 和 `simultaneous_read` 选两个阶段，使所有相应
严格比较集都能读出同一个截点的坐标。在满足这些读法和局部最小上界条件的
全体截点中，令 Bⱼ 为从第 j 坐标可确定的坐标集。确定性本身可传递；
`LeastAt.eq_of_agree` 使它对 PCF 闭合。`determined_bound` 在截点选择前
给出逐阶段对的界，保证 Bⱼ 属于后继理想。最后将最低标签与较高的尾段拼合。

### 谱标签与任意交

`SpectralSystem` 要求每个 Bₓ 是闭生成元，并把传递性加强为：若 bᵧ ∈ pcf(Bₓ)，
则 Bᵧ ⊆ Bₓ。标签 bᵧ 不必出现在原坐标中；只要它属于全谱，逆向也成立。
`spectral_small` 经扩张和拉回构造这一系统，`spectral_of_finite_initial`
允许 |L| 以下（含端点）只有有限多个不同的坐标值。对高一层 universe 的
谱标签集用 `spectral_set`；若 ≤ 2^|I| 的不同坐标值有限，则 `spectral_full`
适用于整个谱作为标签集，仍在原坐标上生成理想。

`SpectralSystem.complete_inter` 在任意子集 S 上同时判定与任意多个 Bₓ
取交后的 σ-完备谱：目标 bᵧ 须在 S 的 σ-完备谱中，并在每个所交的 Bₓ
的普通谱中。这不要求指标族小于 σ；同一个见证理想集中在 Bᵧ 上，Bᵧ
已经包含在全部 Bₓ 中。取 σ = ℵ₀ 得普通谱的任意交公式。

### 小并的交紧致性与阈值理想

`GeneratorCompactness.lean` 区分两个层次。对渐进正则族与正则 σ，
`completion_cover_iff` 把集合 S 属于阈值理想的 σ 完备化等价为：
S **包含于** 少于 σ 个标签严格小于阈值的生成元之并；
只须列出 S 上的 σ 完备谱，不要求生成元相互嵌套。

`GeneratorUnion` 则要求 S **等于** 少于 σ 个生成元之并。若同一
`SpectralSystem` 列出全域的 σ 完备谱，`generatorUnion_iff` 以
S 上每个可实现标签的生成元都包含于 S 来刻画这一点。
`generatorUnion_iInter`、`generatorUnion_compact_on` 说明任意多个这样的小并
的交仍是小并；在任意给定子集上的交只须原族中少于 σ 项。
证明对标签作良基归纳：一条非冗余约束把当前生成元截成只能由严格
较低标签覆盖的部分。`generatorUnion_stabilizes` 给出共尾数至少为 σ
的递减链最终稳定。`finite_generator_compactness` 在非空族且不超过
2^|I| 的不同因子值只有有限个时给出一套实在的普通生成元及有限交结论。
这里未假设任意长的交都保持在同一 σ 完备滤子中。

### 用有限个谱标签编码连续特征函数

`AmpleCuts a δ V` 要求先固定截点族 V，然后给定任意读取全部旧阶段与
当前截面的封闭要求，仍能选到各坐标严格递增连续、服从要求且终点在 V
中的 δ 长链。`characteristic_cover` 证明 V 的最小大小恰好是乘积
的逐点共尾数。前提是非空正则因子族及不可数正则 δ 满足 #I < δ < aᵢ；
不假设谱的基数小于最小因子，也不假设 SSH。

这是 [Abraham–Magidor, *Cardinal Arithmetic* §5，特别是推论 5.9](https://www.winterschool.eu/files/3-Cardinal_Arithmetic.pdf)
的乘积版。用 `reading_history` 同时构造主链与各谱标签的行，
每阶段只对用旧比较能到达的支撑付出封闭代价。
`CutReading.ample` 每次剔除读准的坐标，余部最大谱值严格下降；
因此有限多个预定行的 club 包络逐点取最大就给出精确终点。
这里没有引入初等子模型或额外集合论公理。

### 从特征截点还原小块

[Abraham–Magidor, *Cardinal Arithmetic*, §5](https://www.winterschool.eu/files/3-Cardinal_Arithmetic.pdf)
中用于定理 5.2、5.11 的闭包比较，在 `CoveringHulls` 中只用集合上的二元运算。
`AmpleCuts.capture` 在一个可取的共同截点下给出含目标集的闭包 M；
`ContinuousCut.common` 说明同一截点的两条正规路径有共尾多的公共值。
`hull_comparison` 对前驱集的基数做良基归纳，从公共上界和互逆编码推出 M ⊆ N。

`characteristic_blocks`：若 δ 为不可数正则基数，非空指标集 I 满足 |I| < δ，
aᵢ 都是 (δ, μ] 中的正则基数，且 δ ≤ ν < μ 时 ν⁺ 都在值域中，
则 μ 上存在至多 cof(∏ᵢ aᵢ, ≤) 个大小不超过 δ 的集合，
使每个大小不超过 δ 的集合**包含于某一个块中**。不要求因子互异；
不假设 SSH 或初等子模型。这里的 δ 仍须正则，尚不是任意无限 κ 的精确等式。

### 小区间与包含序的共尾性

[Abraham–Magidor, *Cardinal Arithmetic*, 定理 5.11（印刷页 55–56）](https://www.winterschool.eu/files/3-Cardinal_Arithmetic.pdf)：
若 μ = |X| 奇异，ℵ₀ ≤ κ < μ，区间 (κ, μ) 中的正则基数至多 κ 个，
则 cof([X]^κ, ⊆) 是该区间的最大可能共尾性。
`FixedSets X κ` 是势恰为 κ 的子集按包含排序；`fixedSets_cof` 把它的共尾性
与 `covSize X κ κ 2` 等同。`small_interval_max` 给出实际 `IsGreatest`，
而不只是上确界；`Examples.lean` 按整个正则区间调用。

`small_interval_cover` 的更一般形式允许重复坐标，且 (κ⁺, μ] 中只需收齐
每个后继基数。先在 κ⁺ 以上应用 `characteristic_blocks`，再将每个大块细化为
至多 κ⁺ 个 κ-小块。这样连 κ 奇异、κ = ℵ₀ 和 |I| = κ 的端点也包括在内。
反向用 `CoverBound.pointwise_le`，将任意截面的各坐标嵌入 X 后一起覆盖。

### 从共尾性恢复基数幂

[Abraham–Magidor, *Cardinal Arithmetic*, (I.37) 及定理 5.11 后的应用](https://www.winterschool.eu/files/3-Cardinal_Arithmetic.pdf)。
对 ℵ₀ ≤ κ ≤ μ = |X|，`fixedSets_card`、`fixedSets_card_mul` 给出
|[X]^κ| = μ^κ = cof([X]^κ, ⊆) · 2^κ。若 κ < μ，则 `power_eq_cof_max`
把乘积改写成最大值。`fixedSets_cof_jump` 在 cf μ ≤ κ < μ 时严格给出
μ < cof([X]^κ, ⊆)，即便 2^κ 很大也不例外。

`small_interval_power` 在小区间情形保留 2^κ 这一项，不能一般地省去。
若 μ 是奇异强极限，`fixedSets_cof_strong_limit` 在整个 [cf μ, μ) 上给出
cof([X]^κ, ⊆) = 2^μ；进一步在 `small_interval_max` 的区间条件下，
`small_interval_strong_limit` 给出 2^μ = max pcf(A)，特别地它是正则基数。
这里没有假设 SCH，也没有由正则性推出 2^μ = μ⁺。

### 单块覆盖的伪幂定位

`SmallIntervalPP` 把 [Abraham–Magidor 定理 5.11](https://www.winterschool.eu/files/3-Cardinal_Arithmetic.pdf)
与 `CompletePossible.coordinate_or_limit`、[Eisworth 定理 3.2.1](https://arxiv.org/abs/2101.12687)
结合。μ = |X| 奇异、κ 与正则坐标同 `small_interval_max`。
`fixedSets_cof_representation`、`fixedSets_cof_pp_max` 给出
cof([X]^κ, ⊆) = max {pp_κ(ν) | κ < ν ≤ μ，ν 奇异，cf ν ≤ κ}，且该值
在某个这样的 ν 上真正有表示。不能不加论证把 ν 换成 μ。

若每个严格较小的相关 ν 满足 pp_κ(ν) < μ，`fixedSets_cof_pseudopower`
将基数定位在 μ，再把坐标数降到 cf μ。强极限时这一前提自动成立，
`small_interval_pp_strong_limit` 给出 pp(μ) = 2^μ 及取到 2^μ 的表示。
`ShelahStrong.small_interval` 则在小区间假设下得到
[Sh:420 定理 6.3(1)](https://shelah.logic.at/files/198290/420.pdf#page=47) 的 μ⁺ 分支，
不另加幂集假设。上面的单块结果没有用不可数覆盖重数的定理替代重数 2。

### 非不动点强极限上的全表示谱

设 μ 是奇异强极限，μ < ℵ_μ（即 μ 不是 aleph 不动点）。
`aleph_exponent`、`aleph_interval` 用 μ 的 aleph 指标显式枚举所需的正则区间，
不另假设存在小枚举。`strong_limit_endpoint` 证明 pp(μ) = 2^μ，且该值在
cf μ 个坐标上实际达到。因此 `ppAt_strong_limit`、`represented_strong_limit_iff`
对 cf μ ≤ κ < μ 给出 pp_κ(μ) = 2^μ，表示谱恰是 (μ, 2^μ] 中所有正则基数。

当 cf μ > ℵ₀ 时，`bounded_strong_limit` 还把每个这样的表示移到 cf μ 上的有界理想。
`aleph_omega_spectrum` 的可数共尾情形仅断言有适当真理想，不断言它是 Fin。
这是 [Abraham–Magidor, §5, Theorem 5.11](https://www.winterschool.eu/files/3-Cardinal_Arithmetic.pdf)
与 [Eisworth, §§3–4](https://arxiv.org/abs/2101.12687) 中局部化、无洞和有界理想技术的一个应用。

### Aleph 指标的严格上界

[Abraham–Magidor, Theorems 5.12、5.13 及其后的练习](https://www.winterschool.eu/files/3-Cardinal_Arithmetic.pdf#page=56)。
在 μ = ℵ_α 奇异、ℵ₀ ≤ κ < μ、|α| ≤ κ 下，`small_interval_index` 同时给出
cof([μ]^κ, ⊆) 和 μ^κ 严格小于 ℵ_{(2^κ)⁺}。`aleph_omega_index`
取 μ = ℵ_ω、κ = ℵ₀，不需要强极限、CH 或 SSH。

`Represented.jump_code` 先把表示限到大于 κ 的因子，补成 κ 长的指标表，
再用跳跃集编码，而不是计数全部超滤。`represented_index_bound`
允许区间内不同目标使用不同的奇异底。`ppAt_index_bound` 不要求 |α| ≤ κ，
给出 pp_κ(ℵ_α) < ℵ_{(max(2, |α|)^κ)⁺}。
对非不动点奇异强极限，`strong_limit_index` 把 2^μ 的上界收紧到
ℵ_{(|α|^(cf α))⁺}。这个末项使用强极限，不是一般的 Theorem 5.14。

### 自适应小支撑与特征函数

`AdaptiveCuts` 允许在第 t 步读完严格前史后，才请求一个大小 < δ 的坐标集。
`adaptive_cuts_iff` 证明：对非空渐进正则族，δ 不可数正则且严格小于每个因子，
存在大小 ≤ M 的统一码本，当且仅当每个大小 < δ 的支撑上的可能共尾度均 ≤ M
（M 无限）。不要求整个坐标集小于 δ。每个请求可用不同码字，但所读的是同一
连续递增序列的同一终值，且序列可同时满足任意指定的前史约束。

`reading_history_adaptive` 只在已激活的支撑上递归比较；
`CutReading.adaptive` 只在当前小支撑上交 club。全支撑的旧接口仍保留。
这是 [Abraham–Magidor, Theorem 5.14, (I.39)](https://www.winterschool.eu/files/3-Cardinal_Arithmetic.pdf#page=59)
所需的特征函数部分，尚未把这些码字变成覆盖块。

### 小支撑上的可能共尾数与覆盖

[Abraham–Magidor，《Cardinal Arithmetic》§5，定理 5.14 及习题 5.17(1)](https://www.winterschool.eu/files/3-Cardinal_Arithmetic.pdf#page=57)。
`AdaptiveHulls` 在给定目标产生的闭包上读取特征函数。一次只要求 ≤ θ 个坐标与同一个终值相合，足以逐级把目标移回所选的块。
`small_support_cover` 给出所有无限 θ ≤ κ 的统一式：若 κ⁺ < μ = |X|，至多 κ 个正则因子位于 (κ, μ]，且包含从 κ⁺⁺ 到 μ 的每个后继基数，则
`covSize X κ θ 2`（每个大小 ≤ θ 的目标包含于单个大小 ≤ κ 的块）恰为大小 ≤ θ 的支撑上所有可能共尾数的上确界。该结论并不要求上确界取得。
若索引至少有 θ 个，`small_support_cover_exact` 允许只取大小恰为 θ 的支撑；μ 奇异且因子均小于 μ 时，`interval_cof_le_index` 自动提供 cf μ 个索引，得到 `small_support_cover_cof`。

### 非不动点 ℵ 的幂与覆盖的精细指标界

[Abraham–Magidor，《Cardinal Arithmetic》§5，推论 5.15 与习题 5.17(1)](https://www.winterschool.eu/files/3-Cardinal_Arithmetic.pdf#page=57)。
`small_support_pp_lub` 的数学含义是：在上述小区间条件下，可把大小 ≤ θ 的支撑所给出的上确界改写成 μ 与所有 pp_θ(ν) 的上确界，其中 κ < ν ≤ μ，ν 奇异且 cf ν ≤ θ。每个严格位于 μ 与覆盖数之间的正则基数都有实际表示，基数 ν 可以随它变化。
`power_eq_cover` 给出 |X|^θ = max(covSize X κ θ 2, κ^θ)，其中 ℵ₀ ≤ θ ≤ κ < |X|。对极限序数 α、|α| < ℵ_α 及任意 ℵ₀ ≤ θ ≤ |α|，`aleph_power_index` 同时给出单块覆盖数与 (ℵ_α)^θ 严格小于 ℵ_{(|α|^θ)⁺}；`aleph_cof_index`、`aleph_countable_index` 分别取 θ = cf α、θ = ℵ₀。无需强极限、SSH 或 GCH。

### 单块覆盖的两种归约

`BlockCalculus` 分开处理[Sh:420 §6 定理 6.3(1)](https://shelah.logic.at/files/198290/420.pdf#page=47)所需的两种归约；这几条工具本身均不假设 SSH。
`CoverBound.shrink` 把大块的单块覆盖与每个块内部的小块覆盖合成；`cover_of_high_cof` 在目标大小低于环境共尾度时只用各有界初段。
`CoverBound.bundle` 对使用的块索引再作一次覆盖。特别地，若大小 ≤ κ 的块共至多 μ⁺ 个，目标可由可数多块覆盖，而原空间上所有可数集各自包含在 μ⁺ 个可数块之一，则 `CoverBound.bundle_countable` 把每个目标装进**单个**大小 ≤ κ 的块，总预算仍为 μ⁺。

### SSH 与单块覆盖：只剩可数共尾的 ℵ 不动点检验

`FixedReduction` 处理 [Sh:420 §6 定理 6.3(1)](https://shelah.logic.at/files/198290/420.pdf#page=47)。
在 SSH 下，`ShelahStrong.fixed_reduction` 证明任意上限 M 内两条陈述等价：
1. 每个不可数 ℵ 不动点 μ ≤ M 若 cf μ = ℵ₀，则有至多 μ⁺ 个可数块把每个可数集包含于单个块中；
2. 每个 ℵ₀ ≤ κ < μ ≤ M 的 cof([μ]^κ, ⊆) 在 cf μ ≤ κ 时等于 μ⁺，否则等于 μ。

前者只测试可数块，不把它当作 SSH 的定义。证明在非不动点的可数共尾处先对指标大小使用小区间定理，再缩小各块；其余指数用 ℵ₁ 重数上界和索引合并。
`ShelahStrong.below_first_fixed` 对首个 ℵ 不动点以下的所有 μ 只需 SSH；本模块不宣称已从 SSH 单独得到不动点检验。

## cov–pp 定理

令 λ = |X|。`covSize X κ θ σ` 表示 cov(λ,κ⁺,θ⁺,σ)。覆盖族成员大小至多 κ，每个大小至多 θ 的目标集都包含于少于 σ 个成员的并。对于 ℵ₀ < σ ≤ θ ≤ κ < λ 且 σ 正则，[CovPP](../InfinitaryCombinatorics/PCF/CovPP.lean) 的 `cov_pp` 证明

$$
\operatorname{cov}(\lambda,\kappa^+,\theta^+,\sigma)
= \lambda + \sup\{\operatorname{pp}_{\Gamma(\theta^+,\sigma)}(\nu)
\mid \kappa < \nu \le \lambda,\ \nu\text{ singular},\ \sigma\le\operatorname{cf}(\nu)\le\theta\}.
$$

证明沿用 [Eisworth, Covering numbers and pcf theory, Theorem 1](https://arxiv.org/abs/2611.17157) 的参数范围。下界用尺度避开所有候选覆盖块。[Refinement](../InfinitaryCombinatorics/PCF/Refinement.lean) 按共尾数分组并用小支集上的支配族缩小覆盖块。[Covering](../InfinitaryCombinatorics/PCF/Covering.lean) 在可达覆盖块中对每个点取最小基数，排除仍需缩小的情形。这里用到少于 σ 个选择在可数轮闭包后仍少于 σ，证明不包含 σ = ℵ₀ 的端点。

### 奇异基数处的严格覆盖数

[StrictCovPP](../InfinitaryCombinatorics/PCF/StrictCovPP.lean) 的 `strictCov X κ θ σ` 是 cov(|X|,κ,θ,σ)：块大小 < κ，待覆盖集大小 < θ，子覆盖大小 < σ。`strictCov_succ` 给出和 `covSize` 的换算。取 |X| = μ 时：

- `pp_le_strictCov` 给出 ppΓ(θ,σ)(μ) ≤ cov(μ,μ,θ,σ)，对 θ ≤ μ、σ > 1 成立，包括 σ = ℵ₀。块的大小可以无界于 μ；`GammaRep.escape` 对每个块只用它自己的尾集。
- 若 μ 奇异，θ、σ 正则，ℵ₀ < σ ≤ cf μ < θ < μ，则 `strictCov_eq_pp` 给出等式，`strictCov_stabilizes` 还证明把第二参数换成任意充分大的 κ⁺ < μ 后值不变。对所有 ρ < θ，取同一界以上各 ν ≤ μ 的 Γ 表示：目标 ≤ μ 的直接估计，更大的由 `gamma_eventual_descent` 统一转回 μ。逐 ρ 用 `cover_of_gamma` 后对覆盖族取并，不需要假设 μ 最终 Γ 封闭。

对应 Shelah, *Cardinal Arithmetic*, II.5.4 及 [Eisworth, *The Pseudopower Dichotomy*, Theorem 1.5.1](https://arxiv.org/pdf/2101.12687#page=5)。不把 σ = ℵ₀ 时的一般上界作为已证结论。

### 严格覆盖数的整个奇异区间

`strictCov_eq_interval` 对 1 < θ < κ < |X|、κ 无限、σ 不可数正则给出

> cov(|X|, κ, θ, σ) = |X| + sup {ppΓ(θ,σ)(ν) : κ ≤ ν ≤ |X|，ν 奇异，σ ≤ cf ν < θ}。

这是 [Gitik–Shelah, Sh:412, p. 222, Theorem C](https://shelah.logic.at/files/95597/412.pdf#page=4) 所用覆盖公式在严格参数下的版本，明确保留基数项 |X|，空区间也成立。κ、θ 均可奇异。若把块先放宽到 ≤κ，原 `cover_of_gamma` 只控制 κ **以上** 的项；`StrictCoverBound.refine` 对每个 κ 大小的块再分别缩域。当 cf κ 不在 [σ,θ) 时真初段已足够，否则 `strictCoverBound_endpoint` 在 κ 本身使用 cov–pp，不能忽略这个端点。`strictCov_le_of_regular` 与 `strictCov_mono` 允许在不假定 θ 正则的情况下按较小正则参数工作。

### Gitik–Shelah 覆盖数有限值域

[Sh:412 定理 1.5，p. 223](https://shelah.logic.at/files/95597/412.pdf#page=5)：只要 κ < μ，集合 {cov(μ, κ, θ, ℵ₁) : θ < κ} 有限。直接入口是 `gitik_shelah_cover_finite`；`strictCov_finite` 将 ℵ₁ 换成任意不可数正则 σ，并允许任意底集 X，|X| = μ。

证明中，`strictCov_range_cases` 把正则测试参数的值分为 |X|、κ 处的伪幂值、严格大于 κ 的最小越界基数所给的值。最后一类来自有限多个最小元，第二类仅当 σ ≤ cf κ 时才出现，因此能用不可数共尾数版本的伪幂有限性。不能把下端点 κ 当作在 κ 以上最终闭的普通最小元。最后 `strictCov_attained_cutoff` 用所有较小正则参数的覆盖族取并，证明奇异测试参数不产生新值。有限 κ 和 θ ≤ ℵ₀ 也被单列处理。

## Shelah 强假设

`SingularArithmetic.lean` 把 [Sh:400a §8.1](https://shelah.logic.at/files/198206/400a.pdf#page=10)
的强假设 SSH 写为命题 `ShelahStrong`：同一 universe 的每个奇异 μ 满足 pp(μ) = μ⁺。
`GammaRepresentable.reduce_of_smaller` 并不假设 SSH 在 μ 成立；
只须所有共尾数小于 θ 的更小奇异基数满足它，即可把每一个 Γ(θ,σ)
表示缩到 cf μ 个坐标、普通理想，适用于 θ ≤ μ、σ ≥ ℵ₀。
`ppGammaStrict_eq_of_smaller` 给出 Γ(θ,ℵ₀) 伪幂在 cf μ < θ ≤ μ 上等于 pp(μ)。
此处 θ 可以是奇异基数：对单个见证先取其大小的后继作正则截断。

`shelahStrong_iff_full_spectrum` 把 SSH 等价成全谱计算：θ ≤ μ、σ ≥ ℵ₀ 时，
Γ(θ,σ) 恰在 σ ≤ cf μ < θ 时非空，唯一目标是 μ⁺。
`ShelahStrong.pp_at`、`ShelahStrong.pp_gamma` 是对应的数值版。
对 ℵ₀ ≤ κ < |X|、1 < θ ≤ κ、不可数正则 σ，`ShelahStrong.strict_cov`
把 cov(|X|,κ,θ,σ) 算为 |X|⁺（σ ≤ cf |X| < θ）或 |X|（其余情形）。
`ShelahStrong.cov_size` 计算包含端点版，后一处严格不等号改为 ≤。
这两个覆盖结论使用不可数正则 σ，不是 [Sh:420 6.3(1)](https://shelah.logic.at/files/198290/420.pdf#page=47)
中只用一个块的结论。

### 固定因子族的谱与原尾理想

在 `StrongSpectrum.lean` 中，`FactorLimit a μ` 表示 μ > 0 且对每个 ξ < μ
都存在 ξ < aᵢ < μ。`CompletePossible.coordinate_or_limit` 不假设 SSH：
渐进正则族的 σ 完备谱中每个非坐标值都来自某个这样的奇异聚点 μ，
并具有 Γ(|I|⁺,σ) 表示。证明在原理想中取第一个正的初段，
把末纤维为正的情形单独处理，允许因子重复。

假设 SSH 且 σ ≥ ℵ₀，`ShelahStrong.complete_possible_iff` 在同一因子族上
把完整谱算为原坐标值加上所有共尾数至少为 σ 的聚点的后继；
`ShelahStrong.possible_iff` 是普通谱版。`ShelahStrong.threshold_eq_bounded`
把奇异 μ 处的 J_{<μ⁺} 识别为标签在 μ 以下有界的理想。
`shelahStrong_iff_all_tails` 给出另一个等价形式：对奇异 μ，|I| < μ，
所有正则因子小于 μ，任一使标签趋于 μ 的适当理想均给出 μ⁺ 的真共尾数。
最后这条结论不要求渐进性，`tcf_iff_restrict` 使删去的小因子可以放回。
`ShelahStrong.scale` 因而直接在所给趋于 μ 的线序指标族上产生尺度，
不另选稀疏子族。

### SSH 下的谱大小与标准生成元

[Shelah, Sh:420 §6.1、Claim 6.2(1)](https://shelah.logic.at/files/198290/420.pdf#page=47)
的 (A) ⇒ (B) ⇒ (C) 对应 `ShelahStrong.spectrum_card` 与
`spectrum_bounded_of_card`。沿用正则因子、#I 严格小于各因子的前提，
即使有重复值，计数的也是不同因子的个数。事实上
`ShelahStrong.complete_card` 对任意完备度 σ 给出同样的等式；
谱在任一正则基数以下都有界，不仅限于不可达基数。

由精确谱公式得到一组不需要任何新选择的生成元：
`ShelahStrong.initial_system` 对任意正则标签 τ 直接取 {i | aᵢ ≤ τ}，
允许标签在不同宇宙任意编号，不要求对整个标签集再作渐进性假设。
`ShelahStrong.complete_initial_iff` 说明在任意支撑上截取此初段，
恰好将 σ 完备谱截到 τ；`shelahStrong_iff_initial_generators` 给出
初段普遍生成性与 SSH 的等价。这里 τ 必须正则：奇异截点的判据是
`ShelahStrong.threshold_eq_bounded`，不能直接替成逐点不超过截点。

## 修正 GCH

[RevisedPower](../InfinitaryCombinatorics/PCF/RevisedPower.lean) 的 `revised_gch` 证明，对不可数强极限 μ 和 λ ≥ μ，存在 ℵ₀ < σ < μ，使所有 σ ≤ κ < μ 都满足 $\lambda^{[\kappa]} = \lambda$。这里 $\lambda^{[\kappa]}$ 是 cov(λ,κ⁺,κ⁺,κ)，`cover_iff_exact_size` 给出使用恰好 κ 元子集的等价表述。`revised_gch_exact` 还给出同一个 σ 下的精确并集表示，每个至多 κ 元的目标集都是少于 σ 个至多 κ 元的覆盖块的并。`revised_gch_pp` 给出相应的统一伪幂上界。

[RevisedGCH](../InfinitaryCombinatorics/PCF/RevisedGCH.lean) 对 λ 归纳。若相关真共尾数都至多为 λ，直接应用 `cover_of_gamma`。若出现更长的尺度，[Diversity](../InfinitaryCombinatorics/PCF/Diversity.lean) 在模理想严格序中取容纳 λ 个两两模理想不同截面的极小界，通过着色和 [HistoryBound](../InfinitaryCombinatorics/PCF/HistoryBound.lean) 排除 λ⁺ 个这样的截面。[Matching](../InfinitaryCombinatorics/PCF/Matching.lean) 局部化以统一归纳阈值，并选取至多 λ 个代表。[Boxes](../InfinitaryCombinatorics/PCF/Boxes.lean) 在正集上匹配各坐标的覆盖编码，最后由强极限性控制每个覆盖块的幂集大小。参见 [Abraham–Magidor, Cardinal Arithmetic, §8](https://www.winterschool.eu/files/3-Cardinal_Arithmetic.pdf#page=68) 和 [Shelah, Sh:829, §1](https://shelah.logic.at/files/95600/829.pdf)。

## 兼容接口与幂集界下的精确上界

取无限的 I。除基数和序数参数本身外，以下证明中用来取基数、枚举或递归的指标、坐标、截面、树码与映射支撑都属于 Type u。标签允许重复。

1. [Exact](../InfinitaryCombinatorics/PCF/Exact.lean) 在每个坐标添一个顶点。W 型叶子表示全顶截面，节点取各子截面的对角，并在有反例时选一个反例截面。若 θ 正则且 2^|I| < θ，整组坐标的最小上界代码只有至多 2^|I| 种，因而有一个代码共尾出现。加入反例的节点会违背最小性。这证明了任意理想上逐点最终严格递增 θ 序列的精确上界定理。
2. [Trichotomy](../InfinitaryCombinatorics/PCF/Trichotomy.lean) 按达到顶点的坐标分解。结论为后继有向、全局尺度或局部尺度与剩余有向区域。奇异基数处用较短共尾子集分两次取界。
3. [Ultra](../InfinitaryCombinatorics/PCF/Ultra.lean) 中 `ultra_tcf_indexed` 只要求各坐标正则，允许有限指标和重复坐标。取最小共尾族，用超滤子的全序性给短族取严格上界，排除有限和奇异共尾度，再递归生成尺度。
4. [Generators](../InfinitaryCombinatorics/PCF/Generators.lean) 中 `directed_indexed`、`generator_indexed` 和 `generators_for` 要求各坐标正则且 2^|I| < a(i)。`below_le_of_directed` 由超滤子扩张证明阈值理想在满足相应有向性的理想中最小。`regular_step` 证明局部尺度的支撑 b 满足对所有 s，s ∈ J<θ⁺ 当且仅当 s ∖ b ∈ J<θ。对谱值，b 为正集，局部化后真共尾度为 θ。
5. [Spectrum](../InfinitaryCombinatorics/PCF/Spectrum.lean) 用理想跳跃而非谱的高层子类型编码谱值。`spectrum_enumeration` 同时给出 k 和 b，两者的定义域都是 Set I，k 的值域恰是谱，b(S) 生成 k(S) 对应的层。`maximum_possible` 扩张所有谱值下方理想的并，所得真共尾度就是谱的最大元。

旧单射版公开定理保留。新代码可优先使用不要求单射的版本。原谓词版 PCF/Internal 文件及其枚举转换已退出主库。旧接口不附带额外的闭性或传递性条件。

## 序数函数的三分定理

[OrdinalTrichotomy](../InfinitaryCombinatorics/PCF/OrdinalTrichotomy.lean) 的接口在 `PCF.OrdinalProduct` 下。与上面的有向性分类不同，`shelah_trichotomy` 处理无限集 I 上的任意理想 J、正则 θ > |I|⁺ 和模 J 严格递增的 θ 长序数函数列 f，不要求 2^|I| < θ。结论是以下三者至少一个成立：

- `Good`：存在精确上界 h，每个坐标均满足 cf(h(i)) > |I|。这里精确是指每个严格低于 h 的函数都严格低于某一项，两个比较都在模 J 意义下。
- `Chaotic`（Bad）：每个坐标可固定至多 |I| 个序数，同时固定一个延伸 J 的对偶滤子的超滤子。对每一项，都有从这些固定集合取值的函数，在该超滤子下严格介于该项与另一项之间。
- `Ugly`：存在一个 g，使得比较集 {i | g(i) < f(x,i)} 不模 J 稳定。`not_ugly_iff` 给出逐个 g 最终模 J 相等的表述。

`good_iff_projects` 和 `good_iff_not_chaotic_not_ugly` 允许任意共尾度大于 |I|⁺ 的线序和参数 κ > |I|：好界要求各坐标共尾度至少 κ，混沌见证的坐标集大小严格小于 κ。`cof_eq_succ_of_cut` 在超滤子下证明，若无端点的切割能避开所有上述 |I| 大小的坐标网格，且左共尾度大于 |I|，则左共尾度等于 |I|⁺。切割与避网格条件是该推论的假设，不包含力迫构造。

参见 [Kojman–Shelah, *Fallen Cardinals*, Theorem 1.5 和 Lemma 2.11](https://shelah.logic.at/files/181328/720.pdf#page=4) 及 [Abraham–Magidor, *Cardinal Arithmetic*, §2，定理 2.13、2.15 和习题 2.27](https://www.winterschool.eu/files/3-Cardinal_Arithmetic.pdf)。

### 不用幂集间隙的共尾数插值

[LadderProjection](../InfinitaryCombinatorics/PCF/LadderProjection.lean) 使用 [Abraham–Magidor, *Cardinal Arithmetic*, §2](https://www.winterschool.eu/files/3-Cardinal_Arithmetic.pdf) 的阶梯与投影方法，接口仍在 `PCF.OrdinalProduct` 下。

- `projects_of_ladder`：当 |I| ≤ κ、κ 无限且 κ⁺⁺⁺ 严格小于正则列长时，若每个端点模 J 同时支配其 κ⁺⁺⁺ 阶梯上的全部行，则每坐标至多 κ 个值的网格都有有界投影。将低于各行的网格点编码到 I × κ，在外层 J、内层空理想下调用一次 `stabilizes`，无需合并 κ 个例外集。
- `simultaneous_ladders` 在有向乘积中同时安排所有基数的阶梯。旧 `obedient` 现在用这一通用构造，不改变原签名。`exact_of_ladders` 给同一个精确上界 h，使 cf h(i) 模 J 趋向 μ；`ExactUpper.tcf` 用逐坐标共尾映射在原理想上转回真共尾数。
- `profile_of_directed`：μ 奇异、|I| < μ、a(i) 为 μ 以下正则基数且模适当理想 J 趋于 μ。若 θ > μ 正则且原积对大小 < θ 的族严格有向，则可取正则 b(i) ≤ a(i)，仍模同一 J 趋于 μ，并且 tcf(∏ b/J) = θ。允许重复坐标，不要求超滤或 2^|I| < θ。

## 无空隙

[NoHoles](../InfinitaryCombinatorics/PCF/NoHoles.lean) 的 `no_holes_indexed` 要求各坐标正则，|I| < a(i)，且每个满足 2^|I| < ρ ≤ a(i) 的正则 ρ 都在值域里。若 μ 属于谱，θ 正则且 2^|I| < θ ≤ μ，则 θ 也属于谱。

[Profile](../InfinitaryCombinatorics/PCF/Profile.lean) 把闭坐标下方的开初段表示为原坐标的子类型，用该良序的共尾度定义剖面。若在超滤子大集上各初段共尾度至多 λ，可用 λ^|I| 个截面支配，故 λ^|I| < θ 时不可能。[Transfer](../InfinitaryCombinatorics/PCF/Transfer.lean) 把剖面映回原指标，逐点舍入到共尾列后再在同一纤维上统一取界。该证明允许指标映射多对一。

这一插值定理仍使用 2^|I| < θ 和正则标签区间的闭合性。一般 progressive 的生成元定理不需要它们。

## 初段编码与可逼近点

`history_ladders` 给出对初段请求封闭的梯子族。设 χ < σ < τ < κ 均为无限
正则基数。可先固定 κ 条严格递增的 χ-梯子到 κ；以后任给函数
F : 𝒫(κ) × κ → κ，都有一条 p 满足 F(p ↾ s 的值域, p(s)) < p(t)
（每对 s < t）。`history_ladders_club` 还允许预先指定任意 club，使
这条梯子的上确界落在其中。不是让梯子依赖于 F 后才开始枚举候选。

证明先用 `ContinuousCut.equalizer` 使两条趋向同一截点的正规 τ-长路径
在一个 club 上逐坐标相等，再用 `ordered_ladder_guess` 把一条短梯子放进
这个 club。长路径只需同时处理 τ 个候选请求，不需要 κ 的小幂等于 κ。
这是 [Shelah, Sh:420, Conclusion 1.7](https://shelah.logic.at/files/198290/420.pdf#page=9)
中 κ > χ⁺⁺ 情形的一条直接证明路线；这一引理本身不覆盖 κ = χ⁺⁺，
也不声称全局可逼近性。

### 无须假设全局 AP 的好点

`stationary_approachable_large_gap` 证明
[Shelah, Sh:420, Conclusion 1.7](https://shelah.logic.at/files/198290/420.pdf#page=9)
中 κ > χ⁺⁺ 的情形：有一列大小均 < χ 的集合 A，使 κ 中共尾度恰为 χ、
且相对于同一 A 可逼近的点组成驻集。给每条梯子的每个真初段一个码，
以“取已有的码”为请求函数即可。任意截断等于在第一个不小于截点的梯子项
之前的真初段，故所需量词是对所有截点，而非仅对梯子成员。

μ 奇异、χ < μ 正则时，两层间隔自动存在，所以
`stationary_approachable_succ_singular` 对 μ⁺ 无额外假设。
`TailScale.club_good_of_approachable` 把已有 AP 证明分解到逐点版本：
固定编码后在某个 club 中，只要该点可逼近且共尾度大于坐标集基数，
它就是好点。`common_good_points` 因而让至多 μ 条尺度在驻集多个
共尾度为 χ 的点上同时好。各尺度的有序坐标集和趋向 μ 的正则因子可不同，
只要求各坐标集基数均 < χ。单条尺度见 `TailScale.stationary_good`；
驻集多个好点不等于该尺度是好尺度。

### 正则基数后继上的局部相干性

`initial_charts` 为每个真初段独立选入 μ 的单射。令 B(z,i) 为 z 以下
编码 < i 的点。`chartSegment_club` 证明：μ 不可数正则时，对每个 z，
给定任意大小 < μ 的 U ⊆ z，在 μ 的一个 club 上，B(z,i) 包含 U，
且每个 y ∈ B(z,i) 都有 B(y,i) = B(z,i) ∩ y。对两个方向的编码转换同时
取界再取对角交，无须事先假设单射之间相干。

`coherent_segments` 在 μ⁺ 上选出一套这样的系统。每个共尾度 < μ 的 z
都有一个 club 的指标使相应行共尾于 z 且在行内逐点相干。此 club 可依赖于 z，
不是一个全局相干的平方序列；这是补
[Sh:420, Conclusion 1.7](https://shelah.logic.at/files/198290/420.pdf#page=9)
临界情形的局部引理。

### 任意正则基数间隔下的驻集可逼近点

`stationary_approachable` 和 `stationary_subset_approachability` 补齐
[Sh:420, Conclusion 1.7](https://shelah.logic.at/files/198290/420.pdf#page=9)
的门槛：χ、κ 正则且 χ⁺ < κ。前者给出一个固定列表，列表各项基数 < χ；
后者直接给出共尾度为 χ 的驻集，且它是仓库现有 `ApproachabilitySmall`
意义下的小集。没有假设 χ 的小幂有界，也不把 χ⁺ < κ 改为 χ⁺⁺ < κ。

临界情形由更统一的 `approachable_below_regular` 提供：对每个不可数正则 μ，
在 μ⁺ 的同一个 club 上，所有无限共尾度 < μ 的点都能相对于同一列表逼近。
`rowTrace` 按行的序型取共尾子列；`rowTrace_cut` 确保在真初段上用原序型
参数便能得到截断后的同一子列。`early_rows` 将每级至多 μ 个候选编码成一列。
这不处理共尾度 μ 本身，也不声称 μ⁺ 满足全局 AP。

### 两种可逼近性理想表述的比较

`ApproachIdeal` 按 [Shelah, Sh:420, Definition 1.1 与 Observation 1.2](https://shelah.logic.at/files/198290/420.pdf#page=3) 处理每层少于 κ 个子集、点下序型严格小于该点的共尾列。`SmallLevels.fill` 使 club 上的供应扩展到所需的全部奇异极限点；`SmallLevels.single` 先按原行的序型作共尾抽稀，再统一编码，得到单列、最小序型的定义。
`shelahSmall_iff` 在任意不可数正则 κ 上保留另一个必要条件：集合内的正则点必须非驻。`shelahSmall_succ_iff` 说明在无限基数的后继这个条件自动成立。`stationary_shelahSmall` 把驻集构造直接送入上述原定义。

### 以破纪录的前缀编码构造相干行

`RecordPrefixes` 给 [Shelah, Sh:420, Claim 1.3(1)](https://shelah.logic.at/files/198290/420.pdf#page=3) 的后继点部分提供一种直接构造。先将清单中的每个有界集编码到严格高于它的后继点，且编码只依赖于该集合，而不依赖它在清单上出现的位置。沿共尾列保留前缀编码首次超过此前所有值的那些点：`PrefixCode.records_cut` 说明当前记录值就能确定此前的整行。`successorRows_of_list` 一次构造所有相干行，并在同一 club 上为原清单的每个可逼近点保留共尾性和最小序型。这里的行尚未取闭包，不要求在聚点处也相干。

### 非聚点相干刻画

`CoherentApproach` 中的 `shelahSmall_iff_system`证明 [Sh:420, Claim 1.3(1)](https://shelah.logic.at/files/198290/420.pdf#page=3) 的双向刻画。每一行是其下标以下的闭集，所有非聚点都是后继点，并且对每个非聚点 x ∈ C(z) 均有 C(x) = C(z) ∩ x。要求在所给集合与某 club 的交上 cf(z) < z，且 C(z) 在 z 共尾、序型为 cf(z)。这不是在聚点处相干的 square。
`closeRow_type` 证明取闭包后最小序型不变，包括可数共尾数。`IsApproachSystem.read_cut` 反向取截点之后的首个行成员，将任意真前缀放进更早的小层。

### 可逼近性理想的正规性与坏点

`NormalApproach` 将 [Sh:420, Claim 1.3(2)](https://shelah.logic.at/files/198290/420.pdf#page=3) 的原定义接入 `SetIdeal`。`shelahIdeal` 在每个不可数正则 κ 上包含非驻理想、对角并封闭且 κ-完备；不预设它是真理想。
对后继 μ⁺ 上因子为趋于 μ 的正则基数的任意尾尺度，`TailScale.shelahSmall_iff_ns_on_bad` 说明：限制在该尺度的坏点上，I[μ⁺] 与非驻理想相等。`positive_bad_of_transfer` 把代数反射产生的指定共尾度坏点集提升为 I[μ⁺] 正集。`bad_fiber_against_systems` 对给定退缩标记先固定一个纤维，再对任意相干逼近系统和任意 club 给出失败点。

### 修正 GCH 的向下稠密族

`RevisedDensity` 形式化 [Abraham–Magidor, Cardinal Arithmetic, (I.49)](https://www.winterschool.eu/files/3-Cardinal_Arithmetic.pdf#page=79) 的一般强极限形式。若 μ 是不可数强极限且 μ ≤ |X|，`revised_density` 给出同一阈值 σ < μ：每个 κ < μ 且 cf κ ≥ σ 都有大小恰好 |X| 的 P ⊆ [X]^κ，使每个 κ 元子集包含某个 P 成员。这里用的是 **精确并**，而非仅覆盖；不要求 κ 正则。由此可任选一个足够大的不可数正则指数（`regular_density`），沿嵌入下拉见证（`DenseSubsets.transfer`），并对每个相同范围的 κ，界定两两交均小于 κ 的 κ 元集族的大小不超过 |X|（`revised_ad_bound`）。

### 断点编码与自指对角交

`BoundedGuesses` 从 [Abraham–Magidor, §8.3](https://www.winterschool.eu/files/3-Cardinal_Arithmetic.pdf#page=80) 证明中分离出两项工具。对无限 λ，`cutBook_iff_gch` 把 2^λ = λ⁺ 等价地写成 λ⁺ 上存在断点编码；标签同时记录断点和初段，即使初段不变，断点不同也有不同标签。一般的 `self_diagonal_club` 允许每个位置选用的 club 依赖最终 club 在此处以前的迹；`CutBook.closed_club` 在任给 club 内得到同一个 C，对 C 上每个点，以下所有断点处 A 和 **C 自身** 的初段标签均已出现。

### 修正 GCH 与菱形原则

`RevisedDiamond` 中的 `diamond_iff_gch_above_beth_omega`证明 [Abraham–Magidor, Theorem 8.21](https://www.winterschool.eu/files/3-Cardinal_Arithmetic.pdf#page=80)：λ ≥ ℶ_ω 时，λ⁺ 上的 ◇ 等价于 2^λ = λ⁺。不需要 λ 正则或 λ^ω = λ。

更强的 `revised_diamond_plus` 从不可数强极限 μ ≤ λ 与 2^λ = λ⁺ 给出一个 σ < μ 和 **一份** ◇⁺ 列表，定义域为 λ⁺ 上共尾度落在 [σ, μ) 的所有点。对每个目标 A，得到同一个 club C，域内 C 上的每个点同时猜中 A 和 C 的初段。在 x 处，对一条序型恰好 cf x 的共尾列编码，取标签集内一个大小 cf x 的稠密族成员，其断点仍共尾，故解码的并恰为所求初段。`revised_diamond_all` 再调用 Kunen 对角论证，给出该域每个驻子集上的普通 ◇；并不声称每个共尾度都在该域中。

### 小支撑赋色的延拓

`ExtensionColours` 证明 [Abraham–Magidor, Theorem 8.29 与 Lemma 8.26](https://www.winterschool.eu/files/3-Cardinal_Arithmetic.pdf#page=84)。若 μ 无限、μ^θ = μ 且 |X| ≤ 2^μ，`engelking_karlowicz` 构造 μ 个 X → μ 的全函数，使每个大小 ≤ θ 的部分赋色都被其中一个延拓。无需 θ 或 μ 正则。对良序 X，`common_support_colours` 用 μ 色给大小 ≤ θ 的支撑赋色；同色则存在逐点固定交集的序同构。`common_value_colours` 是允许序列含重复值的版本：若同色的两列在 i、j 处取值相等，则它们在 i 和 j 两处逐项相等。

### 由分层赋色给出全局相容赋色

`RankedLinks` 将 [Abraham–Magidor, Lemma 8.25 与 Corollary 8.27](https://www.winterschool.eu/files/3-Cardinal_Arithmetic.pdf#page=81) 的下降论证改为一般预序上的小闭包证明。约定越小越强。若秩 i 以前的条件 z 与 x 不相容，`Screen` 要求可从一张小表中找到放宽 x 的较早条件 a，仍与 z 不相容。另要求相容两条件有秩不超过两者最大秩的共同加强。

`ranked_links`：若秩集良序且大小 ≤ 2^μ、μ^θ = μ、每张表大小 ≤ θ、每一秩可用 μ 色赋色使同色相容（μ、θ 无限），则整个预序也有这样的 μ 色赋色。用 `small_binary_closure` 在每点周围构造小行，记录行内两种比较、局部颜色和共同秩标签。若有最小秩的不相容对应项，两次取表中见证会给出更早的反例。此定理未预设 ccc 自动提供这些小表。

### 主滤子的迹基

`TraceBases` 提取 [Abraham–Magidor, Definition 8.24 与 Lemma 8.28](https://www.winterschool.eu/files/3-Cardinal_Arithmetic.pdf#page=83) 中的布尔代数论证。`MeetRich D σ` 要求 D 的每个 σ 元子集含有 σ 元子集 P，且 P 的所有子集的交都在 D 内。若完备布尔代数不含大小 σ 的正元反链，则每个主滤子在 D 上的迹有大小 ≤ 2^{<σ} 的向下共尾基（`MeetRich.trace`）。否则沿 σ 步递归避开已有项的所有可用小交，抽出 P 后，各步差集构成禁用的反链。`trace_of_chain` 进一步给出任意递增链之并的迹基；共尾度 ≤ σ 时改取一族共尾阶段的基的并，不假定小共尾极限仍满足 `MeetRich`。

### 同一指数与小阶段

`UniformDensity` 对 [Abraham–Magidor, §8.3 的 8.28 前后构造](https://www.winterschool.eu/files/3-Cardinal_Arithmetic.pdf#page=83) 给出不依赖初等子模型的实现。若 μ 为不可数强极限且 μ < cf λ，`density_below` 给出同一个不可数正则 σ < μ，使每个 |X| < λ 均有大小 < λ 的 [X]^σ 向下稠密族。证明若每个候选指数都失败，就把反例放在一个大小仍 < λ 的不交并中，对它施用一次修正 GCH 再沿嵌入下拉。

`rich_stages` 在任意完备布尔代数中把任给的 < λ 元集扩成仍小于 λ 的阶段，封闭于二元交与补，且满足 `MeetRich`。沿 σ⁺ 步将稠密族的所有子交加入下一阶段；每个 σ 元子集都已在较早阶段出现。未假定 λ 正则，亦不要求完整布尔代数本身的大小有界。

### 布尔阶段的联结

`BooleanLayers` 的 `LinkedOn D μ` 只给 D 的非零元施加同色相交要求。`linked_layers` 为 [Abraham–Magidor, Corollary 8.27](https://www.winterschool.eu/files/3-Cardinal_Arithmetic.pdf#page=82) 的集合版本：对良序递增的布尔阶段，在每个严格前段的并上有大小 ≤ θ 的主滤子迹基，且每阶段 μ-linked、μ^θ = μ、阶段数 ≤ 2^μ（μ、θ 无限），则全并 μ-linked。按首次出现赋秩，对不相交的较早元素 z，从 z 的补下选一个迹基元素得到 `Screen`；二元交提供有界秩的共同加强。`linked_rich_layers` 改从每阶段 `MeetRich` 与环境的链条件取得这些迹基，不预设极限阶段的闭性。

### 修订 GCH 推出 ccc 布尔代数的联结分解

文件 `CCCLinked` 的 `PCF.ccc_linked`对应 [Shelah, Sh:575, Theorem 8.1(1)](https://arxiv.org/pdf/math/9508221#page=60) 和 [Abraham–Magidor, Thm 8.23](https://www.winterschool.eu/files/3-Cardinal_Arithmetic.pdf#page=80)：μ 无限且 μ^{<ℶ_ω} = μ，任意大小 ≤ 2^μ 的 ccc 布尔代数的非零元可用 μ 色联结。布尔代数本身无需完备。`linked_of_revised` 先在任意完备代数上对给定小子集按大小归纳，余终度 ≤ μ 时分段合并，否则由 `rich_stages` 在统一指数 σ 上生成小阶段，用 θ = 2^σ 应用 `linked_rich_layers`。这里 ℶ_ω 可换成任意不可数强极限 τ，须相应满足 μ^{<τ} = μ。`ccc_colour` 经正则锥映射把结论传给任意 ccc 预序的 ≤ 2^μ 个指定条件，不要求不同条件由不同锥表示或完备化的大小界。

### 无大小限制的 Knaster 推论

`RevisedKnaster` 的 `ccc_knaster` 对应 [Sh:575, Thm 8.1(2)](https://arxiv.org/pdf/math/9508221#page=60)：仍设 μ 无限且 μ^{<ℶ_ω} = μ，若 μ < λ ≤ 2^μ 且 λ 正则，则任意 ccc 布尔代数的每个大小 λ 的非零元集合都包含大小 λ 的联结子集。这里没有对整个代数的大小限制。

`revised_knaster_family` 和 `revised_knaster_product` 允许把 ℶ_ω 换成任意不可数强极限 τ（相应有 μ^{<τ} = μ）、λ 换成满足 μ < cf λ 且 λ ≤ 2^μ 的奇异基数，并允许同时处理少于 τ 个 ccc 预序：将每个投影的颜色合成一个元组，再取有 λ 个指标的同色纤维。允许坐标重复，也不假设整个直积是 ccc。

### 共尾度以下的统一尾段

`density_tail` 将 `density_below` 的一个正则指数提升为共用的尾段：设 μ 为不可数强极限，μ < cf L；有同一个 σ ∈ (ω,μ)，使得每个 κ < μ 满足 cf κ ≥ σ 时、对每个大小 < L 的 X，都有大小 < L 的 [X]^κ 向下稠密族。反设每个截点都有某个后续 κ 和 X 失败，将对应空间取不交并后对它应用一次 `revised_density`。`density_above` 和 `rich_stages_above` 允许把所选正则指数推到预先指定的任何 κ < μ 以上，适合 [Sh:575 §8](https://arxiv.org/pdf/math/9508221#page=65) 的较高链条件应用；原单指数接口不变。

### 高阶链条件

`ChainKnaster` 的 `chain_consequences` 对应 [Shelah, Sh:575, Main Conclusion 8.6](https://arxiv.org/pdf/math/9508221#page=65)。令 τ = ℶ_ω(κ) 为从 κ 反复取幂集基数的 ω 步上确界，`bethOmegaAbove` 证明它是严格大于 κ 的最小强极限。设 κ、μ 无限，μ^τ = μ，布尔代数每个互不相交的非零元族都小于 κ。若 |B| ≤ 2^μ 则其非零元可分为 μ 个联结族；无论 B 多大，对 μ < λ ≤ 2^μ 的正则 λ 都有 λ-Knaster 性质。

`linked_with_chain` 把 #131 的归纳推广到 κ < τ：高共尾度时用 `rich_stages_above` 选择 σ > κ。通过 `positive_completion_cc` 转回不要求完备的布尔代数。实际上 `chain_linked`、`chain_knaster` 只需 μ^{<τ} = μ，不用 κ 正则，后者只需 μ < cf λ。这里不把其他链条件逆命题、独立性结论计作已证。

### 谱中不存在长自由序列

`FreeSpectrum` 中的 `spectrum_no_long_free`是 [Abraham–Magidor, *Cardinal Arithmetic*, 定理 6.4](https://www.winterschool.eu/files/3-Cardinal_Arithmetic.pdf#page=64) 的带指标版本。κ 无限，|I| ≤ κ，所有 aᵢ 都是大于 κ 的正则基数。对任意 κ⁺ 长的序列 bₓ ∈ pcf(a)，必有某个 x，使得前段 {bᵧ : y < x} 的谱含有某个 ≥ bₓ 的基数。无需预设序列单射，也不要求 pcf(a) 本身渐进。严格递增枚举给出通常的集合表述。

证明先用 `spectrum_thinning_high`：在 δ 正则、ℵ₁ < δ、|I| 和总行数均 < δ < min a 时，按单次比较成功的每个坐标取一行，所得 ≤ |I| 行的谱就上界支配所有行标号。失败时把原乘积限制在失败那一行的超滤大支集，再将阻碍提升回原乘积；这一步不假设所有行共用超滤。取 δ = κ⁺⁺，分开 κ⁺、κ⁺⁺ 两个低值，在严格递增的行序列中越过取出的短行集便得到矛盾。

### 任意渐进子谱上的定位

`spectrum_localization` 对应 [Abraham–Magidor, *Cardinal Arithmetic*, 定理 6.6](https://www.winterschool.eu/files/3-Cardinal_Arithmetic.pdf#page=65)：设 a 为渐进正则族，b 为取值于 pcf(a) 的渐进族，则每个 τ ∈ pcf(b) 均可在至多 |I| 个 b 坐标上实现。这里 I 为 a 的指标集，取通常无重复的集合枚举即得到 |A| 界。`OnSupport.localize` 把外层渐进性局限到所考察的支集；`possible_of_progressive` 因此证明 pcf(b) ⊆ pcf(a)，不再要求 |X| < min a。两层各自渐进即可，无需假设整个 pcf(a) 渐进，也无需 SSH。

证明让 `SmallOn` 记录在 ≤ κ 个坐标上实现的标签。先证这类标签对 ≤ κ 长的谱复合封闭；否则若无最大元，可逐步越过前段谱的最大值，违反不存在 κ⁺ 长自由序列。`smallOn_maximum` 这一步不要求整个 b 渐进。随后在 b 渐进时，若有更高的标签，从当前支集删掉小谱最大元的生成元，高标签仍在而小谱最大元严格下降，矛盾。最后在目标标签自己的生成元上应用此结论；有限 I 用有限值域单独处理。

### 指定后继因子上的 club 表示

`ClubRepresentation` 给出 [Abraham–Magidor, 定理 2.23 与习题 4.17](https://www.winterschool.eu/files/3-Cardinal_Arithmetic.pdf#page=44) 的指定序列形式。μ 奇异，κ 不可数正则，沿 κ 取 cᵢ ≥ κ，使后继因子 cᵢ⁺ 在 μ 下方且按尾趋于 μ；在极限下标 j 仅要求 cⱼ ≤ supᵢ<ⱼ cᵢ。`club_representation` 给出同一个 club C，使这些原后继因子限制到 C 后，最大可能共尾度恰为 μ⁺，模 J<μ 的真共尾度也是 μ⁺，且有长 μ⁺ 的尾尺度。这里不是把任意非有界子列称为 club。

先在尾理想上取得正则共尾度剖面。对角交和连续性使它在一个 club 上逐项等于原后继因子。将理想局限到该 club 后，`tcf_of_eventual_eq` 移送真共尾度，`club_in_succ_generator` 再把 club 缩到 μ⁺ 的生成元内。只有此时才能控制所有子集的谱上界，最后用 μ 奇异消去 J<μ⁺ 与 J<μ 的差别。

### 不预设剖面的奇异基数表示

`ContinuousResponses` 的 `continuous_responses` 在极限基数 L 以下递归；每步响应可以依赖整个闭前段。
长度可等于 cf L，只有真初段需要严格小于 cf L。后继步越过响应，在严格极限点精确取上确界。
`cardinal_club_image` 证明连续严格递增共尾基数列把指标 club 送到初始序数本身的 club。

`singular_club_representation` 只要求 μ 奇异及 cf μ > ℵ₀。取上述递归的响应为一条共尾列，
应用 `club_representation`，在同一 club 的后继基数上同时得到最大可能共尾度 μ⁺、
模低因子理想的真共尾度 μ⁺ 和通常尾序尺度。指标 club 和 μ 内实际的 club 均显式给出。
参见 Abraham–Magidor, [Cardinal Arithmetic](https://www.winterschool.eu/files/3-Cardinal_Arithmetic.pdf),
2.23 与 Exercise 4.17。未将不可数共尾度条件删去。

### 任意渐进谱的后继缺口

`LadderBounds` 分离 Abraham–Magidor, [Cardinal Arithmetic](https://www.winterschool.eu/files/3-Cardinal_Arithmetic.pdf#page=66),
Theorem 7.1 的递归和反证，不在这一步要求原正则因子构成区间。

* `ladder_spectrum_bounds` 同时预见任意 τ 条梯子。递归时只越过低于 L 的前段乘积共尾度；
  得到表示 club 以后，落在 club 上的每条梯子、每个闭前段都自动满足该界。
  通过子乘积的最大可能共尾度控制前段的**所有**可能共尾度，空前段无需假定非空。
* `spectrum_successor_gap`：设 |I| ≤ κ < min a，κ 无穷，L 为极限基数，
  cf L > κ⁺³。对每个 κ⁺³ ≤ ρ < L，存在 ρ ≤ γ < L 使 γ⁺ 不在 pcf(a)。
  用 κ⁺³ 上长度 κ⁺ 的猜测梯子，取其后继指标；
  任一指标的所有前项都在该指标之前的闭前段内，因而与 `spectrum_no_long_free` 矛盾。
  这里尚不借用正则区间的无孔性。

### 渐进正则区间的完整无孔性

`RegularInterval` 只要求两个坐标间的每个正则基数仍在值域中。
`RegularInterval.no_holes` 是 Abraham–Magidor, [Cardinal Arithmetic](https://www.winterschool.eu/files/3-Cardinal_Arithmetic.pdf#page=35),
Theorem 3.9：若 |I| < min a 且 a 为正则区间，则 pcf(a) 为正则区间。
和 `no_holes_indexed` 不同，目标无需大于 2^|I|，也不要求 I 无穷。

`RegularInterval.complete_iff` 刻画任意 σ 的完整谱：恰为原坐标和从每个严格聚点 μ
得到的 Γ(|I|⁺,σ) 表示的并。反向先把见证理想限制在某个原坐标以上，
再以区间性将各标签送回原积，保留同一完备度。
`RegularInterval.complete_no_holes` 因而给出任意 σ-完备理想版本，不以 SSH 为前提。

### 渐进正则区间的四次后继界

`IntervalSize` 给出 Abraham–Magidor, [Cardinal Arithmetic](https://www.winterschool.eu/files/3-Cardinal_Arithmetic.pdf#page=66),
Theorem 7.1。设 |I| < min a，A = range a 为正则区间；
`RegularInterval.spectrum_size_lt_range` 直接对两个基数集计数：|pcf(A)| < |A|⁺⁴。
即使 a 有重复坐标，右侧也只数不同标签；`spectrum_size_lt` 另给按 |I| 计的版本。
有限情形由 `spectrum_eq_range_of_finite` 单独处理。

`RegularInterval.label_lt` 给出定量形式：如果 |I| ≤ κ < min a，κ 无穷，且某一因子 ≤ ℵ_ξ，
则每个可能共尾度都小于 ℵ_(ξ + ord(κ⁺⁴))。把后继缺口和无孔性应用于同一个因子族；
为得到严格的基数界，再利用谱中实际存在最大元，将整个谱注入长度严格小于 ord(κ⁺⁴) 的初段。
不设 CH、SSH、幂集上界或 |pcf(A)| < min A。

### 四次后继的基数算术应用

`FourthSuccessor` 形式化 Abraham–Magidor, [Cardinal Arithmetic](https://www.winterschool.eu/files/3-Cardinal_Arithmetic.pdf#page=68),
Theorems 7.2–7.3。以下 κ⁺⁴ 的下标均指其初始序数。

* `full_aleph_interval` 取 (κ,ℵ_δ) 中的**所有**正则基数；并非只取后继基数。
  `fixedSets_fourth` 对奇异 |X| = ℵ_δ、ℵ₀ ≤ κ、|δ| ≤ κ < |X|，
  给出 cof([X]^κ,⊆) < ℵ_(κ⁺⁴)，其中集合大小恰为 κ。
  `aleph_fourth_cof` 即 κ = |δ| 的原式，不含连续统大小假设。
* `power_fourth_iff`：对任何 ℵ₀ ≤ θ ≤ κ，|X|^θ < ℵ_(κ⁺⁴) 当且仅当 κ^θ < ℵ_(κ⁺⁴)。
  `aleph_fourth_power` 由极限 δ 及 |δ|^cf(δ) < ℵ_δ 直接推出 (ℵ_δ)^cf(δ) < ℵ_(|δ|⁺⁴)；
  `aleph_fourth_strong_limit` 给非不动点奇异强极限的幂集版本。
* `aleph_omega_fourth_cof` 无条件给 cof([ℵ_ω]^ω,⊆) < ℵ_(ω₄)；
  `aleph_omega_fourth_power_iff` 给 (ℵ_ω)^ω < ℵ_(ω₄) 当且仅当 2^ω < ℵ_(ω₄)。
  不把前者与含有连续统项的后者混同。

### 模理想两两不同的乘积族

见 Abraham–Magidor, [Cardinal Arithmetic](https://www.winterschool.eu/files/3-Cardinal_Arithmetic.pdf#page=75),
§8.1，8.11–8.12。`disagreementNumber J A` 是一般依赖乘积上 T⁰_D 的上确界版本，D 是 J 的对偶。
`ProductSeparated` 要求两行的**相等集属于 J**；`PositiveReader` 要求每个乘积元素
与某行的相等集不属于 J。二者合在一起等价于按包含极大。

* `PositiveReader.bound` 把任一两两不同族编码入读出行与相等集的积。有限指标另有不带幂集因子的界。
  因此当 2^|I| < T⁰_D 时，`maximal_size_of_power_lt` 给出每个极大族的精确大小；
  `separated_realization` 同时给出达到上确界并读出全积的见证。
* `chain_le_disagreementNumber` 适用于任意逐坐标偏序上的模理想逐点严格链。
  `tcf_le_disagreementNumber` 先把正则因子原商序的尺度改为模 J 逐点严格链；不把商序不对称性当成该链。

### 在指定基数处截取乘积

`DisagreementCut` 证明 Abraham–Magidor《Cardinal Arithmetic》§8.1 引理 8.13。
设 J 为 I 上的真理想，对少于 σ 个集合的并封闭，ℵ₀ < σ。
若 2^|I| < L ≤ T_J(f)，则 `ordinal_disagreement_cut` 给出逐点
0 < bᵢ ≤ fᵢ 且 T_J(b) = L 的序数列。无需 L 正则。任意同宇宙类型族也有
对应的基数版本 `exists_disagreement_cut`，不要求因子正则或 J 为超滤子的对偶。

证明把 `Diverse` / `Sparse` 与实际初段乘积互译；模 J 合法的行逐点修正，
不把正集误当成余大集。无限指标情形在原上界以下作良基极小化，
用 `greedy_color` 与二元 Erdős–Rado 得到 2^|I| 的反链界；
原有的强极限版 `minimal_diverse` 复用同一递降引理，签名不变。
有限指标情形单独在非小单点上比较。此处截取的是两两不同数，不是
原理想下的真共尾度，也不要求截取后的每个序数都是极限序数。

### 可变预算的正集盒覆盖

`ProductBoxes` 给出 Abraham–Magidor《Cardinal Arithmetic》8.14–8.18。
设 σ 正则，|I| < σ ≤ θ < |X|，对每个 r < σ 有 r^|I| < σ。
若 T_J(A) = |X| 且每个因子 Aᵢ 都有大小至多 |Aᵢ| 的 θ 块覆盖
（每个大小 ≤ θ 的目标只用 < σ 块），则 `product_boxes`
为 X 上同样的目标给出块大小至多 θ^|I| 的覆盖。每次先固定目标，
再用 σ 的正则性统一此次的局部预算；不要求一个全局 r < σ。
这里 J 只需是真理想，不要求可数完备；各因子不需要正则。

在 θ^|I| = θ 时，`covSize_of_disagreement` 证明
cov(|X|, θ⁺, θ⁺, σ) = |X|，对应原书的 |X|⟨σ,θ⟩；
`cover_iff_exact_size` 把目标和块都改写为大小恰为 θ。
若还有 2^θ ≤ |X|，`exact_of_disagreement` 才进一步给出精确并。
原 `box_cover` 与 `CoverBound.trim` 现在是通用预算版的推论，旧签名不变。

### 奇异强极限处的盒覆盖与精确并

`SingularProductBoxes` 证明 Abraham–Magidor 8.19，保留
|I| < σ = cf σ < θ < |X|、θ 为强极限、cf θ < σ、
每个 r < σ 都有 r^|I| < σ，以及 T_J(A) = |X|。
`singular_product_boxes` 的局部输入是大小至少 θ 的因子各自具有
大小至多 |Aᵢ| 的 θ 块覆盖；也允许大小至多 σ 的小因子。
`covSize_of_singular_disagreement` 从每个因子的覆盖数等于其大小
直接得到全局覆盖数等式和精确并；大小不足 θ 的因子若满足此等式则至多为单点。

`StrictCoverBound.shrink_limit`、`include_limit` 分别处理块和目标。
切开 θ 大小的块后，每一块的幂集都可负担；`CoverBound.exact_below`
保留原预算，为所有较小参数提供精确并。逐个较小目标使用
`product_boxes`，只需 r^|I| < θ（r < θ），不需要 r^|I| = r。
最后再按 cf θ 合并，以 σ 的正则性保证仍只用 < σ 块。
这里不假设 θ^|I| = θ 或 2^θ ≤ |X|。

### 奇异强极限端点的二参数修订幂

对应 Abraham–Magidor《Cardinal Arithmetic》定义 8.2、定理 8.20。
`exactRevisedPower L σ θ` 是 L 上使每个大小 ≤ θ 的集合都是 < σ 个成员
**精确并**的最小基族大小，基族成员大小也 ≤ θ。它与只要求覆盖的
`covSize (Point L) θ θ σ` 不等同：若 θ 为强极限、cf θ < σ 正则、
θ ≤ L，`exactRevisedPower_low_cof` 给出精确式 max L (covSize …)；
L = θ 时两者分别为 θ、1。若 θ 无限且 2^θ ≤ L，二者相等，取 σ = θ
即与早期 `revisedPower` 对齐。

`revised_gch_endpoint` 从已有的 `uniform_covers` 取得单一正则阈值
cf θ < σ < θ，使每个 ρ ≥ σ 和 1 ≤ κ ≤ θ 都满足 L^[ρ,κ] = L；
假设仅为 θ 奇异强极限和 θ ≤ L。先取 θ 以下所有覆盖族的并，再按
cf θ 切分 θ 大小的目标并收缩块；端点 κ = θ 不要求 θ^cf θ = θ。

### 小乘积判据与严格修订幂

对应 Abraham–Magidor《Cardinal Arithmetic》定理 8.8、推论 8.10，同时给出逆向。
`SmallProductTest L θ σ M` 对每个 [θ,L) 中、大小 < θ 的正则基数集
检验其所有 σ-完备可能共尾度 ≤ M。`strictExactRevisedPower L σ θ` 对
成员和目标都取 **< θ**，并要求目标是 **< σ** 个成员的精确并；
`strictExactRevisedPower_succ` 将后继截点改写成含端点的修订幂。

设 L > θ > σ > ℵ₀，σ 正则，所有 r < θ 满足 2^r ≤ L。
θ 正则时，`strictExactRevisedPower_eq_iff` 给出上述乘积判据（M = L）
与 L^[σ,<θ] = L 的等价；cf θ < σ 时，`exactRevisedPower_eq_iff`
给出同一判据与 L^[σ,θ] = L 的等价。反向对重复坐标及等于 L 的因子也成立。
正向将表示切到测试区间，较低表示由各个 2^r 支付，不需要 2^θ ≤ L；
低共尾度时才用少于 σ 个真小目标补上端点。

### 少于 σ 行的联合共尾度与阈值理想

对应 Abraham–Magidor《Cardinal Arithmetic》定理 8.5–8.6 和推论 8.7。
`JointlyCofinal` 要求每个目标都由少于 σ 行在每个坐标上**严格**超过；
允许不同坐标使用不同的已选行。对 progressive 正则族和正则 σ，
`jointCofinality_eq` 证明这种行族的最小基数就是 σ-完备谱的上确界。
在少于 σ 个支撑之并上，`jointCofinality_iUnion` 精确给出各支撑联合共尾度
的上确界，支撑可交叠；空支撑的值为零。

`completion_small_iff_joint_lt` 将阈值 L 以下理想的 σ-完备化刻画为限制积
的联合共尾度 < L，条件为 σ ≤ cf L。阈值取 L⁺ 时，
`completion_small_iff_joint_le` 给出 ≤ L 的刻画，不要求 L 的共尾度。
`smallProductTest_iff_joint` 可直接把前述修订幂判据改写成联合共尾度判据。

### 从驻集上的局部覆盖反射到一个全局块

[Matet, *Large cardinals and covering numbers*, Proposition 3.3](https://www.impan.pl/shop/publication/transaction/download/product/89145#page=9)
（推广 Liu 的 κ = ℵ₀ 情形）。令 μ 奇异、σ = cf μ > κ ≥ ℵ₀，取上升连续共尾列 cᵢ < μ，
σ ≤ cᵢ。若在驻多满足 cf i ≥ κ 的 i 上有 cov(cᵢ,cᵢ,σ,κ) ≤ cᵢ⁺，
`stationary_cover_eq` 给出 **cov(μ,μ,σ⁺,2) = μ⁺**。局部目标严格小于 σ，用 < κ 个块；
全局目标允许等于 σ，只用一个大小严格小于 μ 的块。证明不使用 κ 的正则性或 SSH。

- `prefix_filtration`、`StrictCoverBound.local_envelopes` 同时限制局部前缀的成员编号和成员大小。
- `stationary_cover_bound` 在 `club_representation` 给出的闭无界集上取逐点共尾族，
  对所有较早层遗漏的点作对角闭包得到单块。下界由 μ⁺ 的表示给出。
- 这里 σ 不可数；这不处理 cf μ = ℵ₀ 的 aleph 不动点。

### 两个序数闭包只比较共同的正则坐标

参考 [Shelah Sh:430, Claim 1.1（印刷页 65 引 Sh:400, 5.1A(1)）](https://shelah.logic.at/files/198316/430.pdf#page=7)
的闭包比较步骤。`cofinalTable_exists` 在每个 μ 上构造一张二元表：
对角元是 y 的共尾数取初始序数，两个三角区分别选取和解读共尾列下标。
`cofAnchor_key` 给 μ 以下每个正则基数唯一的固定标签。

`CofinalTable.compare` 证明两个对表封闭的集合 M、N 只需在共同的大正则标签 y 处
让 M ∩ N 在 M ∩ y 中共尾，再包含底段，就有每个共同点以下的 M 都进入 N；
若交集还在 μ 中共尾，`CofinalTable.subset` 给出 M ⊆ N。
与 `hull_comparison` 的逐点要求不同，不需要在所有正则坐标上同时读值。
这是序数闭包版比较引理；没有假设初等子模型，也没有形式化整个 Sh:430 Claim 1.1。

### 稀疏坐标与单块覆盖

`SparseCuts` 将 Sh:430 Claim 1.1 的共享正则坐标比较与 Abraham–Magidor §5
的切点读码结合。令 θ≥ℵ₀，θ<μ，坐标穷尽 (θ⁺, μ] 的正则基数；
**不要求**整个坐标集小于最小因子。若有一个码本 V，能在长度 θ⁺ 的每次历史中
对动态请求的每一个 ≤θ 支撑精确读出同一终切点，则
`AdaptiveCuts.sparse_blocks` 每码只产生一个至多 θ⁺ 大的块，覆盖所有 ≤θ 子集。
证明只向闭包中已到达的正则坐标添加路径；先在完整历史中求共同上界，
再缩至含目标和这些比较值的 θ 大子闭包，才请求读码。
`AdaptiveCuts.sparse_cover` 将块细化为 θ 大：若 θ<L 且 #V≤L，
则 cof([μ]^{≤θ}, ⊆)≤L。本项不把逐预定支撑的余终性当成自适应读码，
也未从 SSH 无条件推出所需码本。

### 自适应读码的局部拼接与反向刻画

`CharacteristicCover` 保留原入口，并将原证明中实际得到的最大谱标号
`cutReading_with_maxima` 与仅在小支撑上要求下降的
`SmallCutReading.adaptive` 单列出来。
`SparseReading` 的 `adaptive_of_atlas`
允许非渐进的整族：小支撑只要能嵌入某张渐进图，且图数和各图的谱均不超过 L 即可。
余支撑切换到另一张图时，用 `onSupport_image_local` 把最大标号送回旧图；
这一步不要求各图的生成元或尺度相互相容。
`CoverBound.adaptive` 从单块覆盖同时构造图及其谱界。
由 `sparse_cuts_iff`，坐标穷尽 (θ⁺, μ] 的正则基数、总数 ≤μ、非空，
ℵ₀≤θ<min(μ,L) 时，大小 ≤L 的自适应码本恰好等价于
cof([μ]^{≤θ}, ⊆)≤L。这里不将逐个小支撑的谱界误充为全体自适应码本。

### 局部比较指标与共享尾行

`LocalCutReading.adaptive` 把行的**比较起点**和用于终止递归的**秩**与行长分开：
相同一行在不同支撑上可有不同的比较起点；历史中的切点也可按支撑分别生成。
码本仍只按原行计费，不按支撑总数计费。原 `SmallCutReading` 的接口不变。
`UniformRows` 在正则区间上取支撑标签的实际上确界作秩（ν 与 ν⁺ 对应的行均可能长 ν⁺）。
`SparseTail a δ ν d` 要求同一行 d 在每个 <δ 的支撑上最终模有界标签严格支配；
不要求 d 在全乘积上余终或自身递增。由 `cover_of_sparse_tails`，
θ⁺<ν≤μ、cf ν≤θ 的每个奇异 ν 只需提供一条这样的行（δ=θ⁺），
即可得 cof([μ]^{≤θ},⊆)≤μ⁺。该归约把共享一行与各支撑独立取尺度严格区分。

### 单次稀疏支配

`SparseDominating` 的量词是先固定整个函数族 D，再对每个 <δ 的支撑及每个输入，
取 D 中**一个**函数在该支撑上模 ν 以下有界标签严格支配。
`SparseDominating.to_increasing` 由奇异 ν 的 ν⁺ 定向性将 |D|≤ν⁺ 的证人排成
模有界严格递增、在每个小支撑上最终支配的同一行；不缩坐标集。
`StrictCoverBound.sparse_dominating` 允许覆盖块的大小在 ν 下无界，
例外阈值只取这一次所用块的大小。
`sparse_domination_iff` 给出奇异 μ 处的精确剩余条件：
若 θ⁺ 与 μ 之间各共尾度 ≤θ 的奇异 ν 有 cov(ν,ν,θ⁺,2)≤ν⁺，
则在正则区间 (θ⁺,μ] 上有 ≤μ⁺ 个函数给出上述单次支配（δ=θ⁺）
当且仅当 cof([μ]^{≤θ},⊆)≤μ⁺。

### 小支集超积的一致余终性

`CountableDomination` 的 `SparseUniversal a δ μ d` 先固定 d，再遍历所有含一小于 δ 的支集、且标签趋于 μ 的超滤。等价的有限子覆盖判据是：逐个支集 S 和输入 v，有限多个行在 S 上除去有界标签后逐点覆盖 v。正向把一个失败支集加到有界理想的对偶滤子中，再一次延拓成败坏所有行的超滤；反向用超滤在有限并中的选择性。对无限行数取逐点有限最大，不增加基数，即得 `SparseDominating`。

在 SSH 下，只要支集上的标签全比支集大且所有标签正则、小于 μ，`ShelahStrong.sparse_tcf_iff` 把该超滤趋于奇异 μ 的条件精确换成真余终数 μ⁺。环境指标不必渐进。这个结论鉴别应测试哪些超积，不断言一列共享的余终函数已经存在。

### SSH 剩余问题的超积刻画

`FixedUniversality` 给出与单块覆盖公式等价的纯乘积任务 `FixedPointUniform M`。在 M 以下（含端点）仅测试余终数为 ω 的 aleph 不动点 μ；标签为小于 μ 的不可数正则数，指标数可达 μ。要求存在同一 μ⁺ 长的族，对每个由可数支集承载、真余终数为 μ⁺ 的超积都余终。`ShelahStrong.fixed_uniform_iff` 从覆盖生成这样的共享族；反向取全正则区间，先由有限并紧性还原稀疏支配，再用良基归纳支付每个较小奇异数的变块覆盖，最后在本级恢复单个可数块。`ShelahStrong.uniform_reduction` 由此得到与任意无限块长的整体公式的精确等价。逐个超积选各自的尺度不够；这里未证共享族的无条件存在。

### 指定支集表能同步到什么程度

`SparseObstructions` 在 SSH 下处理任意不超过 μ⁺ 个已指定支集，每个大小小于 μ，不要求有共同的小上界。对任意取小于奇异 μ 的正则值的产品，`ShelahStrong.uniform_catalogue` 构造一条模标签有界理想严格递增的 μ⁺ 行序列，凡使标签趋向 μ 且含表中某支集为大的理想，其商中这同一列都余终。证明先把每个支集上的尺度提升，再通过模有界的有向性同步，未用环境渐进性。

`sparse_escape` 把剩余困难限制得更精确：若没有统一族，则任给上面的支集表和至多 μ⁺ 个函数，存在同一个小支集承载的超滤，避开表中所有支集且整批函数在该商中有严格上界。预先指定的支集表不能无条件改成所有可数支集。

### Eisworth 2026 §5：保留给定理想的乘积余终性

`ImageCofinality` 实现 [Covering numbers and pcf theory](https://arxiv.org/abs/2611.17157) 定义 5.1–5.3 和引理 5.4。`ExtendsImage A J` 允许任意非单射映射及其推前理想的扩张，非要求 J 本身就是推前。对每个渐进正则乘积，取少于 σ 行逐点严格压过目标，允许例外属于每个此类真 σ-完全理想；同一族必须先于理想选定。其最小大小正好是这些理想的真余终数谱上确界，空谱也成立。证明以 `residualIdeal` 在原理想上同时加入所有行的命中测试，经局部 PCF 仍保留原推前下界。这里尚不调用 §5 的覆盖数等式。

### Eisworth 2026 定理 3：覆盖数下界与理想的传递

`ImageCovering` 实现 `imageCov A X κ σ`：用大小至多 κ 的块，对原指标上的每个 X 值列选少于 σ 块，其并覆盖除 A 小集外的全部项。`ImageCoverBound.cofinal` 由每块在每个正则坐标上的严格界，得到同一个 Γ(A,σ) 余终族，故原式 (4) ≤ (1)，不要求整个正则区间渐进。

`ExtendsImage.restrict` 对任意正集限制保留“扩张某个像”的性质，像映射落在正集外的点一律送到正集中的同一个固定点；不假设原映射本来落在正集。`ImagePossible.map` 则沿标签保持且纤维小的映射传递同一个真余终数。

### 指定理想的伪幂与小乘积谱

`ImageRepresentations.lean` 对应 [Eisworth, §5](https://arxiv.org/pdf/2611.17157#page=18) 定义 5.5 及定理 3 的 (2)=(3)≤(4)。给定真理想 A（底集 Y），#Y ≤ κ < L，κ 无限，`imageSpectrum_eq` 计算区间 (κ,L] 中大小 ≤ κ 的正则基数集的允许真共尾度总上确界：L 加上所有 κ < ν ≤ L、σ ≤ cf ν ≤ #Y 的奇异 ν 的 `imagePP A ν σ` 的上确界。每次表示保留原 A 的像扩张要求和互异标签。复用 `extract_gamma_support` 抽出实际正支集，旧 `extract_gamma` 合同不变。`imageSpectrum_product_le` 允许全区间乘积本身不渐进。本模块不假定或推出覆盖细化的一般上界。

### 按指定理想覆盖：四个量完全相等

`ImageRefinement.lean` 给出 [Eisworth, §5, Theorem 3](https://arxiv.org/pdf/2611.17157#page=18) 的最后一步。设 A 为 Y 上 σ 完备真理想，ℵ₀ < σ ≤ #Y ≤ κ < #X，σ 正则。由 `imageCov_eq_spectrum`、`image_cov_pp`、`imageCov_eq_cofinality` 知，模 A 覆盖每个 g : Y → X 所需的最少小块数，等于小乘积谱总上确界、#X 加相应伪幂上确界、以及整个正则区间乘积的联合共尾度。示例利用 `full_aleph_interval` 实际构造互异标签并合并四式。

`listCover_of_reductions`、`listCover_of_products` 把原精确覆盖和模理想覆盖共用的下降封装为按请求选表的接口。每个结点可有不同例外，只在当前表所选出的 < σ 个结点上取并。`ImageCofinal.select` 先局部化到真正用到大胞腔的位置集，再作推前；小位置集可直接计入误差。原 `cover_of_reductions`、`cover_of_gamma` 的签名保留，无须假设空理想为真理想。

### 对角覆盖与正规闭包

`DiagonalCovering.lean` 对应 [Eisworth, §4，命题 4.2、定义 4.4](https://arxiv.org/pdf/2611.17157#page=12)。在不可数正则 κ 上，`IsNormalIdeal` 要求包含非驻集理想、对角并封闭，真性另列。`diagonalHull` 通过一列原族成员的对角并加非驻集误差，实际构造最小正规闭包；`normalHull` 是输入本身为理想时的特例，可能不真。`diagonalCover_iff_normal` 给任意系统（包括空系统）的全域对角覆盖判据；`diagonalCofinal_iff_normal` 推出被每个正规真理想判为无界等价于对角共尾。本处还未计算其最小势。

### 正规谱的生成元判据

`NormalSpectrum.lean` 证明 [Eisworth, §4，定义 4.4 后的等价性](https://arxiv.org/pdf/2611.17157#page=13)。固定 κ 上的渐进序列及任意 τ 生成元 B，`Generates.normalPossible_iff` 断言：存在给出真共尾度 τ 的正规真理想，当且仅当 B 不属于下阈值理想的正规闭包。反向恰用该闭包在 B 上的局部化，不替换成超滤商。一般的 `Generates.tcf_iff` 在任意渐进指标族、任一真理想上，给出 τ 正则且真共尾度为 τ 的充分必要条件（包含下阈值理想且集中到 B）。`NormalPossible.congr` 允许非驻集扰动，不声称任意重排也不变。

### 单列与多列的正规共尾度

`NormalCofinality.lean` 对应 [Eisworth, §4 引理 4.5 与 4.7](https://arxiv.org/pdf/2611.17157#page=14)。对不可数正则 κ、正则因子 aᵢ > κ 且 aᵢ > |I|，`normalCofinalOn_iff` 断言：能用一个大小 ≤ M 的截面族同时对所有指定的 p : κ → I 作对角共尾，当且仅当所有这些带重复的列 a ∘ p 的正规真共尾度都 ≤ M。证明保留正规局部化产生的真共尾度，再借同值的辅助超滤子作推前，并不要求超滤子正规。`diagonalCofinality_eq` 只测恒等映射；`normalCofinalityOn_eq` 取全部映射即同时版。`normalCofinalityOn_spec` 给非渐进大乘积上的最小值，不能直接在大乘积上套用上确界公式。

### 正规伪幂与原定义域上的奇异截点

`NormalPseudopowers.lean` 对应 [Eisworth, §4 定义 4.8 及定理 2 的 (2) = (3)](https://arxiv.org/pdf/2611.17157#page=14)。`NormalRep κ ν τ` 允许重复正则标签，给出 κ 上正规理想下趋于 ν 且真共尾度为 τ 的列。`NormalRep.cof_eq` 由表示推出 cf ν = κ。`tcf_thin` 为每个标签留一个坐标并记住推前映射；`NormalPossible.extract` 将正支撑拉回，在 κ 本身上局部化原正规理想，只在支撑外填值，并不要求推前保正规性。对不可数正则 κ < λ，`normalSpectrum_eq` 将大小至多 κ 的非空正则子集上的正规谱上确界算成 λ 加上 κ < ν ≤ λ、cf ν = κ 处的正规伪幂上确界。

### 对角覆盖的乘积下界

`DiagonalSpectrum.lean` 对应 [Eisworth, §4 定义 4.9 与定理 2 的 (2) ≤ (4) ≤ (1)](https://arxiv.org/pdf/2611.17157#page=15)。`DiagonalCoverBound` 使用大小**恰为** κ 的块，对每个 g : κ → X 选择一个 κ 长列，要求除去非驻集后每个位置 z 都由某个严格较早的块覆盖。`diagonalCoverBound_iff` 证明等价的正规理想判据，并以固定 κ 元集补齐所有小块。`DiagonalCoverBound.cofinal` 对每个块只取一个截面，统一服务所有拉回列。`normalSpectrum_product_le` 在整个正则区间的任意枚举上给出另一侧不等式，不假定整个区间渐进。

### 正规覆盖与伪幂的四项等式

`NormalCovPP.lean` 完成 [Eisworth, §4 定理 2](https://arxiv.org/pdf/2611.17157#page=15)。对不可数正则 κ < |X|，`diagonalCov_eq_spectrum`、`diagonal_cov_pp` 与 `diagonalCov_eq_cofinality` 分别将对角覆盖数等同于小正规谱的上确界、|X| 加正规伪幂上确界、整个正则区间乘积的正规共尾度。

上界由 `IsNormalIdeal.traces` 对任意状态转移系统逐层取对角交，再以可数完备性保留全部有限深度，得到对下标 z 以下全部转移封闭的状态集。`diagonalCover_of_reductions` 选其中含目标点的最小基数单元排除漏盖；`NormalCofinalOn.select` 对部分定义的坐标选择列取严格较早的截面，允许重复标签。整个构造不假定 κ 个 club 的通常交是 club。

### 正规伪幂与 SSH

`NormalArithmetic.lean` 将 [Eisworth 正规表示，定义4.8](https://arxiv.org/pdf/2611.17157#page=14) 接到原库的尾尺度与有界表示定理。这是应用，不是原文归属。奇异 μ、cf μ>ω，`normalPP_bounds` 给 μ⁺ ≤ pp_nor μ ≤ pp μ。在 cf μ ≤ θ < μ 且最终每个低于 μ、共尾度 ≤ θ 的奇异 ν 满足 pp_θ(ν)<μ 时，`normalRep_iff_represented` 给实际谱等价与无洞推论，不声称无条件无洞。对不可数正则 κ<|X|，`ShelahStrong.diagonal_cov` 在 SSH 下按 cf |X| 是否等于 κ 分别得 |X|⁺ 与 |X|，不代替单块覆盖问题。

### Γ 小支撑乘积与平凡理想像

`GammaIdealImages.lean` 逐项对照 [Eisworth 定义1.3与引理3.1](https://arxiv.org/pdf/2611.17157#page=3)，用 ≤ θ 记 Γ(θ⁺, σ) 的支撑。对同一族，`gammaCofinal_iff_partial` 在支撑上的偏函数取严格上界，所选 < σ 行可依赖支撑与偏函数；`imagePossible_empty_iff` 在支撑子积自身取真共尾度。`gammaCofinality_eq` 在 progressive 时给小谱上确界，可取 σ=ω；这里 θ 是包含端点的参数。

### 小谱、伪幂、全区间乘积与覆盖数

`GammaCovProduct.lean` 补齐 [Eisworth 定理1](https://arxiv.org/pdf/2611.17157#page=10) 的四个量。在 σ 正则且 ω<σ≤θ≤κ<|X| 时，`cov_pp_window` 给 cov(|X|, κ⁺, θ⁺, σ)、≤ κ 个正则标签的 Γ(θ⁺,σ) 小谱上确界、|X| 加原 `GammaValues` 上确界、整个 (κ, |X|] 正则区间的 Γ(θ⁺,σ) 共尾度相等。直接复用 `cov_pp`，另外两项由平凡理想像导出。`regLabel_spec` 构造同一 universe 内的无重复全区间，不要求全区间 progressive；`cov_pp_four` 也接受有重复的枚举。

### 极限支撑参数下的 Γ 共尾度

`GammaSupportSpectrum.lean` 给 [Eisworth 引理3.1](https://arxiv.org/pdf/2611.17157#page=8) 的原严格支撑版本。每个 S 满足 |S|<θ，先给 S 上的偏函数，再从一个固定族选 <σ 行逐坐标严格超过它。`gammaCofinalityStrict_eq` 在 progressive 乘积上对正则 σ（含 ω）和 1<θ 证明该最小值等于这些子积的 σ 完备真共尾度谱上确界，不要求 θ 正则或后继。`gammaCofinalityStrict_le_iff` 分开 |I|<θ 和 θ≤|I|，后一种先合并每一支撑上界的族，而非假定小支撑之并仍小。

### 严格支撑的四式覆盖比较

`StrictCovWindow.lean` 将 [Eisworth 定理1](https://arxiv.org/pdf/2611.17157#page=10) 应用于一般 ω<σ<θ≤κ⁺，σ 正则且 κ<|X|。对严格 <θ 目标同时比较四项，允许 θ 奇异，允许 θ=κ⁺ 和 |X|=κ⁺。小谱中的子积支撑是 < θ，不是 ≤ θ；全区间使用同一个 `regLabel κ #X`。本模块是引申结论，不把它列作原文的额外定理，也不推出 σ=ω 时的覆盖数等式。

### 奇异截点与后继生成元的尾段判准

`PpGeneratorTails.lean` 提取 [Gitik–Schindler–Shelah，Sh:805 定理 2.1](https://shelah.logic.at/files/199386/805.pdf#page=5) 的乘积论证。给定奇异 μ，任意在 μ 下方共尾的正则因子集都能见到 [μ⁺, pp(μ)] 内的谱标签；`Generates.tail_dichotomy` 只抽取 cf μ 个因子，不把整个有界初段的最大谱误当成受 pp(μ) 控制。若 pp(μ)=μ⁺ 或指定子集的谱不超过 μ⁺，任意 μ⁺ 生成元都覆盖对应尾段。

`pp_probe` 在任意指定下界上方用 ≤ cf μ 个正则标签构造探针：若 pp(μ)>μ⁺，其每个尾段均可见 μ⁺⁺。`PpProbe.transfer` 将其接入更大乘积；`Generates.tail_iff_pp` 由同一乘积上任意 μ⁺ 生成元读出 pp(μ) 是否最小。这里未用全局 SSH，也没有假设 pp 上确界取到。

`simultaneous_pp_probes` 与 `pp_cut_table` 将这些判准同时放进一个渐进乘积：给定无限 δ 和至多 δ 个奇异 μ，若每个都满足 cf μ ≤ δ < μ，则可用同一套光滑生成元读出全部 pp 极小性。对任一初段或子族，若后继坐标上的谱不超过 μ⁺，较低的生成元在接近 μ 时真正包含于 μ⁺ 的生成元，而不只是模理想包含。

### 奇异伪幂的 club 二分

`PpClubDichotomy.lean` 的 `star_pp_dichotomy` 证明 [Gitik–Schindler–Shelah (2006), 定理 2.1](https://shelah.logic.at/files/203636/Sh-805.pdf#page=4)。设 κ 奇异，δ=cf κ>ω，⟨κᵢ:i<δ⟩ 严增连续、共尾且每项奇异。若每个非零极限 i 处，所有 j<i 的后继 κⱼ⁺ 所成乘积的最大可能共尾度为 κᵢ⁺，则 κ 中有一条由奇异基数组成的 club，其上或者处处 pp(ν)=ν⁺，或者处处 pp(ν)>ν⁺。结论落在 κ 的初始序数上，并非仅在 δ 上。

`pp_stationary_refinement` 在各高截点同时使用小乘积上的后继生成元和探针。光滑性给出的包含方向是低生成元 ⊆ 高生成元；取早期驻集上的统一阈值后即可在其极限点拼接。只需一条 club 上的谱上界，见 `pp_club_indices`。没有预设 κ₀>δ、SSH 或任何大基数假设；这不是同文的幂集版或内模型部分。

### 稀疏高谱与驻集截点

`SparseSuccessorCuts.lean` 给出 [Gitik–Schindler–Shelah (2006), 定理 2.5 及其后说明](https://shelah.logic.at/files/203636/Sh-805.pdf#page=8) 的显式支持版。设 δ 不可数正则，κᵢ>δ 严增连续，S⊆δ。在 S 的每个自极限点 i，若 κᵢ⁺⁺ 由稀疏正则表中**低于 κᵢ 的坐标**实现，而 {κⱼ⁺⁺:j∈S∩i} 的谱 ≤κᵢ⁺，则 S 非驻。稀疏只数 κⱼ 下不同的因子值，不数重复代码。`sparse_double_rows` 允许每行不同的 ≤δ 个、均高于 δ 的正则因子；低于截点的部分须对见证超滤为正。

`Generates.separate_on` 选出高生成元中不在低生成元里的低标签；一并对该标签的上界和前行的生成元阈值作退压，光滑性迫使所得标签在驻集上两两不同，违背稀疏性。`sparse_double_aleph` 在 κᵢ<ℵ_δ 时只需 pp(κᵢ)>κᵢ⁺：正则坐标可按 δ 内的阿列夫下标编码，高谱探针由无洞定理供应，无须假定给定一张表。这里不把无坐标限制的超滤乘积等式认作 pp 表示。

### 对双后继乘积的支持条件做回归测试

`DoubleCutSupport.lean` 区分 [Gitik–Schindler–Shelah (2006), 第 179 页定理 2.5](https://shelah.logic.at/files/203636/Sh-805.pdf#page=8) 中乘积等式的两种读法。标准的低坐标 pp 表示与上一项相容。若只要求那条超滤等式和稀疏性而不把因子与相应截点联系起来，则在 SSH 下，即使加上原条件 (2)，仍可在 club 上满足这些要求。

`ShelahStrong.unrestricted_vs_supported` 对每个不可数正则 δ 构造 κ=ℵ_{ord(δ⁺)+ord(δ)} 及连续共尾列。在极限 i 上，把 κᵢ⁺⁺ 重复 cf(i) 次。所有因子均为大于 δ 的正则基数，超滤包含全部序尾，每个 κⱼ 以下出现的不同值少于 δ 个。SSH 保证每个相关截点的**整个**前段双后继谱的最大值恰是 κᵢ⁺。但在同一 club 上，任何满足截点以下正支持条件的另一张稀疏阵列都不可能存在。这是带 SSH 前提的接口分离，不声称在此证明 SSH 的相容性，也不否定以 pp 表示为约定的版本。

### 一次抽取、适用于所有截点的有限谱行

`FinitePcfRows.lean` 给出 [Gitik–Schindler–Shelah，定理 2.6](https://shelah.logic.at/files/199386/805.pdf#page=9) 所需的有限行工具。设 a 是正则因子列，Sᵣ 是其指标的任意子集族，R 无限，有正则 δ>ℵ₁ 同时大于指标数及 |R|，并小于全部因子。可**一次**在每个 Sᵣ 的谱中选取有限行 Lᵣ；每个子族并的谱上界与对应有限行并的谱上界完全一致（`FinitePcfRows.upper_iff`），不要求整份 pcf 渐进，也不要求各片互斥或覆盖全域。

更强的 `FinitePcfRows.transfer` 允许事后选取任意支集 T。对每个 i∈T，只要在某片 Sᵣ∋i 的有限行中保留所有 ≥ aᵢ 的标签，就能将 T 上每个可能共尾度向上转移到所保留的标签中。底层 `simultaneous_projection_on` 与 `simultaneous_size_reduction_on` 允许在同一次选择以后再指定支集、目标以及外层理想的完备度；原来的全域接口仍保留。

### 有界子乘积与普通 pp

`BoundedPcfCuts.lean` 区别两类局部闭性条件，供 [Gitik–Schindler–Shelah，定理 2.6](https://shelah.logic.at/files/199386/805.pdf#page=9) 使用。`gammaClosedBeyond_iff_minimal` 对正则 θ、σ 与 θ≤ξ<μ，证明 Γ(θ,σ) 在 ξ 以上的闭性只须检查各候选奇异 η 的最小允许支集宽度 cf η（严格参数取 (cf η)⁺）。取 σ=ℵ₀ 得普通 pp 判准 `gammaClosedBeyond_iff_pp`。证明取第一个越界点，不预设更低区间的最终闭性。

`BoundedPcfCuts.le_pp` 则只要求当前渐进乘积的所有有界子乘积在奇异 μ 严格以下。即使指标数大于 cf μ，该乘积的全部谱仍 ≤ pp(μ)。若最大谱 ≥ μ，先用大小缩减保留至多 cf μ 个标签。任一由有界标签承载的见证经 `Possible.initial_support` 和谱复合会回到同一有界子乘积，引出矛盾；所以得到的超滤包含每条尾段。

### 乘积在 club 多个截点的局部 pp 上界

`PcfCutClub.lean` 把 [Gitik–Schindler–Shelah，定理 2.6](https://shelah.logic.at/files/199386/805.pdf#page=9) 的局部化放在一份实际乘积上。`bounded_pcf_cuts_club` 只要求每个截点以下的谱都严格小于上方的 κ；若有驻集多个截点不闭，退压会把超出截点的谱都集中在同一个更早的有界乘积上，使其谱在 κ 中共尾，矛盾。

`pcf_pp_club` 设 δ=cf κ>ω，κᵢ>δ 严增连续且共尾，δ⁺≤ξ<κ；若区间 (ξ,κ) 中共尾度 ≤δ 的奇异 η 满足 pp(η)<κ，则对每份至多 δ 个大于 ξ 的正则因子，在 club 多个非零极限截点 i 上，低于 κᵢ 的子乘积的整个谱都 ≤pp(κᵢ)。该 club 允许依赖给定的乘积，不声称其截点对所有更低的 pp 同时闭合。

### 有限行到全域选择函数

`FiniteSelectors.lean` 处理 [Gitik–Schindler–Shelah，定理 2.6](https://shelah.logic.at/files/199386/805.pdf#page=9) 的选择函数步骤。`Possible.finite_profiles` 把一份谱见证局部化到有限组函数的某一行值域，再用小纤维转移同一真共尾度。`finite_selector_bound` 把子族 T 上等宽的高标签行铺成有限个定义在**整个** U⊇T 上的选择函数，用后继基数填充其余位置；因此全域选择函数的统一谱上界约束 T 上全部高标签。

`stationary_high_rows` 在驻集的非零极限截点上同时固定有限高行的宽度和所有低标签的共同早期界。低标签在奇异截点严格以下，因为标签正则；宽度可以为零。只需各个单行有限，其长度不必先有统一上界。

### 大伪幂点的非驻性

`ExceptionalPseudopowers.lean` 中 `gitik_schindler_shelah_2_6` 证明 [Gitik–Schindler–Shelah，定理 2.6](https://shelah.logic.at/files/199386/805.pdf#page=9)。设 κ 奇异，δ=cf κ>ω，κᵢ>δ 严增连续且共尾，并且低于 κ 而高于某个 ξ₀ 的奇异 η 均满足 pp(η)<κ。若 S⊆δ 上处处 pp(κᵢ)>κᵢ⁺，并且对每个 i∈S∩acc(S) 及每个定义在**整个** S∩i 上、取正则值 κⱼ<λⱼ≤pp(κⱼ) 的选择函数，集合 {λⱼ:j∈S∩i} 的最大可能共尾度均为 κᵢ⁺，则 S 非驻。集合版允许选其值域的任意无重复枚举，不将重复坐标当成独立的谱假设。

加强版 `exceptional_pp_nonstationary` 只检查 cf η≤δ 的较低奇异点，且只需选择函数的谱上界，不要求取到。证明同时选择高伪幂探针，截去固定界以下的坐标，在 club 上为同一乘积取得 pp 界，再按驻集退压后的等宽有限行，把某一截点的双后继见证转移到早期选择函数中，违背后继上界。论证不使用内模型假设，也没有为任意连续列预设全局生成元系统。

### 正规乘积上的有限后继转移

`StationarySuccessorTransfer.lean` 证明 [Gitik–Schindler–Shelah，定理 2.8](https://shelah.logic.at/files/199386/805.pdf#page=12) 所用的正规谱上界。设 δ 是不可数正则基数，δ<μ，μ 奇异，kᵢ<μ 在非零极限指标处从下连续，dᵢ<μ 正则、模 δ 上包含所有非驻集的真正规理想 K 趋于 μ。若模 K 有 dᵢ≤kᵢ⁺ⁿ，则同一商乘积的真共尾度至多 μ⁺ⁿ。n=0 时条件不可能同时满足。

`IsNormalIdeal.above_cut` 用正规对角化跨过给定连续切点；`tcf_disagreement` 在同一理想上由两个不同真共尾度推出两行在几乎处处不同。于是 `IsNormalIdeal.tcf_le_finStep` 每步插入较低的真共尾度，严格降低相应行的后继高度。不假设纤维外的坐标大小界，不要求伪幂界。

### 驻集上的有限后继命中

`FiniteNormalCover.lean` 由 `least_cofinality_extension` 给出任意真理想之上所见最小超滤共尾度的一次局部化表示。对不可数正则 δ<奇异 μ，在正规谱上界的条件下，若每个正则因子大于 δ，则任一驻集限制上的普通谱均命中 (μ,μ⁺ⁿ]。相应地，在更大的 progressive 乘积中，覆盖这 n 个标签的同一组生成元至少逐点覆盖一条 club 上的因子。这是 [Gitik–Schindler–Shelah，定理 2.8](https://shelah.logic.at/files/199386/805.pdf#page=12) 所需的普通谱步骤，不把超滤假作正规。

### 在同一乘积中放入全部有限后继探针

`FiniteSuccessorProbes.lean` 在 μ 奇异、δ=cf μ 且 μ⁺ⁿ≤pp(μ) 时，用至多 δ 个坐标同时容纳所有全局标签 μ⁺ʲ、所有局部行 max(δ,kᵢ)⁺ʲ（1≤j≤n），以及每个全局标签在 μ 以下任一尾段的真实谱见证。前缀的截断是为了保住 progressive 条件。这里采用 [Gitik–Schindler–Shelah，定理 2.8](https://shelah.logic.at/files/199386/805.pdf#page=12) 的加点思路，但显式加入表示：只有孤立的全局标签本身不能充当下方共尾的见证。

### 生成元差层

`GeneratorBands.lean` 对有限严格递增谱标签，取当前生成元扣去所有更早的生成元。这些差层两两不交，但不要求原生成元互不相交。每个支持当前标签的集合都命中当前差层；由同一组生成元的光滑性与闭性，差层在原坐标内仍闭。标签是 μ 的前 n 个后继时，差层的任意子集在 μ 以上至多有当前标签。参见 [Gitik–Schindler–Shelah，定理 2.8](https://shelah.logic.at/files/199386/805.pdf#page=12)。

### 同一条 club 上对齐全部后继层

`SimultaneousCuts.lean` 把 [Gitik–Schindler–Shelah，定理 2.8](https://shelah.logic.at/files/199386/805.pdf#page=12) 的有限匹配写成三角排列。每个局部后继行在 club 上落入不高于本层的某个全局生成元。同时，每个全局差层在 club 上从下共尾于相应奇异切点，因此由该处 pp 的上界和闭性，捕获至少一个局部后继标签。不交性给单射，三角性迫使有限排列逐点不动。全程只需下方参与切点的 pp **上界**。

### 奇异基数前有限个后继上的精确单点谱

`FiniteTransfer.lean` 的 `gitik_schindler_shelah_2_8` 证明 [Gitik–Schindler–Shelah，定理 2.8](https://shelah.logic.at/files/199386/805.pdf#page=12)：设 μ 奇异、δ=cf μ>ω，kᵢ 严增连续且在 μ 中共尾。若对某个有限 n≥1 有 pp(μ)=μ⁺ⁿ 且每个 i 上 pp(kᵢ)=kᵢ⁺ⁿ，则有**同一条 club C⊆δ**，对所有 1≤j≤n 同时满足 pcf({kᵢ⁺ʲ:i∈C})∖μ={μ⁺ʲ}。

`finite_successor_club` 只需 μ⁺ⁿ≤pp(μ) 和 δ<kᵢ 的奇异点处 pp(kᵢ)≤kᵢ⁺ⁿ。对 C 的任意共尾子集 D，结论照样成立，并且每一行均严格递增，确实枚举无重复值域。判别上界用同一乘积的差层；证明取到则从共尾于 μ 的**实际行**重新抽出见证，不假设原坐标集合已对 PCF 闭。

### 两个历史参数选出的附加生成元

`simultaneous_read_with_history` 保持两阶段读出不变，但允许这两点确定一个操作，要求同一连续历史在末端对其封闭。
旧的 `simultaneous_read` 仍保留原签名。对额外谱标签 τ，`cut_extension_request` 为每个 τ-读数选一个匹配的截口，再对这 τ 个代表模 J<τ⁺ 取界。实际截口与被选代表的一致集是闭生成元，而且包含其中每个原坐标所决定的所有坐标。
`all_cut_extensions_request` 只选一个假想的失败标签作为请求，不把整个 pcf(a) 当成小指标族。
参见 [Jech，定理 9.5](https://personal.science.psu.edu/txj1/preprints/singular.pdf#page=17) 的原坐标隶属版本。

### 整套标签共用相同的原坐标生成元

`JechSystem` 对所有同宇宙基数取生成元，谱外取空；每个支集闭，且 i ∈ B(τ) 推出 B(aᵢ) ⊆ B(τ)，不要求 τ 是原坐标。
`jech_above` 当指标大小与最小因子之间有一个不可数正则切点时构造整套见证。候选阶段的每一对只需针对一个假想失败标签提出请求，
从而不要求 pcf(a) 渐进。这里按 [Jech，定理 9.5](https://personal.science.psu.edu/txj1/preprints/singular.pdf#page=17) 的原坐标隶属关系要求传递性，
不将任意外部标签属于 pcf(B(τ)) 的情形混进来。

### 任意渐进乘积上全标签的闭且传递生成元

`jech_9_5` 证明 [Jech，《Singular cardinals and the PCF theory》定理 9.5](https://personal.science.psu.edu/txj1/preprints/singular.pdf#page=17) 的原坐标隶属版本。
仅要求每个正则因子大于原指标集的势，可有重复。整套 B 按所有基数给出，在谱外为空，每个 B(τ) 都是闭生成元，且 i ∈ B(τ) ⇔ B(aᵢ) ⊆ B(τ)。
不再需要对外部标签族的大小或低值的个数加假设；`full_closed_smooth` 允许选好 B 之后再传入任意标签族。
本定理不等同于把任意外部 σ ∈ pcf(B(τ)) 都提升成 B(σ) ⊆ B(τ) 的 `SpectralSystem`。

### 小内层标签同时检验全部外层生成元

`jech_tests_finite_initial` 选出全标签的同一套闭且传递生成元。预定标签 bₓ 若在 B(τ) 的谱中，就有 B(bₓ) ⊆ B(τ)，对**所有** τ 同时成立，τ 不必是预定标签。
要求不超过预定清单大小的因子值仅有限个，允许清单大小等于最小因子。`jech_tests_set` 只数不同标签，允许上一层的基数集合。
这是 [Abraham–Magidor §6](https://www.winterschool.eu/files/3-Cardinal_Arithmetic.pdf#page=60) 的扩张方法与 [Jech 定理 9.5](https://personal.science.psu.edu/txj1/preprints/singular.pdf#page=17) 原隶属版本的应用，不把整个谱假定为渐进。

### 支撑上的完备谱与外部生成元的局部交紧致性

`local_generator_compactness` 在 S 的 σ 完备谱有一份可用的小清单时，**先**选出环境全谱的闭传递系统。之后每个约束可独立选任意少于 σ 个环境生成元作并，不限于那份清单。在 S 上，全部约束之交已经由少于 σ 个约束决定。
`TestsLabels.trace` 将每个约束的迹还原为清单中的生成元之小并；`TestsLabels.compact_on` 复用限制乘积上的原交紧致性，交的迹仍有这一形式。
σ 正则，且只限制不超过清单大小的因子值为有限种。例子在 σ = ℵ₀ 上从任意环境标签约束抽出有限多项。参见 [Abraham–Magidor §6](https://www.winterschool.eu/files/3-Cardinal_Arithmetic.pdf#page=60) 与 [Eisworth §2](https://arxiv.org/pdf/2101.12687#page=7)。

### ω 次后继和闭生成元

`omegaStep κ` 是 κ 的所有有限次后继的上确界。对 κ ≥ ℵ₀，它是可数共尾的奇异基数。
`omegaStep_support`：若此极限上的 pp 取最小值，则任意无界的有限高度子列都保留整个后继标签。
`SmoothOn.omegaStep_iff` 将 ω+1 标签属于给定闭生成元刻画为任意高的有限标签在其中出现；
光滑性再给出尾段包含。对应 Gitik–Schindler–Shelah（Sh:805）2.7 的单列步骤，不包含从各列合成 club 的部分。

### 早先行的谱与全局标签

`OnSupport.first_cut` 在任意支撑上对低于终点的谱值找第一个可能实现它的截点。
若该值不是坐标值，这个截点是支撑的严格聚点，原谱值由严格初段实现且不低于截点基数。
`OnSupport.in_range_of_cuts` 只检查这些高于截点的值，便得到全局标签包含。
这是 Gitik–Schindler–Shelah（Sh:805）§2 中局部到全局的方向；不反过来假设全局包含已经控制了每个初段。

### 只知道一个奇异基数上的 pp 值时

[MinimalPpTails](../InfinitaryCombinatorics/PCF/MinimalPpTails.lean)
把全局 SSH 的乘积结论局部化。对指定奇异基数 μ，
`minimal_pp_iff_all_tails` 证明 pp(μ)=μ⁺ 当且仅当每个大小小于 μ、由 μ 以下正则基数组成且模原真理想趋于 μ 的乘积，其真共尾数都是 μ⁺。
`tcf_of_minimal_pp_on` 甚至只要求在一个理想对偶的大集上满足大小与因子上界。
不假定较小奇异基数处的 pp 值；有界子乘积的谱仍可能需要另行分析。

`gammaRepresentable_iff_of_minimal_pp` 给出所有 θ≤μ 的完整严格 Γ 谱：
当 σ≤cf μ<θ 时恰为单点 {μ⁺}，否则为空。这给出
[Shelah, Sh:E12, Note 6.12](https://shelah.logic.at/files/155919/E12.pdf#page=20)
中宽度稳定现象的最小 pp 情形，不声称一般的幂次门槛。
`support_family_of_minimal_pp` 为每个指定小支撑产生原乘积中的 μ⁺ 个截面，
用于 [Sh:430, Claim 1.1](https://shelah.logic.at/files/95843/430.pdf#page=3)
的局部支配步骤。此处各支撑的族尚可不同，也不把它当成覆盖数上界。

### 支撑由尺度自身决定的局部支配

[RowHulls](../InfinitaryCombinatorics/PCF/RowHulls.lean) 的 `rowHull`
是包含种子、对一个二元表和给定行集闭合的最小集合，沿行集和种子的递增并连续。
[FeedbackScale](../InfinitaryCombinatorics/PCF/FeedbackScale.lean)
证明：μ 奇异且 pp(μ)=μ⁺ 时，任意 μ 以下正则因子的乘积都有一条模低标签严格递增的 μ⁺ 序列，
可同时处理 μ⁺ 批、每批至多 μ 个小支撑。支撑可以依赖最终序列的有界初段，
每批的初段界可以不同。对每个这样的实际支撑与每个截面，充分晚的每一行在支撑上
按某个低标签截点严格支配它；截点仍可随行而变。
`rowHull_scale` 把它应用于由序列自身生成的闭包，供
[Shelah, Sh:430, Claim 1.1](https://shelah.logic.at/files/95843/430.pdf#page=3)
的两闭包比较使用。未要求整个坐标域大小小于 μ，也不声称在整个大乘积上共尾。

### 可逼近阶梯上的双闭包比较

[RowCut](../InfinitaryCombinatorics/PCF/RowCut.lean) 的
`common_rowCut` 从横向共尾数严格大于 cf μ 的多行局部截点中，
找出一个小于 μ 的纵向共同截点；这里实用 ℵ₀<cf μ。
[RowComparison](../InfinitaryCombinatorics/PCF/RowComparison.lean)
的 `PrefixComparison.subset` 将共用正则锚点处的局部交错提升成完整左闭包包含于右闭包。
[RowCapture](../InfinitaryCombinatorics/PCF/RowCapture.lean)
的 `prefix_comparison_rows` 再从 pp(μ)=μ⁺ 构造满足此局部条件的**同一**行族。
给定 θ<μ 和每个编码大小至多 θ 的表列，先选行再给任意大小至多 θ 的测试集；
测试集决定一个 club，对 club 上每条有此表列编码的阶梯都作比较。
这是 [Sh:430, Claim 1.1](https://shelah.logic.at/files/95843/430.pdf#page=3)
中相应步骤的浅嵌入版本，不要求传递模型、幂集大小界或 μ 以下全局 SSH。

### Sh:430, Claim 1.1：局部最小 pp 与单块覆盖

[SingleBlockPp](../InfinitaryCombinatorics/PCF/SingleBlockPp.lean)
给出 [Shelah, *Further cardinal arithmetic*, Claim 1.1, pp. 63–65](https://shelah.logic.at/files/95843/430.pdf#page=3)
及其逆命题。对每个 μ 奇异、κ=cf μ>ℵ₀，

`minimal_pp_iff_single_cover`：pp(μ)=μ⁺ 当且仅当 cov(μ, μ, κ⁺, 2)=μ⁺。

这里第四个参数 **2** 指每次至多一块，块的大小是严格小于 μ；没有改成可数或有限块覆盖。
通过在 θ⁺ 共尾数处应用驻集可逼近性（κ≤θ<μ），
`all_single_blocks_of_minimal_pp` 构造同时包含每个大小严格小于 μ 的集合的 μ⁺ 块族。
于是 `strictCov_of_minimal_pp` 覆盖所有 κ<τ≤μ、1<σ≤κ 的 cov(μ, μ, τ, σ)。
这里只需 μ 一点的 pp 值；不处理 κ=ℵ₀，亦不宣称在 pp(μ)>μ⁺ 时得到一般等式。

### 在同一生成元系统中反射小支撑上的尾共尾数

[TailWitnesses](../InfinitaryCombinatorics/PCF/TailWitnesses.lean) 和
[SpectrumSamples](../InfinitaryCombinatorics/PCF/SpectrumSamples.lean)
记录见证某个真共尾数的同一理想：它在给定支撑上集中，含所有标签有界的初段，且为 σ 完备。
每个标签选一份大小至多 θ 的见证，对其并取一次小覆盖。
`generator_tail_of_representatives` 通过同一套具有内部标签测试的生成元，将这次覆盖提升到全域某个尾部。

对奇异 μ 和正则 σ，若 σ≤cf μ≤θ<μ，且 Γ(θ⁺,σ) 表示谱可列在 θ 个位置，
则 `gamma_iff_of_short_spectrum` 将每个更宽的 Γ 表示命题还原到该谱。
包括可能取到的正则极限端点，表中可有重复或多余标签。
无需 cov(θ,σ,σ,2)≤θ，也不要求整个 pcf 谱渐进。
这是 [Shelah, Sh:E12, Note 6.12](https://shelah.logic.at/files/155919/E12.pdf#page=20)
中改变宽度的生成元步骤，两个谱使用同一 σ。

### Sh:E12, Note 6.12：普通 pp 的宽度稳定门槛

[PpWidthStability](../InfinitaryCombinatorics/PCF/PpWidthStability.lean)
证明 [Shelah, Sh:E12, Note 6.12，第一个蕴含](https://shelah.logic.at/files/155919/E12.pdf#page=20)。
设 μ=ℵ_α 奇异、cf μ≤θ≤κ<μ。若 pp_θ(μ)<ℵ_{α+θ⁺}，
则 `represented_iff_of_short_jump` 给出宽度上界 κ 和 θ 的每个表示命题等价；
`ppAt_eq_of_short_jump` 得 pp_κ(μ)=pp_θ(μ)。
这里 θ、κ 是可取等的定义域大小上界，θ⁺ 以初始序数加到 α 后，
没有额外的强极限、正则宽度或小奇异基数假设。

`gamma_iff_of_short_jump` 及 `ppGammaStrict_eq_of_short_jump` 还提供固定正则
σ≤cf μ 时的同完备度 Γ 谱与上确界版本，亦不需额外的覆盖假设。
这里没有把右侧换成无完备度限制的普通 pp，不宣称印文第二项的混合等式。

### 完备度正规化：保留同一理想及其表示

[CompletenessCut](../InfinitaryCombinatorics/PCF/CompletenessCut.lean)
处理有限或奇异的完备度参数。若 σ 奇异，`complete_succ_of_singular` 将 σ 项并分成 cf σ 多个较短的并，
所以同一理想对少于 σ 项的并封闭就等价于对少于 σ⁺ 项的并封闭。
`completenessCut` 给出不小于 σ 的最小无穷正则基数，
`complete_cut_iff`、`gammaRepresentable_cut_iff` 和 `gammaRep_cut_iff` 分别保证底层理想合同、严格表示谱、含端点的表示谱不变。
由此在 `gamma_iff_of_short_jump_any` 中不要求 σ 正则。
这是 [Sh:E12, Note 6.12](https://shelah.logic.at/files/155919/E12.pdf#page=20)
同完备度 Γ 比较的参数处理，并未改变两边的完备度要求。

### 生成元的共尾命中与截点传递

[CofinalGenerators](../InfinitaryCombinatorics/PCF/CofinalGenerators.lean)
在任意含 μ 以下共尾子列的支撑上，同时找到一个可能共尾数 ν（μ<ν≤pp(μ)）
及仍在原支撑上共尾命中的 ν 生成元。若每个这样的标签都至少为 τ，
而 pp(μ)≤τ，则 τ 在原支撑上出现，且 τ 生成元包含其 μ 下方的一个尾段。

[GeneratorCutTransfer](../InfinitaryCombinatorics/PCF/GeneratorCutTransfer.lean)
将这一判据用于全局谱。非坐标标签在首个支撑截点上的生成元必共尾命中；
若在 S 的每个严格聚点 i，所有低于总终点且共尾命中的生成元标签都 ≥aᵢ，
并且 pp(kᵢ)≤aᵢ，则 S 连同其严格聚点在总终点以下只产生原 a 序列中的标签。
这里只需单个生成元系统，支撑可不闭，且不控制有界前段的整个谱。
这是 [Gitik–Schindler–Shelah Sh:805, §2](https://shelah.logic.at/files/199386/805.pdf#page=11)
的一个充分条件；局部 pp 上界是明确前提，不作为原文全局假设的自动推论。

### 由全局有限行到 ω+1：驻集障碍和带截点上界的 club 定理

目标是 [Gitik–Schindler–Shelah Sh:805 定理 2.7](https://shelah.logic.at/files/199386/805.pdf#page=11)。
μ 奇异且不可数共尾，δ=cf μ，kᵢ 在 μ 下严格递增、连续、共尾且大于 δ。
每个正有限 n 只假定有 club Cₙ，使 Cₙ 上第 n 行的谱中低于 μ 的值都属于第 n 行原序列。
标签索引不必在 Cₙ 中。另假设每个 kᵢ 的 ω 次后继上的 pp 最小。

[OmegaRowBound](../InfinitaryCombinatorics/PCF/OmegaRowBound.lean) 和
[OmegaRowSelection](../InfinitaryCombinatorics/PCF/OmegaRowSelection.lean)
把所有行放进同一套生成元。在任意给定 club 内选驻集 E，使竖向生成元的有限截点一致。
对 E 的每个严格聚点 i，若低于 μ 的标签在 ω+1 行对应生成元共尾命中该截点，
则此标签至少为 kᵢ 的 ω+1 次后继。`FiniteRowClub.stationary_lower` 不要求下方截点满足任何 pp 上界，
也不把全局行谱包含改读为每个初段模有界理想的 tcf。

[OmegaLimitClub](../InfinitaryCombinatorics/PCF/OmegaLimitClub.lean)
的 `FiniteRowClub.stationary_large_of_failure` 表明：若 ω+1 行的 club 结论失败，
则非零极限 i 中有驻集多个满足 pp(kᵢ)≥kᵢ 的 ω+2 次后继。
`FiniteRowClub.omega_of_pp_cuts` 在额外的 club 截点界 pp(kᵢ)≤kᵢ 的 ω+1 次后继下给出所需全局包含。
这是显式附加在 **kᵢ 本身** 的条件，未宣称其从 ω 次后继的假设自动推出，也未宣称无条件完成定理 2.7。

### 有限行上的生成元包

对应 Gitik–Schindler–Shelah [Sh:805，定理 2.7](https://shelah.logic.at/files/199386/805.pdf#page=11)
的前段，独立应用 Shelah [Sh:E12，注 6.12](https://shelah.logic.at/files/155919/E12.pdf#page=20)
的谱压缩。设第 n 行的坐标为 κⱼ 的第 n+1 个后继，κᵢ 为非零极限切点的奇异基数。

- `regular_two_block_list` 列举开区间 (κ, κ^(+ω+ω)) 的全部正则标签；
  `TailWitness.le_pp_of_two_blocks` 在 pp(κ) 严小于右端时，把任一宽度 < κ 的实际尾见证压到普通 pp(κ) 以内。无需 cf κ = ω。
- `finite_level_of_row` 不要求标签来自原指标 i。若它在第 n 行全域值域内、
  严格大于 κᵢ 且严格小于 (κᵢ^(+ω))^(+n+1)，则它是 κᵢ 的一个有限后继，高度至少 n+1。
- `rowPacket_of_labels` 在同一数组生成元系中给出有限高度上界 r 与截点 ε < i：
  ε < j < i 的相关第 n 行坐标分别落在 κᵢ 的某个第 m+1 个后继的生成元中，n ≤ m ≤ r。
  m 可以随 j 变化；不要求一个固定生成元接住整段。
- `rowPacket_of_pp` 由全局第 n 行谱纳入与 pp(κᵢ) < (κᵢ^(+ω))^(+n+1) 导出此包。
  若 pp(κᵢ) < κᵢ^(+ω+ω)，例子在同一切点给出所有充分高的行的包。
  本段没有假定也没有推出每个前缀模有界理想下的固定真共尾度，不是无附加条件的定理 2.7。

### 第二个 ω 极限：从有限包到 ω+1 行

对照 Gitik–Schindler–Shelah [Sh:805，定理 2.7](https://shelah.logic.at/files/199386/805.pdf#page=11)。
前提中每一正有限行仅要求有一条 club，使行上小于 μ 的谱包含于该行全域值域；
另假定每个 κᵢ^(+ω) 的 pp 取最小值。

- `HighPackets.rows` 和 `RowPacket.reflect`：每个充分高的有限行在切点的 ω+1
  生成元内含尾段。若中间切点的目标高度具有统一有限界，可以把有限多条尾段的截点一并越过。
  这一点也适用于共尾度 ω 的终点，不需要交可数多个尾段。
- `stationary_rowPacket` 对单行分别压低截点、固定目标高度界。
  `highPackets_club` 只交这些驻集的极限点 club，得到较晚的 ω+1 生成元包含所有较早 ω+1 坐标。
- `CofinalGeneratorBound.transfer_of_upper` 用实际初段谱上界取代整个 pp 上界；
  `FiniteRowClub.omega_of_highPackets` 由此容许上下界使用不同的生成元系。
- `FiniteRowClub.omega_of_two_blocks` 把下层切点的附加 pp 条件放宽到
  club 多个极限 i 上 pp(κᵢ) < κᵢ^(+ω+ω)；第二段允许任意有限跳跃，无统一有限界要求。
- `FiniteRowClub.stationary_two_blocks_of_failure` 在**不加下层 pp 界**时证明：
  若 ω+1 行目标失败，必有驻集多的奇异切点满足 pp(κᵢ) ≥ κᵢ^(+ω+ω)。
  这把原来的 ω+2 障碍加强到第二个 ω 极限；尚未排除所有这样的切点，因此并非无条件定理 2.7。

### 有限行生成元包的超滤判据

对照 [Gitik–Schindler–Shelah，Sh:805 定理 2.7](https://shelah.logic.at/files/199386/805.pdf#page=11)。第 n 行仍取 n+1 个后继。
`RowCutTcf` 要求一个超滤同时包含 C 在 i 处的严格前缀和该前缀的全部尾段，并在此行实现真共尾度 ν。
`rowCutTcf_of_tail` 把子迹上已有的真共尾度先换成超滤，再推前到原指标集，不改变 ν。

`RowEscape` 要求 ν ≥ (κᵢ^(+ω))^(+n+1)。
在 μ 以下的全局行值域条件下，`RowEscape.gap` 将见证分成两类：ν ≥ μ⁺，
或 ν 确是该行某个较晚坐标的值且该坐标的基数 ≥ κᵢ^(+ω)。
`RowPacket.no_escape` 不加全局谱条件即排除逃逸；`rowPacket_iff_no_escape`
在全局行值域条件及常规切点假设下证明反向。因此是否存在有限包是该行真共尾度谱的性质，
不依赖于选定的生成元系。本段不把全局行值域条件当作某个前缀模有界理想的固定真共尾度。

### 在同一驻集上同步抽取有限行逃逸

对照 Gitik–Schindler–Shelah [Sh:805, Theorem 2.7](https://shelah.logic.at/files/199386/805.pdf#page=11) 的正有限行至 ω+1 行问题。这里不增加下层 pp 上界，也不把行谱的全局包含替换成某个指定的模有界真共尾度。记 Gᵢ = κᵢ^(+ω+1)。

* `FiniteRowClub.stationary_excess`：若 ω+1 行的目标 club 不存在，则在任意先给定的 club D 上，有驻集多个极限切点 i 满足 G 在 D∩i 上的谱含大于 Gᵢ 的项。
* `packet_window`、`packet_windows`：对选定的生成元系统先在每个高度 n 分别压低截点并固定包高上界，取各自驻集的极限点 club 的交（不是驻集的交）。有限窗口上都存在包，足以把更早的第 n 行传入切点的生成元。由超额可知，每个足够晚的窗口中都必有失败的行。
* `FiniteRowClub.stationary_windows_of_failure`：每个给定 D 内可取同一子 club C、同一驻集 S⊆C、同一函数 R 和起点 N。对所有 i∈S 都有 pp(κᵢ)≥κᵢ^(+ω+ω)、C 上的前缀超额，且对每个 n≥N 都有 m∈[n,R(n)] 出现 `RowEscape`。各超滤可以不同。消费例子递归选取共同的两两不交窗口。

这是失败所需的同步障碍，不是无条件排除此障碍或证明文献中完整的 2.7。

### 连续列上的伪幂两择

`continuous_pp_alternatives` 对应 [Shelah, Sh:E12, 6.13](https://shelah.logic.at/files/155919/E12.pdf#page=20)（不是同页后面的 Note 6.13）。设 L 奇异且 cf L>ω，θ<L 任意。存在严格递增、连续、共尾于 L 的列 c（长度 cf L），每项超过 max(θ, cf L)，使下列至少一项成立：

1. 任意 i<j，若 cᵢ<η<cⱼ 且 cf η≤θ，则 pp_θ(η)<cⱼ。不限于相邻两项；共尾度检验已保证 η 奇异。
2. 每一项 cᵢ 都是奇异基数，且 pp_{θ+cf(i)}(cᵢ)≥L。这里用指标本身的共尾度，不是统一加上 cf L。θ=cf L 时，例子中直接得到全列同宽度的结论。

`GammaClosedBeyond.bounded` 通过最小越界点与逆单调性同时控制任意有界区间，不要求区间基数小于 cf L。`GammaClosedBeyond.cofinal` 利用不可数共尾度迭代 ω 步，在同一固定下阈值之上取得任意高的闭端点。另一支把越界点选在各孤立阶段；`ContinuousBelow.cof_le_at` 支付极限指标的实际宽度；`ppAt_limit_lower` 对 L 以下的正则目标分别应用无孔性与连续性，不要求 L 被任何一项表示。

### 固定共尾列上的闭性判据与逐共尾度传播

`PrescribedPpCuts`、`PpStrata` 将 [Sh:E12, 6.13](https://shelah.logic.at/files/155919/E12.pdf#page=20) 的方法用于**给定**的严格递增连续列 k，长度为不可数正则 δ，极限为奇异 L。不改变 k 的任一项。对任意 ω ≤ θ < L，`not_closed_iff_club_pp` 证明 Γ(θ⁺,ω) 最终闭性失败当且仅当在一个 club 上，各截点都是奇异极限且 pp_{θ + cf(kᵢ)}(kᵢ) ≥ L。正向在同一列上取越界类的累积点，反向只需该 club 上一个足够晚的可数共尾点。

当 θ 还正则且 θ < δ 时，`not_closed_iff_cofinal_pp` 和 `cofinal_pp_iff_club_above` 把这件事等价地改为：共尾多个 cf(i) = θ 的极限指标满足**普通** pp(kᵢ) ≥ L；又等价于存在一个 club，对其中所有 cf(i) ≥ θ 的指标同时有此普通界。θ = ω 时这给出整个 club。这里不是把普通 pp 按宽度无条件放大，也不把这一推论归作原文的逐字结论。

### 普通伪幂越界的统一共尾度阈值

`OrdinaryCutoff`、`DiagonalPpCutoff` 是 [Sh:E12, 6.13](https://shelah.logic.at/files/155919/E12.pdf#page=20) 方法的进一步推论，并非原文逐字声明。设 L 奇异，δ = cf L > ω。`PpCutoff L δ ρ` 取使 Γ(θ⁺,ω) 最终闭性失败的最小正则 θ < δ；若不存在就取 δ。`ppCutoff_exists` 与 `PpCutoff.unique` 不使用列的选择。

对任意给定的连续严格递增共尾列 k，`PpCutoff.classification` 给出同一个 club，在其上同时判定普通 pp(kᵢ) ≥ L 当且仅当 cf(i) ≥ ρ。仅在 ρ = δ 且指标自身是正则初始序数时不作判定。较低共尾度的逐层终段可以对角相交，但不能直接交 δ 个 club；指标恰是正则初始序数时，它的共尾度没有更早的编码。`PpCutoff.classification_succ` 对后继长度取消全部例外。消费例取 δ = ω₁，在一个 club 上或者处处达到 L，或者处处低于 L；不是把 L 换成 kᵢ⁺ 的极小伪幂判定。

### 有限行到 ω+1：利用原列的实际空隙

`RowCutWidth`、`RowGapThreshold` 继续处理 [Sh:805，定理 2.7](https://shelah.logic.at/files/199386/805.pdf#page=11) 的全局行条件。`RowCutTcf.representable` 只把原超滤限制到它自己的大集 C ∩ i，保留该行的真共尾数，付出包含端点的宽度 |C ∩ i|，不擅自压成 cf(i)。

`FiniteRowClub.stationary_gap_of_failure` 证明：若 ω+1 行结论失败，则有一个驻集，其各截点 i 既有 pp(kᵢ) ≥ kᵢ^{+ω+ω}，又有 pp_{|i|}(kᵢ) ≥ kₜ^{+ω}，其中 t 是**原列**第一个 kₜ ≥ kᵢ^{+ω} 的指标。每个足够晚的窗口在某行 m 上给出真超滤逃逸，故其标签至少 kₜ^{+(m+1)}，逐次取界，不要求同一超滤支持所有行。`FiniteRowClub.omega_of_gap` 在一个 club 上排除这两个条件同时成立即可。长度 ω₁ 的消费例把第二个宽度也降为普通 pp。仍不是无条件的定理 2.7。

### Γ 闭性在指定共尾列上的判别与有限行逃逸位置

`PrescribedPpSegments` 补 [Sh:E12，6.13](https://shelah.logic.at/files/155919/E12.pdf#page=20) 闭侧的固定序列版本。在不可数共尾的奇异 L 处，给定**任意**严格递增连续共尾列和正则宽度 θ < L，Γ(θ,σ) 最终闭，当且仅当有同一门槛 ξ 和一个 club 的端点 kᵢ，使 ξ < η < kᵢ 内每个合格奇异点 η 均有 ppΓ(θ,σ)(η) < kᵢ。保留 σ，端点的共尾度不必达到 σ。

`RowGapLocation` 的 `FiniteRowClub.high_or_internal` 将此结论接到 [Sh:805，定理 2.7](https://shelah.logic.at/files/199386/805.pdf#page=11) 的剩余障碍。若共尾列长为 θ⁺（允许 θ 奇异），且 ω+1 行失败，则或有一个 club 上 pp_θ(kᵢ) ≥ μ，或在任意指定 club 内都可再取一个 club C，具有以下两项性质。第一，i<j 同属 C 时有 pp_θ(kᵢ)<kⱼ。第二，在 C 的某驻集上，先前每个足够高的有限窗口中都有一行 m，使 C∩i 上的一个终端超滤确切读到 kₜ^{+(m+1)}，其中 kₜ≥kᵢ^{+ω}，但 t 严格夹在 i 和**下一个 C 点**之间。这定位了全局值域内的遗漏指标，没有把它消去。两处 pp_θ 的支撑大小均为 ≤θ，而非 <θ。

## 全谱嵌套的交核与对角障碍

- `PCF/UnsplitSpectrum.lean`、`UnsplitGenerators.lean`：任意非空族支集的谱有公共标签时，有最大公共标签。支集与其补集的最大公共标签可用来逐步缩小一个生成元，直至两侧谱不交；也可逐步扩大并保留已测试的**原**内生成元。原理是 Abraham–Magidor《Cardinal Arithmetic》§6 所用的小支集局部化和生成元比较，未假定整个谱 progressive。
- `PCF/SpectralKernel.lean`：`spectralKernel` 取支持给定谱标签的所有外生成元之交。嵌套自动成立；交核若不是相应生成元，就可固定原指标上一只超滤，并给每个坐标选一个严格更高的外标签，使其支集支持内标签却在超滤意义下漏掉所选坐标。反之，该对角见证排除这一交核。全谱只要求每个标签恰好列一次，列举类型可以高于原指标类型一个或多个 universe。
- `PCF/SpectralEscape.lean`：若各切两侧谱不交，同一见证在原标签与选出的外标签上分别趋近两个奇异截面 χ、ν，给出 χ < η < ν < τ 和两项表示，宽度上限均为原指标数（严格宽度参数取其后继）。τ 仍为原谱标签；每个 τ 生成元最终支持所选外标签。`two_cuts_of_no_spectralSystem` 还可将 η 放在任何预定短名单外。
- 与 [Eisworth §2.1](https://arxiv.org/abs/2101.12687) 和 Jech Theorem 9.5 区分：这里量化的是所有外标签及其支集的全部谱标签，不仅是实际成员。上述交核等价式没有缩小量词；**仍须构造无对角障碍的一次选择**，并未宣称已证明无条件全谱嵌套。

## Sh:805 2.7：将整行失效压到同一可数截点

参见 [Gitik–Schindler–Shelah, Theorem 2.7, pp.10–11](https://shelah.logic.at/files/199386/805.pdf#page=10)。
这里的有限行采用库中 `FiniteRowClub` 的正有限后继行，目标标签可在原序列的任意位置。不假定各行在每个极限初段按有界理想有指定真共尾度。

- `GeneratorCompression`、`FiniteRowTrace`：在同一个光滑闭生成元系统中，把实际的 ω+1 行谱标 τ 压到每个高度有限多个有限行标。选出的整包在 τ⁺ 以下；**任何**无界的高度子集所留下的包都仍实现 τ。
- `CountableRowGap`、`PacketLift`：最小化对某一无界高度集的所有共尾再删节都有效的截点。得到同一个共尾度为 ω 的奇异基数 χ，且给定任意包含所选高度集的自由超滤，它都恰是某个真共尾度为 τ、因子以 χ 为极限的条目超滤的投影。没有把每行的有限集合擅自压成单点。
- `CountableRowClub` 的 `FiniteRowClub.countable_packet_of_failure`：若全局结论不成立，任给 club 都能在其子 club 上取得真正漏标 τ，及**原序列**的极限点 t，使 χ = k(t) < τ ≤ pp(χ)。给定任意 ξ < χ，所选充分高的每一层内都出现 ξ < k(j)、j < t 的条目。

这是对反例的必要条件，还没有排除这些可数包，亦未宣称 2.7 的无条件结论已证。

## Sh:805 2.7：对指定水平超滤同步压缩的截点

参见 [Gitik–Schindler–Shelah, Theorem 2.7, pp.10–11](https://shelah.logic.at/files/199386/805.pdf#page=10)。
下列是为原问题推导的必要条件，不是原文的逐句翻译。仍采用 `FiniteRowClub` 的正有限行，未使用某个初段模有界理想的指定真共尾度。

- `RowTailTransfer`、`FinitePacketMap`：给定一个俱乐部上的 ω+1 行标 τ，**先于**任何见证该行标的水平超滤 U 选择有限包 Fₙ 与替换映射 p(i,n)；高行的替代标签来自原第 n 行，并严格低于 τ。对每个这样的 U，各点 i 可独立保留共尾的高度集 Hᵢ（只需 U 几乎处处共尾）。将每点的相对 Fréchet 理想推到替代坐标后再按 U 求和，所得指定真理想本身的商积有真共尾度 τ。
- `PacketInterchange`：也可以在各点任给不同自由超滤；各自求替代坐标的超积真共尾度，再模原 U 取积，所得仍为 τ。没有交换 Fubini 两个量词的顺序。
- `UniformPacketCut`、`PacketFusion`：固定 U 后得到同一无界高度集 R 和同一截点 χ。在 R 上，对每个下界 ξ<χ，U 几乎处处最终越过 ξ；对每个无界 S⊆R，U 几乎处处在 S 上无穷次回到 χ 以下。不可把“对每个 S”移至 U 量词内部。
- `PacketSiteClub` 的 `FiniteRowClub.prescribed_packet_of_failure` 在 ω+1 结论失败时给出原序列的真实截点 χ=k(t)，其中 cf(t)=ω、χ<τ≤pp(χ)。原 U 集中于 t 之前，上述两个性质可以直接改写为替代基数下标 p(i,n) 对原下标序 t 的逼近。这并未排除这样的截点。

## Sh:805 2.7：保持两个指定边际的耦合与单值选择

见 [Gitik–Schindler–Shelah, Theorem 2.7, pp.10–11](https://shelah.logic.at/files/199386/805.pdf#page=10)。
`FiniteRowClub.coupling_of_failure` 进一步刻画原 ω+1 结论失败会出现的同一个坏标 τ。由此得出的限制并未排除这种坏标，不是对原文全定理的宣称。

- `SlalomCoupling`、`CoupledCofinalities`、`CoupledPacketCut`：先给定任何水平见证 U，它确定无界高度集 R 和截点 χ=k(t)。再任给含 R 的自由高度超滤 D，可取一个积集超滤 W，两边际恰为 U、D，且对每个 g: I → ℕ，W 几乎处处 n>g(i)。原行 k(i) 和替代行 k(p(i,n)) 都取第 n+1 个后继，**模同一个 W** 的真共尾度均为 τ；替代标签趋于 χ，i≤p(i,n)<t，替代下标从下方趋于 t。没有将两个超滤的作用顺序互换。
- `PacketSelector`、`SelectorEscape`：在指定 D 下，存在使替代下标仅依赖高度的耦合，当且仅当存在有限个函数 q: ℕ → I，使对每个 D 大集 S，U 几乎所有 i 都有无界多个 n∈S 同时满足替代标签小于 χ 且 p(i,n)=q(n)（q 可在这些函数中变化）。若不成立，任意有限列表在某个 D 大集上被 U 几乎所有 i 最终避开（限于截点下方）。没有把逐层有限误用为一致有界。
- `CountableCoupling`、`GraphPacket`：若允许每个无界 S⊆R 自选含 S 的 D，连原下标 i 都可由 n 单值读出，当且仅当 U 含可数集。此时原下标 r(n) 将 D 精确推回 U，替代下标为 p(r(n),n)。`Examples.lean` 在序列长度 ω₁ 时由 t 的初段可数直接得到这个结论，不增加有限包宽度假设。

## Sh:805 2.7：同一个水平超滤上的可数多图与有限窗

对照 [Gitik–Schindler–Shelah，Theorem 2.7](https://shelah.logic.at/files/199386/805.pdf#page=10)。
`FiniteRowClub.graph_sums_of_failure` 从原正有限行假设及 ω+1 结论的失败推出进一步限制；它不是无条件原定理的证明。

- `GraphLocalization`：同一个小支撑上的有向超滤族正好命中上生成元，并在定向尾部依次避开每个低生成元，则小规模的 Fubini 和已经能实现目标真共尾度。用 `smallOn_maximum`，对尾部得到的最大值再取最小，依赖的是共同支撑的大小，不要求所有超滤的标签构成渐进族。
- `GraphSum`、`PacketGraphSum`：在已选的水平超滤 U 上，给每站任意共尾高度集及逐站下界，存在可数多幅高度图 fₓ。每幅图在同一个 U 上给替代行的真实共尾度 bₓ；可数指标集上的一个外层超滤 V 给 tcf(∏ bₓ/V)=τ。这里 τ 是同一坏标，U 可以预先指定，水平集本身不必可数。没有声称任一单图的值就是 τ。
- `PacketGraphWindow`、`PacketGraphClub`：能给所有图一个共同的逐站有限上界 G（对每幅图，U 几乎处处 fₓ(i)≤G(i)），当且仅当存在模 U 趋于无穷的自然数函数。序列长为 ω₁ 时自动成立。界可随站移动，图量词放在 U 外；不把它误读成全体站共用一个自然数上界，也不交换两层超滤。

## Sh:805 2.7：任意预定水平邻域内的一幅同谱高度图

对照 [Gitik–Schindler–Shelah，Theorem 2.7](https://shelah.logic.at/files/199386/805.pdf#page=10)。
`FiniteRowClub.single_graph_of_failure` 是原正有限行前件加上 ω+1 结论失败的必要后果，并非对该失败的排除。

- `FullGraphRefinement`、`FullGraphSpectrum`：在每个大小至少为 θ 的候选域上，先极小化全大小子域的最大谱，得到在每个全大小子域上仍实现的标签。至多 θ 个处方各保留 θ 多站，可同时改成互不相交的域；用 θ×θ=θ 的逐点递归，不假设 θ 正则。
- `SingleGraphLimit`：在 U 大集合的最小基数 θ 上，同时沿 U 大集收缩及任意逐站高度下界增大来逼近目标。利用共同站域×自然数的大小仍为 θ，`smallOn_of_generator_limit` 把所需处方压到至多 θ 个。拼接后是一幅单值高度图。
- `GraphGeneratorTransfer`、`SinglePacketGraph`、`SingleGraphClub`：对每个原水平见证 U、每个预定 U 大集合 Z 和 U 几乎处处共尾的任意高度约束 Hᵢ，有一个仍使 Z 大的水平超滤 W 和一幅图 g。ω+1 行、有限变行 g(i)+1 及其有限包替代行在同一 W 上的真共尾度均为原坏标 τ，且 g(i) 模 W 趋于无穷。W 可依赖 Z 和 H。这里不声称能固定 W=U，也不把变行改成固定正整数行。

## Sh:805 2.7：按预先指定的任意可数站序号逐个严格递增

对照 [Gitik–Schindler–Shelah，Theorem 2.7](https://shelah.logic.at/files/199386/805.pdf#page=10)。下面是对假想反例的进一步限制，尚未排除该反例。

- `strict_height_barrier` 先从各序号上的共尾允许集确定下界；只要稀疏指定值高于本序号的下界而严格低于下一个指定序号，就能在所有空档内插，得到逐个满足允许集要求的严格递增函数。
- `strict_height_refinement` 对可数多张图各在无穷多站保留指定值，同时插值。`strict_graph_limit` 将之用于稳定谱块，保证同一个极限标签，不另取较小的混合坏标。
- `FinitePacketMap.strict_graph`：原超滤有可数支撑时，支撑的单射序号可任意预定，包括 ω 梯的原枚举逆。每个序号有独立共尾的高度菜单；最终整条自然数高度序列严格递增，每个序号都满足菜单。可重选水平超滤，但三列在重选后的同一超滤下都给原标签。
- `FiniteRowClub.strict_graph_of_failure`：当序列长为 ω₁ 时，给出的同一坏标有一份预先确定的可数载体，对所有原水平见证都大。不要求预定支撑本身是 ω 梯，也没把给定单个超滤上的真实共尾度提升到模有限。
- `SinglePacketGraph.inverse`：若高度在大支撑上单射，推向自然数得到自由超滤，并有从高度回读原站的映射，两者在相应大集上互逆。这不是要求高度超过每个逐站函数的联合律。
- `FinitePacketMap.ladder_graph`：给定任何一一枚举 e 且原超滤集中于其值域时，能在枚举上直接输出自由超滤 D，三者的站超滤严格取 e 的 D 推前。

## Sh:805 2.7：同一条递增 ω 梯上的全部水平谱和严格增图

对照 [Gitik–Schindler–Shelah，Theorem 2.7](https://shelah.logic.at/files/199386/805.pdf#page=10)。
这是反设下的必要条件，不把文中的任意前缀直接视为 Fréchet 真共尾积。

- `increasing_trace`、`synchronized_frechet_trace`：对良序上的同一非主超滤、可数多积以及每积的一个下界，若在给定大集上每积只实现可数多种严格更低的谱值，则存在一条严格递增 ω 梯。每个延伸梯上模有限理想的超滤给出的谱值，都在指定下界与原谱值之间。上下界重合时，梯上的模有限理想本身已给出真共尾度。
- `horizontal_ladder`：令 δ=ω₁，固定有限行共用的 club，在终行取小于 μ 且不在全局终行值域的最小谱值 τ。对每个实现 τ 的原水平超滤、任意大邻域以及预选的 ρ<μ，可把梯子选在该邻域内，**同时**保留每个原值小于 μ 的水平行（含终行）的真 Fréchet 谱值。若原值 b≥μ，不假设它也有可数低谱，只断言所有延伸的新值落入 [ρ,b]。
- `FiniteRowClub.synchronized_ladder_of_failure`：先规定这条梯，再任意选逐站共尾的高度允许集；同一严格递增高度图的原站、混合行、包替换三种积仍同时给 τ，所选自由超滤还满足以上全部水平行约束。没有要求原超滤包含新梯，也没有交换两个积的次序。

## Sh:805 2.7：在一张高度图上保留整个混合谱向量

对照 [Gitik–Schindler–Shelah，Theorem 2.7](https://shelah.logic.at/files/199386/805.pdf#page=10)。
下面是反设的必要后果，不是无条件 club 结论；特别地，不把任给初段的积赋予一个未证的 Fréchet 真共尾度。

- `finite_joint_localization`：同一进展积上的有限份生成元极限，各份支持至多 κ、κ 小于每一因子时，共用一个至多 κ 项的 Fubini 外超滤。对每一轮已得的和再作一次标量局部化，较早的真共尾度由 `JechSystem.tcf_sum_of_eventually` 保留。
- `joint_graph_traces`、`graph_law_of_refinement`、`graph_readouts`：给定站与高度对上的超滤 W，κ 为第一边大集最小势且无限。对任意至多 κ 个预定读数（到同一进展数组的映射），在一张高度图和同一个新站超滤上同时保留它们各自的真共尾度，并分别保留至多 κ 个 W 大集。先对有限读数包构造共同稳定的满势子迹，再在所有包之间匹配处方；有限包的向上超滤最后合流。κ 可奇异。不声称保留 W 的整条边缘超滤。读数既不需要随高度发散，也不要求标签小于 μ。
- `CoupledPacket.readouts`、`CoupledPacket.strict_readouts`：在保留原终行、混合源和替换三份 τ 之外保留以上读数。可数支持时可按任意预先指定的单射排名严格递增。例子把全部固定有限行同时作为读数；与前一节的差别是这里保留所选超滤上的精确值，不把它宣称为整个梯上的模有限尺度。
- `JechSystem.block_agreement`、`JechSystem.block_mismatch`：若原包替换的标签 τ 与其替换站终行标签 ν 不同，取同一生成元 B(min(ν,τ))。在一个 W 大集上，两读数在该生成元中的归属不同；在每个给定的 ω 块（所有具有相同 κᵢ⁺ω 的站）中，这种不同只可能出现在一个有限高度界以下。这个界可以随块变化。
- `FiniteRowClub.gate_of_failure`：先定公共 club、非法 τ 和替换表，再任取原水平见证、确定切点并任选经由给定高度集的自由超滤，得到实际的联合见证 W。替换站终行标签 ν 与上述大集在附加读数之前选定，同一新图仍保留它们。仍需排除跨块高度界无统一控制的情形，且 ν=τ 本身也不是原矛盾。

## Sh:805 2.7：不换水平超滤时，失败的高度共尾列与隐含的 pp 截段

对照 [Gitik–Schindler–Shelah，Theorem 2.7](https://shelah.logic.at/files/199386/805.pdf#page=10)。这是对原反设的必要条件；不是无条件 club 结论，亦未把任意给定前缀当作模有界真共尾积。

- `HeightCofinality.rising`、`height_dichotomy`：固定 U 和图的任意允许条件 P。θ 为自然数高度积模 U 的真共尾度。若高图均落入 τ 的生成元，并对每个较低标签各存在一个最终规避阈值，则要么有一个统一阈值使全部更高的允许图都给 τ，要么存在 θ 长的允许图列，模 U 严格递增且共尾，其实际真共尾度 b 也逐项严格递增且小于 τ。选法是先取当前阈值上能达到的最小低标，再越过该标整条纤维的上界。没有使用因子逐点增大就会使真共尾度增大的错误推理。若原支持宽 κ 小于所有因子，后一情形下 b 的任意共尾子列均有至多 κ 个坐标实现 τ。
- `tail_tcf_of_eventual_capture`、`RisingSpectrum.limit`：χ=sup b 有共尾度 θ。若 θ<χ，则 χ<τ 且原 b 模有界理想的真共尾度为 τ。证明直接把“每共尾集都实现 τ”用于 τ 生成元的补和每个低理想成员；若初段不进展，仅重复第一个足够大的因子后再转回原积。χ=θ 时保留正则极限分支，并未断言非进展全积上的真共尾度。
- `FinitePacketMap.prescribed_law`：在任意进展行阵列上，给定终行的实际 U 和有限替换包，成功分支同时给原站和原高度的替换两积的 τ，仍在同 U 上。P 可以要求逐站高度来自任意共尾菜单。图高比较按 U，阈值可以依赖站点。若 P 太窄，成功分支允许空真。
- `FiniteRowClub.law_escape_of_failure`：δ=ω₁ 时，对原反设选定同一坏标、同一有限包和可数承载集后，再给任意实现它的 U 和任意 P。θ>ω。后一分支在 χ 下有一个没有原终行或任何有限行标签的末段；对 b 的每一共尾子列，此末段里共尾多个该子列的极限 ν 都是可数共尾奇异基数，且 τ 在 ν 上有真实可数表示，特别地 pp(ν)≥τ。这里没有假设所有混合标签均为纯行标签，也没有把一张重新选 U 的图算成原 U 的图。

## Sh:805 2.7：在同一超滤上确定坏图分界，何时可以交换两次真共尾度

对照 [Gitik–Schindler–Shelah，Theorem 2.7](https://shelah.logic.at/files/199386/805.pdf#page=10)。以下是原假设下失败的必要条件，不是原无条件结论。把终行非法值记为 τ，固定实现它的站点超滤 U。高度图 g 若使原站第 g(i)+1 个有限后继的积模 U 真共尾度不等于 τ，就称为坏图；不假定这些值都小于 τ。

- `HeightTrap.tcf_at_boundary`、`HeightTrap.transpose`：若图列在模 U 高度上最终严格越过每一张坏图，且外层指标势小于原数组的每个因子，就可先逐图取对 **同一个 U** 的实际真共尾度，再让这些值对外层有界理想取积，真共尾度恰为 τ。不假定各图的值单调。证明的关键是顶生成元的补和每个低生成元在几乎每个站点上只占有限多个高度；只要其上有 U 大的图，逐站取最后一次命中，就得到坏图自身给出的上界。所有超过坏图的极限避开这些障碍，进而在每个共尾子集上捕获 τ。
- `FiniteRowClub.boundary_of_failure`：把所有原有限行的 club 与任给 club 相交，先固定该处最小的非法终标，再量化所有实现其值的 U。三种情形为：(1) 模 U 有最后一张坏图，其高度必趋于无穷；(2) 有趋于无穷的坏图、没有最后一张，得到模 U 严格递增且在坏图中共尾的坏图列，最终均趋于无穷，实际真共尾值也严格递增并小于 τ。若列长小于每个因子，该值列模有界有真 τ。列长是坏图截段的共尾度，未必是整个高度积的共尾度；(3) 所有趋于无穷的图均给 τ，此时可对原来每个固定有限行的真实 U 值 b(n) 作上述换序，b 本身模有限有真 τ。这里 `ULift ℕ` 只用于 universe 对齐。
- 在 (3) 中，高行 b(n) 都小于 τ 且等于某个原站 k(j) 的第 n+1 个后继。由 `uniform_finStep_cross` 和 `HeightTrap.block_escape`，给定任意原站 i，充分高的所有此类 j 都满足 k(j) 的 +ω 块不同于 k(i) 的 +ω 块。例子同时避开任意有限个预定块。没有把无条件的双重换序或任给前缀的模有界真共尾度作为前提。

## Sh:805 2.7：同终标的相邻高度真跳跃或整矩形尾

[Gitik–Schindler–Shelah，Theorem 2.7](https://shelah.logic.at/files/199386/805.pdf#page=10) 在 cf κ = ω₁ 时，`FiniteRowClub.adjacent_of_failure` 对任给 club 给出以下失败的必要条件。仍先固定共同子 club E 上最小的非法终标 τ。此处不声称已排除这两个分支。

- `LawPositive.refine_sequence`、`anchored_frechet_minima`：固定一个真共尾值作为锚点，只需它在给定支撑下的低谱可数。依次把每个附加产品的可实现值取最小，交其生成元，仍留有可实现的律。对递减支撑取超滤极限，再以可数个测试抽同一条严格递增 ω 梯。附加产品在梯上都获模有限的真共尾值，它们的低谱不必可数，但这些值是选出的、未指定。
- `FrechetJump`：若某个实现 τ 的站点律有趋于无穷却不给 τ 的图，则在所有这种律及图中最小化坏值。向上跳时取对应低生成元的逐站最后命中，向下跳时取顶生成元补的最后命中。得同一 ω 梯上终行与相邻两图（第 g(i)+1、g(i)+2 个后继）的真实模有限共尾值 τ、ν、ρ，且 (ν < τ 且 ν < ρ) 或 (τ < ν 且 ρ = τ)。每个延梯尾的超滤上，所有模该超滤严格更高的图分别给 >ν 或恰 τ。可同时读出任给的可数附加图列；例子选 g 的全部标准平移。
- `UniformRectangles`：若同一 τ 的所有律都没有发散坏图，则每个这样的律都得到原有限行的真换序。并且其任意大集中有一条梯，终行和整个二维矩形尾都真有共尾度 τ。矩形尾是**一个统一**的有限高度截断配合站点尾，不是各站分别取界的 Fubini 版本。若有反例超滤，其生成元障碍投影到站点后，逐站取最后命中即给同一投影律的发散坏图。此证明也适用于任何其所有超滤扩张都实现同一终标的适当站点理想。

## Sh:805 2.7：逐站截高后的整个尾片与混合谱

[Gitik–Schindler–Shelah，Theorem 2.7](https://shelah.logic.at/files/199386/805.pdf#page=10) 的进一步必要条件，不是原定理的无条件结论。

- `heightSlab K r d`：集合在几乎所有站 i 上避开每个 n ≥ d(i) 的 r(i,n) 才算小；允许删去 K-小的站，d 在开始时统一选定，之后不得依测试集再变。区别于统一常数截断的 `rowRectangle`，也区别于每个测试集另选截断的 Fubini 理想。
- `SlabBasis.alternatives`：若所有延长 K 的超滤都满足同一终标 τ 的逐列生成元条件，则或者某一整个尾片有 τ 长真尺度，或者对每个给定阈值 d 均有真实低图值 b(d) < τ。将 d 与进入顶生成元的固定阈值逐点取大，取其上仍命中的最小生成元标签。所得 b 对模 K 最终支配单调且无最大值；实现它的图和站点超滤可以随 d 变化。
- `SlabAscent.cut`、`SlabAscent.singulars`：在一条 Fréchet 梯上，χ = sup b 的共尾度介于 𝔟 与 𝔡。每个对原阈值偏序共尾的子族都以至多可数个实际低值捕获 τ；在 χ 下任意高处有余终性为 ω 的奇异基数 ν，以原子族中的低值为极限见证，且 ν 真正可表示 τ，故 pp(ν) ≥ τ。不要求共尾的仅是数值集合，也没有把 χ 自动当作奇异。
- `FiniteRowClub.slab_of_failure`：cf μ = ω₁，每个指定 club 内取共同子 club E 和最小非法终标 τ。保留任意实现 τ 的站点律的大集内同一条同步梯及原纯行两端界。在这条梯上若整个尾片结论失败，`RawSlabAlternative.mixed` 给出至少 𝔟 个互异的 <τ 真共尾值，全部由同一可数正有限行格点支撑，且不属于原序列任一整行（包括终行）的全局值域。此处没有假设可数集的 pcf 必可数。

## Sh:805 2.7：真终标切点、有限带与同梯相邻降阶

[Gitik–Schindler–Shelah，Theorem 2.7](https://shelah.logic.at/files/199386/805.pdf#page=10) 的局部下界和全局失败的必要条件。未证明原无条件 club 结论。

- `CutLaw.lower_terminal_of_uncountable`：δ 正则不可数的原场景下，设 C 满足全局各正有限行的谱限制。若 i 是 C 的不可数共尾切点，则每个集中于 C∩i 且含所有尾段的超滤对终行读出的真共尾值 ≥ (κᵢ^{+ω})⁺。不要求 C 的每个初段已有模有界尺度，也不声称上界。Examples 展示如何消费独立提供的上界。
- `CutLaw.stair`：若同一个此类超滤 U 读出 τ=χ^{+(m+1)}，其中 χ=κᵢ，则必 cf i=ω。可在 U 的一个大集 X 上用同一组发散高度 pₙ，令 M=m+1+n。每个集中于 X 的尾律均在 pₙ 读出 >χ^{+M} 的值，在任何严格更高图上却只读出 ≤χ^{+M} 的值。证明先切去有限多个低生成元，再逐站取避有限带的末高度。
- `BarrierValues.turn`：同一共尾严格递增 ω 梯上，终行与所有相邻 pₙ、pₙ+1 都有真 Fréchet 值 τ、bₙ、cₙ。或有一次从 ≥(χ^{+ω})⁺ 降至 <χ^{+ω}；或所有 bₙ 都 <χ^{+ω}，每个固定 n 之后充分晚的 j 均有 bⱼ>bₙ 但 pⱼ 模此梯最终低于 pₙ，且 b 列本身模有界的真共尾为 (χ^{+ω})⁺。所抽梯在 X 中，不声称它属于 U。
- `FiniteRowClub.stationary_terminal_cuts`：整体失败时，每个给定 club 内有共同子 club E，及 E 的驻集多个切点 i。各 i 配以更细 S⊆E 的最小非法终标 τ<μ 及其在 S∩i 的实际尾超滤。或 τ>(κᵢ^{+ω})⁺，或落上述有限带而有全套降阶结论。驻集中的切点并不共享一个 S、τ 或尾超滤。

## Sh:805 2.7：原律上的模有界真尺度，或同一非法值的后位实现

[Gitik–Schindler–Shelah，Theorem 2.7](https://shelah.logic.at/files/199386/805.pdf#page=10) 的失败分析。以下结果不等于已经排除失败。记 Gⱼ=(κⱼ^{+ω})⁺。

- `CutLaw.terminal_forward`：S 是任意迹，i 是其切点，τ 是 S 上实现的最小非法终标，由集中在 S∩i 的尾超滤 U 给出。或在同一 U 的大集 Y⊆S∩i 上已经有 τ 长的模有界真尺度；或存在 U 大的 X⊆S∩i 与真后位切点 q>i，在 i 与 q 之间一组共尾标签 Gⱼ 上有同一个 τ 长的模有界真尺度。没有可数共尾假设。
- `ForwardRealization`：每个后位标签都严格低于 τ，且由原 X 上集中至 i 的实际尾超滤给出。后位支撑的全部谱均 ≤τ，并由 X 上同切点的尾律实现。q 以上的 X 尾谱地址不再实现 τ。后位地址不保证属于 S，尤其不能擅自搬运原正有限行的谱界。
- 证明：用 τ 生成元取 X。尾谱按原地址列出，Fubini 实现把它的谱抬回 X。取最早不再实现 τ 的闭尾起点 q。在 q 以前任意晚区间仍可读 τ。一次消去 q 以上全部地址的生成元（依紧致压缩，非无限交），再删去早地址正好达到 κ_q⁺ 的例外，所有共尾延长律均被迫读 τ。
- `StableTerminal.representable`、`TerminalAlternative.near`：最终切点 q 上的 κ_q 严格超过每个更早的 κⱼ^{+ω}，以 cf κ_q 个坐标给出 τ 的普通 Γ 表示，故 κ_q<τ≤pp(κ_q)。若 τ 被从 κᵢ 开始有限次迭代 μ↦μ^{+ω} 之一所界，则实际保留原切点 i 和 U 大的支撑；否则后位情形要求 κ_q 超过所有这些迭代。
- `FiniteRowClub.stationary_forward_of_failure`：保留原共同正有限行 club、驻集多个源切点及前一节的完整有限带二分；每个切点的实际律都满足上述替代结论。

## Sh:805 2.7：不可数共尾切点的 ω² 界

[Gitik–Schindler–Shelah，Theorem 2.7](https://shelah.logic.at/files/199386/805.pdf#page=10) 的无条件局部估计。以下不等于原全局 club 结论。记 α₀=κᵢ，αₘ₊₁=αₘ^{+ω}，则 `omegaSquareStep` 为各 αₘ 的上确界，即 κᵢ^{+ω²}。

- `CutLaw.omegaSquare_lt`：设 i 是共同正有限行迹 C 的不可数共尾切点，κᵢ 奇异。任取 C∩i 上包含所有尾段的超滤 U。若其终行真值 τ<μ 不属于全局终行标签，则 κᵢ^{+ω²}<τ。不要求 τ 最小或 U 可数完备。Examples 直接从反面给出此范围内的终行谱包含。
- `HeightTrap.pure_block_exit`、`pure_iterate_exit`：给定任意有限个相邻 ω-块。对每个有候选地址的块，利用该地址处的 pp 等式，把块中所有基址的充分高纯行同时放入该块的终端生成元；遇到大于 τ 的终标则改用有限后继深度。用同一 U 逐站排除各块，阈值允许随站变化。
- `CutLaw.pure_escape_window`：对任意给定 m，可取共尾子集 X⊆C∩i 和统一阈值 d，使得对所有 n≥d 及 X 上任一尾超滤，正有限行的真值都严格小于原 τ，且来自某个 κₜ≥αₘ 的真实 n 行地址。取样只依赖不可数共尾性；不声称 X 属于 U，亦不声称改换后的终行真值不变。
- `FiniteRowClub.stationary_square_of_failure`：保留前一节的驻集源、实际尾律与最小非法值。若 τ≤κᵢ^{+ω²}，则 cf(i)=ω，且 `CutLaw.small_value` 保证在原 U 的大集上已有 τ 的模有界真尺度；若 cf(i)>ω，则有全部上述窗口。未排除可数共尾或 ω² 以上的非法终值。

## Sh:805 2.7：给定尾超滤的最后缺失高度与未命名极限

沿用 [Gitik–Schindler–Shelah，Theorem 2.7](https://shelah.logic.at/files/199386/805.pdf#page=10) 的共同正有限行迹 C、源切点 i、χ=κᵢ 和 αₘ=χ^{+ω·m}。假设某尾超滤 U 在 C∩i 上读到全局终标签以外的终行真值 τ<μ。下列结论逐个适用于任意这样的 U，不要求 τ 是最小反例。

- `CutLaw.last_of_double`：只要 τ≤α₂，在**同一 U** 上有发散高度 g。实际因子 κⱼ^{+(g(j)+1)} 的真共尾度 ν>χ、ν≠τ；对每个满足 g<ᵁf 的 f，实际因子 κⱼ^{+(f(j)+1)} 的真共尾度均为 τ。这里不强加 ν<τ，亦未改成另选子梯上的某个超滤。
- `CutLaw.same_law_edge`：若 τ≤αₘ 而不存在上述 g，则缺失高度有可数严格递增共尾链。仍用 U 读取，真值严格递增至某个 χ<ξ=αₗ₊₁<τ（0<l<m）。此列模尾滤子有真正的 τ 尺度，故给出 Γ 表示与 τ≤pp(ξ)。ξ 不能等于任何原序列 κₜ^{+ω}，否则该处 pp 等式会迫使 τ 为合法终标。
- `FiniteRowTranspose.past` 排除有限块内的无发散缺失情形。`FiniteRowClub.stationary_edge_of_failure` 由原失败假设在驻集多源切点同时保留前节的支持、最小性和 ω² 分类；低分支适用上面的结论，因为正则 τ≤χ^{+ω²} 必已被某个 αₘ 控制。

以上是失败的必要条件，未消去最后缺失高度、未命名中间极限或 ω² 以上的可能性，并非原定理的全局 club 结论。

## Sh:805 2.7：同一最大支撑、同一阈值与完整尾区尺度

仍在 [Gitik–Schindler–Shelah，Theorem 2.7](https://shelah.logic.at/files/199386/805.pdf#page=10) 的共同正有限行迹 C 上。记 χ=κᵢ，i 为极限切点，χ 奇异。若 C∩i 上某个尾超滤在终行读到全局标签以外的 τ<μ 且 τ≤χ^{+ω·2}，则：

- `CutLaw.maximal_edge`：存在一块共尾支撑 X⊆C∩i 和一个高度函数 g，使 C∩i 上每个尾超滤 V 的终行真值为 τ 当且仅当 X∈V。只用一个坏律启动，不要求 τ 为最小非法值；选择支撑和 g 在量化全部 V 之前。
- `UniformEdgeAt`：X 上的终行模有界理想有 τ 尺度。同一 g 模有界趋于无穷；X 上每个尾超滤在 g 处的有限行变高乘积都读到某个 ν>χ、ν≠τ（不要求 ν 唯一或小于 τ），任何严格高于 g 的图均读 τ。
- `UniformEdgeAt.slab_iff`：任取截断 d。对全部站 j∈X 与高度 n≥d(j) 上的实际因子 κⱼ^{+(n+1)}，把只碰有界多站的集合视为小集。这个完整乘积有真共尾度 τ，当且仅当模有界有 g(j)<d(j)。Examples 检查常值截断永远不够。这里每一站要求整个尾区，不是只在某个图上或只对 Fubini 极限。
- `JechSystem.double_screen`：χ 到 τ 间的低标筛选能同时实现，因为第一块的充分高后继均受 χ^{+ω+1} 的同一生成元控制，剩下只需有限交。`heightSlab.tcf_of_graphs` 用生成元及其补集的图测试回收完整尺度，不假设任意乘积超滤集中在图上。
- `MaximalEdgeAt.support_le`、`edge_le` 交换两支撑即得 X、g 模有界唯一；`FiniteRowClub.stationary_slab_edge_of_failure` 把结论接回驻集多的源切点。没有证明该局部分支不可能，也没有给出原定理所需的全局 club。

## Sh:805 2.7：任意驻集源上的终行双块跳升

[Gitik–Schindler–Shelah，Theorem 2.7](https://shelah.logic.at/files/199386/805.pdf#page=10) 的正有限行假设保持原有的全局值域，纵向 pp 等式仍只在 κⱼ^{+ω}。若终行 club 结论失败：

- `FiniteRowClub.stationary_terminal_jumps`：任给驻集 C，驻集多 i∈acc(C) 上有一个包含 C∩i 及 i 下每一尾段的超滤，**原终行** κⱼ^{+ω+1} 沿此律的真共尾度严格超过 κᵢ^{+ω·2}。这既不是普通 pp 的估计，也不只是在前缀某个有界部分上的见证。
- `FiniteRowClub.stationary_jump_systems`：先选驻集 E⊆C 及固定 d。对 E 的**每个驻集**子迹 T，都有驻集多 i∈acc(T) 满足：每 n 可选 m≥max(d,n)，在同一 T∩i 上选尾律 Aₙ，使 κⱼ^{+(m+1)} 沿 Aₙ 的真值至少为 (κᵢ^{+ω})^{+(m+1)}。允许 m 与 Aₙ 随 n 变。每个延伸 `(Ideal.finiteSet ℕ).fubini A` 的超滤对偶都保留 T 及全部尾段，且原终行真值均严格越过双块。
- `TracePlateau.transfer` 用中间驻集的极限点反射有限窗，而非取驻集的可数交；同一行生成元的统一纵向阈值把逃逸提升为对所有低终标生成元的最终回避。故 `FiniteRowClub.omega_of_stationary_tail_bound` 只需在一个驻集源上、在 club 多切点测试全部终行尾律，无须控制有界子迹或 κᵢ 本身的 pp。
- 接收点未必属于源驻集；跳升值未必低于 μ 或为非法标签，未得原定理无条件结论。

## Sh:805 2.7：把双块跳升与同一个非法值联系起来

[Gitik–Schindler–Shelah，Theorem 2.7](https://shelah.logic.at/files/199386/805.pdf#page=10)。记 Θⱼ=κⱼ^{+ω+1}。任给起始 club，`FiniteRowClub.receiver_data` 先在其中固定共同迹 C、子 club D、同一行生成元系统 B、递增的驻集列 Pₙ（并为 C）、各层统一纵向阈值 r(n)，以及放大指标 f(n)≥n。之后才对 D 上的切点 i、含全尾段的 U 和终行真值 τ 量化。无需假设 τ 为最小非法值。

- `ReceiverTests.same_cut`：若 Θᵢ<τ，则对每个充分大的 n，**同一个 i** 都有 P_{f(n)} 上的 `TailJumpSystem`。因而若 τ≤κᵢ^{+ω·2}，同切点还有一个严格更大的终行真值。两个超滤所用子迹可不同，但均在同一个 C 内。
- `ReceiverTests.lower_sites`：若 τ<Θᵢ，则**每个固定 n**，原 U 几乎处处的 j∈D∩i 不在 P_{f(n)}，且 P_{f(n)} 在 j 的所有尾律终值均严格超过 Θⱼ，并有整套双块高跳律。此处不是对 n 的可数交，也不把 j 换成 i。若 U 大集上可实现 Θⱼ，沿原 U 做 Fubini 和就会在固定阈值层上读回过低的 τ。
- `cross_packet_reflection`：中间切点不必属于首个源层；先在源层 Pₙ 上测试有限包，再在更大层 P_{f(n)} 里吸收驻集多中间点。只交可数个 club，不交驻集。由此 `FiniteRowClub.stationary_linked_receivers` 在假设原结论失败时，保留驻集多个源切点、各自子 club 上的最小非法值、同一个 U 以及双块分支原有的最大末高度支撑。
- 双块高值并不自动小于 μ，也未被证明非法；该模块没有消去两个分支。

## Sh:805 2.7：不可被 club 消去的遗漏点，或整个前缀的最大真值

[Gitik–Schindler–Shelah，Theorem 2.7](https://shelah.logic.at/files/199386/805.pdf#page=10) 的原正有限行与逐点 pp 假设下，记 Θⱼ=κⱼ^{+ω+1}，缺标指小于 μ 却不在原 Θ 值域的真共尾度。`FiniteRowClub.omissions_or_tops` 从结论失败给出任意起始 club 内的共同迹 C、子 club D、同一生成元 B 和驻集层 Pₙ，且至少满足下列一支：

1. 统一选 d，驻集多个 l∈P_d∩D 的 H_l={j∈D : l<j 且 (l,0)∉B_{Θⱼ}} 驻。对**每个** j∈H_l、**每个** n≥d，P_{f(n)} 在 j 上有 `TailJumpSystem`。并且对任意再给的 club A，存在 H_l∩A 上的真实终行缺标尾律 U，其值 τ 仍使 (l,0)∉Bτ。不是把不同 n 的 U-大集直接取可数交；是以同一个遗漏点，经传递性同时处理一条尾段。
2. 有 club R⊆E⊆D。对 R 上任意缺标尾律，切点 i 下**整个** E∩i 的所有终行谱都 ≤ 该缺标 τ，不限于无界子迹。τ 在此切点唯一，严格大于 κᵢ^{+ω·2} 且小于每个 j∈R、j>i 的 κⱼ；驻集多 i∈R 确有这种缺标。对角交先使所有遗漏点在任意 club 再缩下均有见证；若这些点非驻，缩到 E 后便得到全前缀包含，再在 E 内做嵌套的固定阈值测试排除低最大值。

两支均为原失败的必要分类，未逐支导出矛盾，未完成无条件转移。

## Sh:805 2.7：逐高行逃逸，或在同一个理想上同步所有有限块

在 [Gitik–Schindler–Shelah，Theorem 2.7](https://shelah.logic.at/files/199386/805.pdf#page=10) 的正有限行与逐点 pp 假设下，记 Θⱼ=κⱼ^{+ω+1}、αₐ(i)=κᵢ^{+ω·a}。若 ω+1 行的原结论失败，`FiniteRowClub.coherent_jump_alternative` 从任意起始 club 内取得共同迹 C 及驻集 E⊆C，并给出至少一支：

1. 在 E 的一个驻集子集上，每个充分高的有限行 m+1 都有 C∩i 上的尾超滤使真值至少为 α₁(i)^{+(m+1)}。起始高度统一，超滤可以依赖 m。
2. 先固定递减的驻集 Sₙ⊆E、窗口 [pₙ,qₙ]（pₙ≥n）与标记 ε。再任取 club A，在 A 的一个子 club 的每个切点 i，令 J 的小集为某个 Sₙ∩A∩i 上有界的集。`StationaryPackets.coherent` 给出 Θ 模 J 的真共尾度 τ，恰是整个 C∩(ε,i) 终行谱的最大值；尤其它不依赖于后来选的 A。这样的 i 中驻集多个有 τ>α₂(i)。
   - 若 τ>Θᵢ，则对每个延拓 J 的超滤对偶 U，所有充分靠后的窗口各有 m∈[pₙ,qₙ]，使原第 m+1 行在**同一 U** 的真共尾度 ν 满足 α₁(i)^{+(m+1)}≤ν≤τ。
   - 若 τ<μ 且不在全局 Θ 值域，则 τ>κᵢ^{+ω²}，并且上述第一个块可以换成任意 αₐ(i)。无需假设 i 的共尾度不可数；起始窗口仍可依赖 a 和 U。

这里没有取可数个驻集的交作为支撑，没有把各个不同的尾超滤直接合并为一个。第一支未统一所有超滤；第二支的前缀最大值未必非法，也未排除更小的非法值。两支均未排除，故并非原定理的无条件转移。

## Sh:805 2.7：同一尾超滤上的全部充分高行

在 [Gitik–Schindler–Shelah，Theorem 2.7](https://shelah.logic.at/files/199386/805.pdf#page=10) 的正有限行与逐点 pp 假设下，设 Θⱼ=κⱼ^{+ω+1}，第 n 行为 fₙ(j)=κⱼ^{+(n+1)}。若原 ω+1 行的结论失败，`FiniteRowClub.stationary_full_rows` 对任意驻集 C 给出统一 a，驻集多个 i∈acc C 上各有**一个** C∩i 的尾超滤 U，满足

- τ=tcf(∏Θⱼ/U)>κᵢ^{+(ω+ω)}；
- 对每个 n≥a，同一 U 上的 νₙ=tcf(∏fₙ(j)/U) 满足 κᵢ^{+(ω+n+1)}≤νₙ≤τ。

这同时加强「无界多个 n」「逐窗口某 n」「每行分别取 U」。可允许 cf(i)=ω；U 可以依赖 i。τ 不保证是原先的缺失标签。

**证明接口。** 对任意有限 N，在较小切点 t 的充分晚每个锚点 j 上，只用一个内律，令第 n≤N 行的真实生成元同时含对应地址 (j,n+1)；若坏锚点共尾，取集中于它们的尾律与有限多个大集相交，矛盾。每个 N 各用一次 Fodor 得驻 E_N 和界 ε_N；只交 acc E_N 与界后的 **club**。对锚点 j<i，排除所有不含 (j,n+1) 且标签 γ<μ 的第 n 行生成元测试。若某有限批覆盖尾，取它们的最大行号 N，挑更晚的 t∈E_N 及上述共同内律，有限择一得真标签 ν≤γ。由原有限行条件 ν=fₙ(s)，闭性给 (s,n+1)∈Bγ，光滑性反推 (j,n+1)∈Bγ，矛盾。故 `TrueRowsBelow.anchor` 同时排除全部禁集。这里 s 未被假定等于 t。

在驻集自入高度平台上，终行跃升给出一个不在 B_{Θᵢ} 的锚点。由逐点 pp，其所有充分高行也不在 B_{Θᵢ}；若某高行值小于指定下界，则它实际是切点 i 上高度 m≥n 的有限标签，反射与光滑性立刻矛盾。`TracePlateau.stationary_full_rows` 还可在驻集上固定同一锚点和起始高度。`FiniteRowClub.omega_of_recurrent_short_rows` 是反向充分条件，不是无条件解决 2.7。

## Sh:805 2.7：前缀极大缺标在任意共尾度的严格 ω² 界

[Gitik–Schindler–Shelah §2.7](https://shelah.logic.at/files/199386/805.pdf#page=10)。令 Θⱼ=κⱼ^{+ω+1}，fₙ(j)=κⱼ^{+(n+1)}，αₘ(i)=κᵢ^{+ω·m}。保原正有限行与逐点 pp 假设。这里的缺标是 τ<μ 且不在整个 Θ 的值域，绝不仅是不在所选 club 的值域。

* `TerraceReflection.above`：将输入 club C 细化到 D。任意 D∩i 上的尾超滤 U 若真给缺标 τ≤κᵢ^{+ω²}，则 U 几乎每个锚点 j 都有一个反射尾超滤 V（在 C∩i 上），Θ 和每个充分高 fₙ 在同一个 V 上的真值全部严格大于 τ。这时 V 不可能等于 U。
* `TerraceReflection.prefix_square`：若 τ 是包含 C 的一段较宽前缀上的 Θ 谱最大值，必有 κᵢ^{+ω²}<τ。更精确地，逐个 m，U 几乎每个 j 都能选一个反射 V，使它的终值 σ≤τ。对所有充分大的 n，原 fₙ 在同一 V 上的真值等于某个 fₙ(tₙ)<τ，且 αₘ(i)≤κ_{tₙ}，fₙ(tₙ)≤σ。V 与起始高度都可依赖 m,j。
* `FiniteRowClub.omissions_or_square`：套回前缀极大值分支，保持原生成元与分离条件。所有实际细化尾律上的缺标均得上述严格界，并有驻集多个缺标切点。持久遗漏分支不变。

机制是先在每层驻平台做有限行反射，只交所获的 club；由外律的逐块避让，先定 m 再选 j，再在覆盖 j 的平台取 V。只要这些值被 τ 压住，真实高行在原行谱中的地址就逐项越过第 m 块。此处不对 U 作可数交，不假设 cf(i)>ω，不把小缺标的高竞争值误写成另一个缺标；两个分支均未排除。

## Sh:805 2.7：同一外律上的终值剖面与具名投射

[Gitik–Schindler–Shelah，Theorem 2.7](https://shelah.logic.at/files/199386/805.pdf#page=10) 的前缀极大值分支。保留 Θⱼ=κⱼ^{+ω+1}。在原分离 club R 内一次取子 club T。对 T∩i 上**每个**给出缺标 τ 的尾超滤 U，`ReceiverData.exact_panels` 给出一列先于 m 固定的 Vⱼ 和 bⱼ=tcf(∏Θ/Vⱼ)。每个 Vⱼ 都是 R∩i 的尾律，且

* bⱼ≤τ，tcf(∏b/U)=tcf(∏Θ/(U⋆V))=τ；
* 每个固定 m，U 几乎处的 Vⱼ 在每个充分高的原行 n 上给出 fₙ(t)<τ，且 κₜ≥κᵢ^{+ω·m}，fₙ(t)≤bⱼ；
* 或者 U 几乎处 bⱼ=τ，或者存在**一个**映射 g 令 U 几乎处 bⱼ=Θ_{g(j)}<τ，且同一 g 对各 m 均有 κ_{g(j)}>κᵢ^{+ω·m} 在 U 几乎处成立。此时 g∗U 在严格后方 l 处给出**同一个**真缺标 τ，κᵢ^{+ω²}≤κₗ<τ，l 不要求在 R 中。

上界来自同一较宽前缀。若复合值较低，其低生成元在几乎每个内律上被看到，逐锚点回读即压低原外律的值。这里不要求 τ 是最小缺标，也未从对每个 m 的 U 大集断言可数交仍为 U 大集。两分支均未排除。

## Sh:805 2.7：由原切点的真尾标签产生后方可数共尾切点

[Gitik–Schindler–Shelah，Theorem 2.7](https://shelah.logic.at/files/199386/805.pdf#page=10) 的主导前缀分支。与普通前缀谱的区别：`TailAddress k R i n t` 要求在原 R∩i 上有一个包含**每一条严格尾段**的超滤，真值恰为同一高度 fₙ(t)。不能靠有界片支付。

`ReceiverData.tail_packets` 同时处理终值剖面的两种情形。细化一次 club 后，每个原外律缺标 τ 都有 l>i，cf(l)=ω，κᵢ^{+ω²}≤κₗ<τ≤pp(κₗ)。每行取有限个原切点的真尾标签 Gₙ，有一无界 Z⊆ω，使任一无界 S⊆Z、任一 ξ<κₗ，在 S 的这些标签中只留 ξ 与 κₗ 之间的项，仍可实现 τ；并且 Z 中每个充分大的 n 都有 ξ<κₜ<κₗ 的这种地址 t。

证明按每一高度在原切点尾滤子的对偶理想上做有限覆盖，先选能同时读出原站与内律的真尾地址；缺少这种地址的地方暂由普通前缀补齐。用同一外律的有限交表明这些补位在取持久包时可全部舍去，且每一 ω·m 块被越过。没有把可数个大集直接相交，也没有断言 l 属于 R 或已经有 τ 出现在 l 的终行。仍未证明原定理。

## Sh:805 2.7：单层实现，或原前缀的统一可数投射

[Gitik–Schindler–Shelah，Theorem 2.7](https://shelah.logic.at/files/199386/805.pdf#page=10) 的主导前缀分支。记 R_d 为 R 中从第 d 行起都落在自身终行生成元内的站。由逐点 pp，R_d 递增并覆盖 R。这里不是改动输入的 club。

`ReceiverData.uniform_atlas` 一次取子 club T。对 T 的切点 i 和较宽前缀的最大终值 τ<μ，或者某一 R_d∩i 上的尾超滤真给出 τ，或者有一列**有限表** F_d。每项 s∈F_d 都是 Θₛ<τ 且由原 R_d∩i 真尾律给出的终地址；低层每项的生成元都包含在随后各层某一项的生成元内。整个可数表的全谱都由 R∩i 的尾律给出，严格小于 τ 的值全都是合法终标。

后一情形中先给每个 j∈T∩i 固定门槛 a(j)。任给 d(j)≥a(j)，可选 g(j)∈F_{d(j)}，使每个原缺标律 U 都由同一 g 送到严格在后的可数共尾切点，仍读原 τ，且新基数至少 κᵢ^{+ω²}。门槛和映射均先于 U；接收切点可随 U 而变。这里用生成元包含比较两个积，不把逐项不等式当真共尾度单调性。若 τ 已在任意一层实现则不声称有此投射，也未排除上述两支。

## Sh:805 2.7：纵阈门控的有限行表与完整 Fubini 边缘

[Gitik–Schindler–Shelah，Theorem 2.7](https://shelah.logic.at/files/199386/805.pdf#page=10) 的主导前缀分支。沿用 R⊆E，Θⱼ 为终行，R_d 为第 d 行起所有有限因子都进自身终行生成元的站。这里 n 从 0 起，第 n 行指 κⱼ 的第 n+1 个后继。

`ReceiverData.guarded_edges` 先选一个反射子 club T，不随门槛改变。对 T∩i 上原缺标 τ 和任意趋于无穷、逐项 q(n)≤n 的门槛表，有限表 Gₙ 的每个地址 s 都由 **R_{q(n)}∩i 的真尾超滤**在第 n 行给出，值严格小于 τ。任一共尾高度集的这些有限表仍给出 τ。可取一个更晚的可数共尾切点 l，κₗ 至少跨过 κᵢ 的 ω² 个后继。

`GuardedEdge.lift` 在给定的共尾高度集 Z 上，对任意含 Z 和所有尾的超滤 J，先取外超滤 H，严格推回 J，因子由下趋于 κₗ 且真共尾度为 τ。再任选所有地址的上述真见证 W，H⋆W 在原 R∩i 的 Θ 行仍给出 τ。更强地，任一 H 只要支撑该表且表值为 τ，结论就成立；各内律的终值函数 c 也满足 tcf(c/H)=τ。

关键是不预设统一有限低盖。若合成边缘见 B_ν，门槛与光滑性让几乎所有内律在指定行见 B_ν，闭性把真实地址送回同一 B_ν，故表值≤ν；原前缀极大给反向界。此法**不**推出每个内律的终值都是 τ，不要求同一内律保其他行，也不消除缺标。

## Sh:805 2.7：固定纵阈的整片谱与真正无界的替代门槛

[Gitik–Schindler–Shelah，Theorem 2.7](https://shelah.logic.at/files/199386/805.pdf#page=10) 的主导前缀情形。对 T 的第 d 层 T_d（从 d 起所有因子都进入自身终行生成元），`addressSlab` 取所有 n≥d、所有能用 T_d∩i 真尾律在第 n 行实现的全局地址 (s,n+1)。这不是只取一份既定见证。

`ReceiverData.floor_dichotomy` 给出两个互斥方向。若某固定 d 在每个子 club 上仍有终行缺标，则先固定这个 d。此后每个子 club T 都有切点 i 和真缺标 τ，在上述整片谱内实现 τ。还有更晚的可数共尾接收点以及逐行有限表，**同一 T_d** 支撑所有内律。对所有充分高的固定行 m，任意外超滤 H 下，内律在第 m 行的真值函数模 H 与压平后该行真值相同，均严格小于 τ；但随表变动的对角行与终行可在同一个 H 上给出 τ。

若没有这样的 d，只交可数个 club 得到 T，使每个缺标 τ 在任意固定层都不能实现。每层 d 的全部晚行地址此时均由**一份**有限低终标生成元盖住；盖可随 d 改变。因此每个读 τ 的外律都避开这一整片，任意共尾高度集删去整片后仍有 τ。对每个固定 d，每个充分高行至少有一个地址不能换用任何 T_d 尾律实现；这同时允许事先指定趋于无穷的慢门槛。此结论不对同一超滤取可数交，也未排除任一分支。

## Sh:805 2.7：所有有界层终地址的共同最右切点

沿无固定层分支，固定原 R 和切点 i。记 Θ 为终行，Y 为所有可由某一个 R_d∩i 上的原尾超滤实现的终地址，即 y∈Y 当且仅当某个这样的真值为 Θ(y)。Y 不要求可数；也不要求读出律同时集中到所有层。

* `ReceiverData.last_floor` 先固定一个子 club。对于它上面的每个原非法真值 τ，存在一个 β>i，cf β=ω，κᵢ 的 ω² 次后继不大于 κᵦ，且 κᵦ<τ。β 是整个 Y 与一套逐层有限地址表并集共同的最右 τ 切点：两边都有 β 下延尾的真 τ，Y 在 β 及以上的整块不再有 τ。上界用各层生成元沿同一读出律抬起，不是从子表单调性倒推。
* 这个 β 先于任何可发散的阈表 q、有限行地址包、预定高度超滤或各个内律选法。`BoundedGuardedEdge.joint_lift` 给同一 H 上的原有限行包真 τ、原终行平坦化真 τ 和命名内终值的推前真 τ。命名映射可先于 H 固定。推前切点 α 满足 l ≤ α ≤ β；相邻切点若不相等，基数至少相隔一段 ω²。
* 不断言 l、α、β 相同；同一层内律的终值严格低于 τ，没有因此给出坏值矛盾。仍为原论文第 2.7 题的必要后果，不是无条件结论。

## Sh:805 2.7：固定整列见证与纯行宽度增长

`ReceiverData.wide_failure` 保留固定层分支不动。在另一分支，固定原切点 i、终行缺标 τ 及其尾超滤 U。一次选定整族内律 V、其终行真值的标签映射及投影切点 α。任给一个 U 大集、任意起始层、任意低于 κᵅ 的起始界，都能从中选出一列严格递增的锚点 x(m)，从而得到一列**不随行号换动**的内律 V(x(m))：

* 层号 a(m) 严增；第 m 个内律在层 a(m+1) 上，终值在 κᵅ 以下，严格小于下一内律终值的基数底，且不能由层 a(m) 的尾律实现。
* 第 m 律的所有充分高行真值均在 κᵅ 以下，原地址之底不小于 κᵢ 迭代 m 次加 ω；真值不属于前一层整个混合地址片的 PCF，而不只是与某个另选的见证不同。
* 因而任意 N，这列的前 N 个固定律在所有充分高行都给出 N 个不同的真共尾度。`EscapeLine.not_thin` 否定任何共尾高度集上的一致有限宽度上限；计算的是原尾律的实际值，不是生成元盖所用的表长。

仍未排除宽度本身发散，未断言固定层分支不可能。不是原论文第 2.7 条的无条件形式化。

## Sh:805 2.7：在锚点外律下交换地点与高度

`ReceiverData.fubini_exchange` 沿用主导迹情形的一次反射。对所获 T 上任意终行缺标 τ 与原尾律 U，一次固定锚点内律 Vⱼ、终行真值 bⱼ 和全部纯行真值 sⱼ(n)。不预先指定高度律。

* 任给逐锚点变化的自由高度律 Jⱼ，U⋆(Vⱼ⋆Jⱼ) 与 U⋆(Jⱼ⋆Vⱼ) 两种次序在原行阵上的真共尾度都恰为 τ。逐锚点颠倒后的值 cⱼ 是 sⱼ/Jⱼ 的真共尾度，U 几乎处处 cⱼ ≤ bⱼ，且 c/U 的真共尾度仍是 τ。无宽度限制。
* 上界：锚点内律在某一整尾常驻原终生成元，联合法给 Bτ。反向：若交换后的积给出更低的真值 γ，则相应生成元须在 U 大集内的无界多高度上被 Vⱼ 命中。锚点把这些原始命中逐一拉回 j，纵向 pp 与闭性给出 (j,0) ∈ Bγ，与原 U 的 τ 相斥。
* 另若取共同自由高度律 L，且 L 几乎处处同一截口真实纯行值（低于 τ）有统一有限宽度，则 U 几乎处处两内积也都恰为 τ。先在 L 内选一个有限槽，再在 U 内选同一槽；常值积下界由原阵各因子大于指标势给出，非假设。宽度只用于此项。

这不是一般超滤积交换律，未把逐高度 Jⱼ 换成主超滤，也未从各变高度值推出某个固定行等于 τ。不是第 2.7 条的无条件形式化。

## Sh:805 2.7：把自由高度律的选择移到锚点大集之后

在 `ExactPanel` 的原切点 i 和原 U 上，假设存在共尾高度集，其上所有低于 τ 的真实纯行值具有一致有限宽度（`ThinPureRows`）。`ExactPanel.narrow_trace` 一次选出一个共尾集 Z 和有限低标签集合 F，保留原切点、原内律与原始地址，不用另造同谱点。

* 在每个高度保留实际由 R 上尾律实现、低于 τ、落在 Bτ 而未落入 F 对应低盖的所有纯行地址。若还有某一个低生成元在共尾多层命中，便只取这些层、加上该低标签。严格单调保证每层的有限表至少能删去一个真槽。有限下降后，每个低生成元各自只碰有界高度。
* 这些层非空不是额外假设。原 U 的缺标避开有限低盖；纵向 pp 给最终逐行回避，锚点性质和同一 Vⱼ 把回避传给真实纯行值。上界 Bτ 由联合法、同一内律落在纵阈平台和闭性获得。
* 整个剩余地址阵模有界高度的真共尾度恰为 τ，所以所有延伸律同时给 τ。并且存在同一 U 大锚点集，逐点的纯行真值列在同一个 Z 上模有限就有真共尾度 τ；再任取 Z 上自由高度律，两个内积次序与终行都给 τ。这里先取锚点大集再全称量化高度律，不能从逐律的 U 大集直接相交得到。

仍未排除真实纯行宽度发散，也未推出单个固定行取 τ，不是原无条件第 2.7 条。

### Sh:805 §2.7：同一批锚点的真高度迹二分

[原文第 10 页](https://shelah.logic.at/files/199386/805.pdf#page=10)。在既有 ExactPanel、CutLaw 与 TerminalDefect 上，固定真实内律 Vⱼ 与其第 m 个有限行的真值 sⱼ(m)，不再预设有限行宽度或有界楼层失败。任给共尾高度集合 Z，ExactPanel.inner_order_alternative 至少给下列之一。

* 存在共尾 Y ⊆ Z，在同一个 U 大集上的每个 j，终行模 Vⱼ 及 sⱼ 模 Y 上的有限理想都给 τ；对 Y 上所有自由高度律，两个内积次序也都给 τ。
* 对每个共尾 Y ⊆ Z、每列事先指定的 U 大集 Pₙ，可选严格递增的原锚点 xₙ ∈ Pₙ ∩ T ∩ i 和一个共用的共尾 W ⊆ Y。sₓₙ 在 W 上模有限的真共尾度 qₙ 严格递增，满足 omegaStep^[n](k i) < qₙ < τ；任意有限个初始锚点在 W 的充分高各行都有两两不同的真值。

关键是先在整个剩余矩形中选最小真值，用该点自己的生成元缩高度，排除所有更小标签。已取标签可从下一轮锚点大集整体剔除，最后才对可数下降的高度集取对角；不对 U 取可数交。不保证 xₙ 在 i 中共尾，也不保证任何单行给 τ，尚未得到原第 2.7 条。

### Sh:805 §2.7：同一个外律上的逐行稳定

[原文第 10 页](https://shelah.logic.at/files/199386/805.pdf#page=10)。ReceiverData.stationary_stable_panels 在既有前缀极大值分支、原结论失败时，给一列递降子 club 及驻集多个切点。在每个这样的切点，只选一次外律 U 和原缺标 τ。U 含每一层（不声称含可数交）；每层都存在锚定内律族 V，压平后终值仍为 τ。

* 对 U 命中的每个固定纯行生成元测试，所有充分深的层里，每套这样的真实内律族在 U⋆V 上都命中同一测试。反向每层成立。门槛依测试而定。
* 逐个固定行 n，充分深层上 tcf(fₙ/U) 和 tcf(fₙ/(U⋆V)) 截到 μ 后相同；任一边小于 μ 就是精确相同。没有声称截断以上的值相等。
* 构造先用 Zorn 选择拒绝测试的集合按包含极大的一条 U。若可任意晚丢失一个命中，则对更深层候选用超滤聚点得到仍含每层、终值 τ 的律，原拒绝集合严格增大。聚点保留的是每一个共通测试；没有对 U 作可数交。

这不是所有行的统一末段门槛，也不是把压平律与原律等同，更未推出某一固定行给 τ。原无条件第 2.7 条仍未闭合。

### Sh:805 §2.7：持续固定层内同律、同地址的无截断恢复

[原文](https://shelah.logic.at/files/199386/805.pdf#page=10) 的前缀极大值分支，若同一终层 d 在每个子 club 上仍有真缺标，PersistentFloor.saturation 在该层内构造递降驻集列和驻集多个切点。每个切点同时选一条外律 U、真缺标 τ、起始高度 a ≥ d、原地址列 g；每个高度 n ≥ a，U 的第 n 个纯行真值就是 βₙ = κ_{g(n)}^{+(n+1)} < τ。

任给有限窗口 [a,N)，存在一个深度 m：

* 对每个 l ≥ m 及该层的每套真实锚定内律族 V，压平 U⋆V 和内律逐点真值的 U 积在窗口内都精确读同一 βₙ。每层确有实际内律族。
* 可以先取同一个 U 大锚点集，再任取 l ≥ m。在这些锚点上，每个适格内律 W 都命中相应生成元，第 n 行真值不超过 βₙ。这里的上界不假定逐点等号，不要求每个锚点在所有深度都能提供 W。

与上一轮不同，这里不截断到 μ，并在点态上把选律放在 U 大集之后。仍然由窗口选择深度；这并不提供任意大高度的统一深度，也没有消去缺标 τ。

### Sh:805 §2.7：在同一切点先选转移核，再选坏律、行号和迭代次数

[原文](https://shelah.logic.at/files/199386/805.pdf#page=10) 前缀极大值分支，ReceiverData.stationary_kernel 在驻集多切点 i 各给一个转移核 V。每个 V(j) 都是 i 的合法尾律；对每层 l，在 Y(l+1)∩i 的某条真尾段上，每个 V(j) 都集中于 Y(l)∩i，且将终行与所有有限行的低生成元命中反映到 j。证明在每个 j 对非空许可深度族作有向极限；只用各层的尾段，不取可数个大集的交。

固定同一 i、V，任取该层列的饱和缺标律 U（存在性在同一定理内），反复令 U₀=U、Uₘ₊₁=Uₘ⋆V。每个 Uₘ 仍是同一缺标 τ 的饱和律，拒绝的纯行测试完全相同。所有有限行在任意有限步后都保留截断至 μ 的真值。若原值 ν<μ，则压平后的值和内真值函数的外积都精确为 ν。该转移不再为某个有限窗口另选一套内律。

这里并未证明 Uₘ=U，不把逐个固定行的结论施加于随站点变化的高度图，也没有消去坏律或完成原定理。

### Sh:805 §2.7：按源站任意指定核列、步数和行号

[原文](https://shelah.logic.at/files/199386/805.pdf#page=10) 前缀极大分支，ReceiverData.stationary_schedules 在驻集多切点给一个原始缺标律 U、标签 τ 和起始内律族 V。先取各层交出的 club，再对这个交集单独做一次反射，最后在所得子 club 内选 U。因而是真正集中在交集上，不用超滤的可数完备性。

对 U 几乎每个源站 j，先在能反映到 j 的全深度内律中极大化所有行的拒绝集。再任意指派该站要走的有限步数 M(j)，以及每一步的合法通用核。不同站的步数无需有共同上界。返回律在 j 上保留 V(j) 的每项低生成元测试，包括第零行；每个低于 μ 的内真值保持不变。把任一这样的安排压平后，终行始终精确为同一个 τ。

PersistentFloor.schedules 在持续固定层也构造同一数据。SiteScheduleWitness.floor_product 允许每站另选行号 N(j)≥d，该行的内真值函数在 U 上几乎处处不变，故其 U 积的真共尾度也不变。N(j) 仍是由源站决定的参数，不直接代表落点自己的高度函数；没有证明各律相等或完成原定理。

### Sh:805 §2.7：落点自身的首个逃逸图与生成元并的真实谱

[原文](https://shelah.logic.at/files/199386/805.pdf#page=10) 的主导前缀、持续固定层分支。PersistentFloor.graph_menus 在驻集多切点一次选定源律 U、缺标 τ 和起始内律 V。其后任给有限 F⊆τ 和起始高度 d（不低于固定层），取落点 t 自己的 h(t)：从 d 起最先避开全部 Bγ（γ∈F）的高度；无此高度时约定为 d，此例外在初始压平律下为小集。

* 源站终行避开 F 时，反射给内律一处实际有限逃逸，检查此前有限多项即可。U 几乎每个 j 先确定一个 mⱼ≤h(j)，V(j) 与其后任意按站选核、走有限多步所得的内律都几乎处处满足 h(t)=mⱼ。
* 原图 t↦κₜ^{+(h(t)+1)} 而非外层行号的乘积，初始和每种安排下都精确读同一 ν≤τ，且 ν∉F。h 的任何仍在层内的自然数重编码也有各自不变的真值。
* 固定 d，将所有有限 F 得到的图值记为 X。SiteScheduleWitness.menu_union 允许事后另取任意 Jech 生成元系 B′；Bτ∩⋃{B′ν:ν∈X} 必仍真实支持 τ。否则用原 B 的有限低标盖住这部分，再用盖上的标签作为 F 即矛盾。

这里最后一条说的是生成元并的谱，不直接断言 τ∈pcf(X)，也未断言某一幅图就有值 τ。没有闭合 2.7。

### Sh:805 §2.7：解码图值组成的短真乘积，逐图调度仍保同一外律

[原文](https://shelah.logic.at/files/199386/805.pdf#page=10) 的主导前缀、持续固定层分支。PersistentFloor.graph_sums 先在驻集多切点 i 上固定源律 U、内律 V 及缺标 τ。任给有限低标屏 F 和依屏而定的起始行 H（逐项不低于固定层），可取至多 max(ℵ₀, |i|) 张有限低标屏 Gₓ，其生成元并均覆盖 F 的生成元并。每个落点按自身的 Gₓ 首次逃逸行取值，真实图谱标签 vₓ ≤ τ 且 vₓ 不在 F 中。

ScreenIndex 以原阵列的子集为索引，不扩张 universe。沿生成元并的包含锥避开每个低标；共同承载集限制于 i 以前的正行。由 smallOn_of_generator_limit、SmallOn.fubini 取得同一小外律 L，v 沿 L 的真共尾度就是 τ。ReturnedHeightFamily.returned 保证每个图分别再按站选有限步数、按站按步换合法核后，以同一个 L 展平的原阵列仍有真值 τ。这里没有断言 L 延拓每个包含锥，也没有把外乘积压成一张图或一条定行，更没有证明 2.7 全称结论。

### Sh:805 §2.7：共同小外律，同步重选至多一个切点宽度的图族

[原文](https://shelah.logic.at/files/199386/805.pdf#page=10) 的主导前缀、持续固定层分支。PersistentFloor.joint_screens 在驻集多切点 i 选定源律和起始内律。写 κ=max(ℵ₀,|i|)。给定初屏和至多 κ 套规则，每套可扩大有限低标屏所覆盖的生成元并、再依扩大后的屏选择起始行。在选择其中任一规则之前，已经有至多 κ 张共同基础屏和同一个外超滤对偶 L。每套规则自己的实图标签沿 L 读到同一个缺标 τ，独立选择逐图逐站逐步调度展平后仍然如此。

sized_joint_localization 复用 finite_joint_localization，在有限子集上取延尾超滤并合成小外律，不要求 κ 正则。JointScreenFamily.switch 还允许在 L 大集上按外指标自适应切换任一有限菜单。不能由此声称任意无限菜单的逐项切换亦可，也没有把一次外乘积换成原定行或签收整个 2.7。

### Sh:805 §2.7：第二次选取生成元与整条前缀塔的真递归

[原文](https://shelah.logic.at/files/199386/805.pdf#page=10) 的有限正行与逐站 pp 前件不变。FiniteRowClub.omissions_or_recurrence 证明：若原终行的 club 结论失败，在任给 club 内要么出现驻集标记遗漏，要么有一条封闭无界的真前缀塔。不能把第二种情形当成矛盾。

第一轮若主导，每个有缺标的切点真最大唯一。仅把这至多 δ 个值交给已有 jech_tests_small，在同一原阵列上重选第二套生成元，再在更小 club 上做接收点分析。没有把两套系统等同，也没有要求全谱强嵌套。任一轮的驻集标记遗漏都单列保留。

若第二轮仍主导，令 S 包含所有已有覆盖与内标测试的点。对 i∈acc S 及任意 S∩i 上的尾超滤 D，用各站真终行内律展平。其真值 ν 的生成元捕捉 D 多站的内标，嵌套使它覆盖整个原终行前缀。因而 ν 是此前缀的最大谱值，独立于 D，并被下一站严格压在 μ 下。若 ν 是合法终标，闭性和原坐标光滑性即可测试；若非法，使用第一轮预列标签。故 i 本身亦在 S。

最终在 club T 上得到同一 b 和同一套实际生成元，b(i) 是原终行前缀最大值，k(i)<b(i)<k(j)（i<j 都在 T）。缺标点驻且 b(i)>k(i)^{+ω²}。对每个 S′⊆T 及其任一严格极限点 i，b 在 S′∩i 的有界理想上有真共尾度 b(i)。这是辅助的前缀最大值行，不是原第 n 行的 Fréchet 等式。

### Sh:805 §2.7：前缀塔的精确谱与原终行地址

[原文](https://shelah.logic.at/files/199386/805.pdf#page=10) 的终行 club 结论仍未证明。这里消费 RecurrentPrefixTower 分支，不假定原有限行有逐切点的真共尾度。对每个 S⊆T，RecurrentPrefixTower.spectrum 逐值给出 pcf(b[S])∩μ = b[S ∪ acc(S)]。resolve_law 更在输入的同一超滤上判定：取 b(i) 当且仅当该律在 i 主或本身是 S 在 i 的尾律。

RecurrentPrefixTower.address_alternative 给出两个方向。其一存在子 club A，其上各 b(i) 超过相应的 ω² 迭代，而 pcf(b[A])∩μ 与原终标值域不交。其二在驻集 S 上有原终行地址 g(j)，满足 Θ(g(j))=b(j)。它们可以选为恒等，或全在右侧间隙内，后一种的像与 T 不交，不能把它当作驻集。

TowerAddresses.spectrum 和 bounded 表明：任取此 S 的子集，在其原终行地址的像上仍有精确谱等式，且每个累积切点都在原地址上给出模有界理想的真尺度。故在任一共尾子集的像上都驻多次得到真实缺标。这里保全部原地址尾超滤，不能推广成 T 的所有原终行尾律。

### Sh:805 §2.7：恒等地址支的共同纯行峰值

[原文](https://shelah.logic.at/files/199386/805.pdf#page=10) 的纯行逐切点真值不能直接从全局谱标签读出。RecurrentPrefixTower.canonical_self_rows 在上一节的恒等地址驻集支中，选同一驻集 S、同一 club L 和同一高度列 p。高度 n 指第 n+1 个正后继，p(n)≥d+n+1。对每个 i∈S∩L 和每个 n，p(n) 行在 S∩L 下任意尾超滤都给原位的对应后继；对其任意在 i 共尾的子族还有模有界真尺度。

首先原 S 上每点 i 的整个纯行前缀有最大谱值，且不超过该点的终标。高于底限的固定行不能等于终标，因此所有尾律的后继高度有有限上界。每个可实现高度的出现集若驻，则取其累积点 club；若不驻则取避开它的 club。只对这些 club 取交。某高度只要保留下来，通过同一外律和逐站内律的代换，就使每个保留点有至少此高度的实值。因此存在共同最高值，它在每一点都实际出现。再对它作代换，原标签下界和最高值上界相合。

内层代换所用的是 S，不是 S∩L。最后再次取可数个 club 的交，没有假设驻集序列的交仍驻。任一共尾细化仍有驻多外部累积点给出终行缺标；内部纯行精确值并未推广到这些外部点，也不涉及右移地址或整段非法标支。不是原定理的全证。

### Sh:805 §2.7：外部累积点上的双重模有界真值

[原文](https://shelah.logic.at/files/199386/805.pdf#page=10) 的恒等地址驻集支继续。RecurrentPrefixTower.peak_rectangle 从共同峰值族再交一个 club，用 row_anchor_club 同步每对站址，得到同一驻集 H 和同一列 p(n)>n。任一累积点 i 上，原终行的尾真值是 b(i)。每个峰值纯行在 H∩i 的任一共尾子族上模有界有真值 Γₙ(i)=κ_{x(n)}^{+(p(n)+1)}；真实接收地址 x(n) 不保证等于 i。

Γₙ(i) 的生成元覆盖此前每一个 H 的该纯行点；反向由终标生成元的闭性知真实接收地址落入 G_{b(i)}。任何别的生成元若沿自由高度律捕捉这些接收地址，便也覆盖此前每站的共尾多高度，由逐站 pp 前件得到所有原终标。故同一 Γₙ(i) 列在任意共尾高度子集上模有界真给 b(i)。这没有预设无坏高度图，也不是一般的超滤转置律。

在驻多缺标 i 上，接收地址最终越过 κᵢ 的首个 ω 块，且始终早于每一个后续塔点；每个固定原 ω 块都仅被命中有限多次。本节只涵盖恒等地址支，不覆盖另两类地址或此前标记遗漏支，不是原定理的全证。

### Sh:805 §2.7：外部切点之间可插值的联合真共尾度

延续[原题](https://shelah.logic.at/files/199386/805.pdf#page=10)中恒等地址驻集分支的峰值行。PeakBetween 是由原生成元定义的双边界：插值点对应的生成元必须吞入它以前全部保留站的该行坐标，而以后每个保留站的该行生成元必须包含插值点。单纯的基数大小比较不够。PeakGeneratorGrid.fill 同时保留原行、在未保留的累积点填真实接收地址，余下空隙可用右侧第一站补齐。

任意符合上述条件的网格、任意积聚切点 i、任意在 i 下共尾的 X（不要求属于 H），固定行模有界真共尾度仍是原 Γₙ(i)。PeakReadings.exclude_rectangle 对每个低标签给出一个站界和一个固定自然数界，所有插值都同时避开该低生成元。因而 traversal 给出任意足够小指标域上、按任意适当理想同时趋向 i 和无穷高度的实际联合积的真共尾度 b(i)，不要求 Fubini 分解；mesh_graph 与 mesh_rectangle 为图和普通双尾理想两个应用。这里只得到峰值子行及有实际双边生成元比较的插值，不能推出原任意纯行标签均规范，也未证明原定理。

### Sh:805 §2.7：全体原站的跨行分离

[原文](https://shelah.logic.at/files/199386/805.pdf#page=10)中有限行谱值的地址条件给出一个排斥结论。对任意已得到的嵌套峰值网格 H、全部原合格站 C（不局限于 H），存在一个统一界 t，任意晚站 j∈C、任意网格站 l∈H、任意 m>p(n)，第 j 站第 m 行的原坐标都不属于第 l 站峰值行 p(n) 的生成元。反设有共尾交叉，对上站选择函数取闭包 club，交交叉点的导集和驻集 H；将交叉压入同一较低生成元，原行的真谱地址下界即矛盾。仅对可数对取共同界，不交各自的驻集。

主结论 PeakSeparation.mixed：任一峰值纯行 f_{p(n)}(H) 的低于 μ 的谱，与所有晚站的终行和全部更高有限坐标在一起产生的谱不相交。先用原合法地址及闭性把整个低标签生成元装进单个较后峰帽；终行一项另用点上 pp 假设。因而不同峰值在不同外部切点读出的值也不同（较高峰值的切点在 t 后）。这里不声称不同谱值按高度单调，不排除高行向低行的反向吸收，仍未推出原定理。

### Sh:805 §2.7：原峰值网格与同一边缘律的双向等价

- `PeakGeneratorGrid.uniform_trace`：任给一枚生成元，取它遗漏终行的首个保留站。由此在某一高度以后的所有保留站上，峰值行和终行是否属于该生成元完全相同。阈值可以依赖生成元。
- `JechSystem.readout_iff`、`readout_transport`、`PeakGeneratorGrid.marginal`：对发散高度的任一合格真理想，峰值读数具有真共尾度 τ 当且仅当原终行在同一投影理想上具有真共尾度 τ。不换超滤、不假定已有读数，也不限 τ 在 μ 以下。
- `PeakGeneratorGrid.mixed_spectrum`、`rectangle_spectrum`：任意子关系的谱分解为各固定峰行在实际截面上的谱，以及同一终行律看见所有高度尾投影的部分。对高度共尾的矩形，后一项恰是原站子集的完整终行谱。
- 仍限嵌套峰值网格；没有从原始前件无条件推出 2.7。

### Sh:805 §2.7：峰值边界谱与真理想刚性

- `JechSystem.readout_fubini`：用逐个生成元的判别在不更换内积定义域的情况下取同值的 Fubini 极限，不要求外指标集小于 τ。`readout_compact` 把递减支撑分别给出的同值律合成同一律。
- 对任意峰网格子关系 R，`PeakGeneratorGrid.boundary` 给出：删去任意有界高度后仍在每个尾谱中的标签，恰好是原终行在各尾投影上的谱的交。这里先删高度再投影，不要求单个站自身高度无界。
- 取既有分离界之后的共同原站，`PeakSeparation.readout_iff` 对任意合格真理想及 τ < μ 给出充要条件。若原律有读数，或者数值色 p(n) 在此律下最终恒定，或者高度发散；两种情况都由同一边缘律读出。`divergent_iff`、`boundary_iff` 用整个原站尾上的终行谱判定后一种情形。
- 未证明任意给定有限行都在嵌套峰网格中；这不是原 2.7 的无条件证明。

### Sh:805 §2.7：分开观察站与有限行输入

- `ObservedColumn` 将自址驻集 S 与第 n 行输入 X 分离。X 不必是驻集，不要求其点都有自址；每个观察站的终生成元须罩住它以前的 X 的第 n 行。`RecurrentPrefixTower.observed` 在已有自址分支以原 E 的整个 `terminalFloor k G E n` 实付这一条件。
- `ObservedColumn.peak`、`fixed`：X 的每个共尾子集在 S 的某个 club 限制上有实际达到的统一最大响应高度 m；m 行在同批观察站上有正确的所有尾律。`palette` 把所有共尾子集可能产生的这些 m 一起界成有限集。只对每个 m 选一个见证，不求所有子集的 club 的交。
- `RecurrentPrefixTower.observer_family`：在同一观察 club 上逐晚行同步有限响应。`simultaneous_observed_capture`：即使再将观察站限于任意 club，也有站界 t 同时管所有晚行，之后每个符合原门槛的站的第 n 行都进入某个更晚观察站的有限响应生成元。否则未被捕获的站本身给出一个新的共尾见证，矛盾。
- 未声称源站本身都为自址，或外部切点上的全部律均为峰值。原 2.7 仍未证。

### Sh:805 2.7：原准入前缀的真最大谱

在自址驻集分支，`RecurrentPrefixTower.observer_envelopes` 给同一观察集与同一串有限色表。对 club 上的每个塔切点，逐行按真实响应的**基数值**而非行号取最大。原准入集是 E 的 `terminalFloor`，不改为观察集。任一在整个准入前缀实现的高标签连同其生成元，都被某个表中响应吸收；反向由尾律合成实现最大值，且该值属于原输入行的全局值域。所得最大值列在任意共尾高度子集上模有限给该切点的塔值。选择器允许依赖切点；不称原行的所有尾律取得同一值，不称原 2.7 已证。

### Sh:805 2.7：每个观察色对应独立且可再细化的真实源单元

`ObserverAtlas.partition` 对每个充分高的原输入行，在同一有界部分以外，把整个准入源按**最小可用观察色**分成互不相交的有限多个共尾单元。每色在本单元上取到外切最大谱，不仅最高响应如此。任意共尾子集在原观察驻集交某个可随子集变化的 club 上保留原色。证明先对所有可能的门同时取闭点，再用低色生成元不可能承载更高真值，排除每个较小颜色。不对所有子集共用同一个 club，不称已完成原 2.7。

### Sh:805 2.7：原准入图在不可数共尾顶端的统一真共尾数

`ObserverAtlas.cell_saturation`：任意生成元共尾命中一格，等价于它包含该色全部观察点，并迫使它包含原格所有点。若漏掉一个观察终值，则在所有充分高的列上同时有一个有界的站截断，此处使用整个指标的不可数共尾度。`ObserverAtlas.eligible_top` 在原自址观察分支给出同一 τ>μ：E 的终行模有界集及每个合格的站共尾、高度发散的真理想（保留进展性和原准入条件）都给 τ。这不是对共尾度 ω 的局部切点的推断，也没有消去其低于 μ 的漏标。

### Sh:805 2.7：漏标塔的局部不反射

在 `RecurrentPrefixTower` 已有的分支上，取任一非零极限切点 i，
要求 cf(i)>ω，取 T 中实际驻反射到 i 的子集 S。对任意由恒等映射、
后继和可数逐点上确界构成的高度 F，S 上 bⱼ≤F(κⱼ) 蕴含 bᵢ≤F(κᵢ)。
这是 `RecurrentPrefixTower.reflected_bound`，不要求重新选择塔或其内部律。

- `NormalHeight`：沿正规理想下降同一剖面；在上确界处只局部化到一张正片，
  不把驻集当成可数可交。特别可取 F(χ)=χ^{+ω²}。
- `normal_path_to_cut` 在真实 Iio(i) 上构造连续共尾参数。
  `reflected_law` 选择低值律并将它送回原指标；`restrict` 保证其值恰为 bᵢ。
- `missed_reflection`：每个这样的漏标点，其下有一个局部 club，
  其中每个塔站的原前缀最大值均严格高于本站的 ω² 阶。
  这同时排除所有自址 bⱼ=Θⱼ，不仅仅是预先选定的一组观察站。

这是对 Gitik–Schindler–Shelah [Sh:805 定理 2.7](https://shelah.logic.at/files/199386/805.pdf#page=10)
的漏标障碍分析，不是该定理的无条件证明；不处理 cf(i)=ω，不保证该局部 club
上的每个高位标签也漏标（例如移位的合法地址）。

### Sh:805 §2.7：不可数共尾切口的整列冻结与同一外律分离

* `CutRowData.local_club` 在给定的共同行支撑与原生成元上给出一个切口内 club。正有限行和终行均在该 club 上读原切口值；不要求全前缀成立，不把各行驻集当作可数可交。
* `FrozenTrace.synchronize` 每个生成元只需一个尾界即同时读所有行。`FrozenTrace.transport` 因而可以任选逐点行号，在同一 proper ideal 上冻结底坐标，精确保留真共尾度的双向命题；指标大小必须满足所列进展性。
* `RecurrentPrefixTower.terminal_law_split` 针对真实漏标且塔迹反射的不可数共尾切口。每个该迹外律均读低终值，而与原接力表作 Fubini 后读同一漏标，由低终生成元严格分离。两种读数不属于同一成品超滤，未排除可数共尾切口、接力塔或证明无条件 2.7。

### Sh:805 §2.7：真实漏标的可数共尾分支与全局地址分支

* `RecurrentPrefixTower.stationary_gap_laws` 在同一塔上分出：要么可数共尾的真实漏标站已驻，要么存在固定的驻集 S（可数共尾且塔值越过自身 ω² 界）和严格递增地址 g，Θ(g j) = b j，j < g j，像与塔 club T 不交。
* 第二支有驻多真正漏标的不可数共尾切点 i。每个这样的 i 都有局部 club D，其所有可数共尾站都在同一个 S 内；在 S 限制到该迹上，任一外律 U 自身读 Θᵢ，推到 g 后和用原接力表拼合后均读同一个漏标 bᵢ。没有把高但合法的 S 冒充为漏标站，也没有消去该分支或证明无条件 2.7。

### Sh:805 2.7：同一原输入集的同步越界

`SplitAtGap.raw_family` 在真遗漏切点 i 的指定大集里取一个共尾 X 和同一门槛 d，再把局部 club 交上 X 的严格极限点；不声称 X 是原超滤的大集。既有三种终行读数保留。对 X 的每个这种塔站 j（包括可数共尾者及 i 本身），`RawCutStripe.select` 允许在预给任意尾超滤下逐点混用终行与大于 d 的行号，真值严格超过当地终标而不超过塔顶 b j。`RawCutStripe.gap_row` 把固定高行直接送回原地址；输出地址不必在输入 club 内。这里只处理递归塔已分裂的分支，未排除两类障碍，不是原定理的无条件证明。

### Sh:805 2.7：同一大集上的原律与全部外尾合成

`RecurrentPrefixTower.common_raw_laws` 适用于任何 b(i) 超过当地终标的活跃塔站 i，不限其共尾度。对预给有限低标签屏，取得一个门槛函数 z 和一个集合 Y。Y 对 i 的真实 V(i) 以及此后每个超过同一锚点的中继律都大。逐点选终行或高度严格大于 z 的正行时，i 的原律及每一条 T 尾超滤与 V 的合成均给出处于 (Θ(i), b(i)] 内、避开预给屏的真值；任一冻结局部 club 上晚于锚点的塔站 j 同样成立（用 j 的上下界）。终行真值精确保留，任意混选仅得区间。阈值依赖原坐标，不能当作统一固定行，更未证无条件 2.7。

### Sh:805 2.7：原塔站的共同 Fréchet 梯，或同一地址间隙内的不可数宽度

在主导前缀递归塔中，给定可数共尾的站 i 以及 Q 上任一以 b(i) 为终行真值的原尾律 U。可预设可数个 U 大集要求、可数个逐点行选择。`RecurrentPrefixTower.exact_or_gap_width` 或在一条严格递增共尾梯上保住指定的 b(i)，或给出不可数多个不同的低终值：每个都由这样的整条同步梯实现，其原地址在 i 和任一下一塔站之间，底跨过当地的 ω 步界。梯上的附加选择均有真值且不高于各自 U 值，不声称一律相等。

`RecurrentPrefixTower.omega_one_ladder`：δ=ω₁ 时，可令同一梯把所有低于 μ 的固定行 U 真值精确保留（包括 b(i)），无需假设 b(i) 是全局最小漏标，也不要求 U 先集中可数集。只对指定塔分支，不能排除遗漏本身，未证明无条件 2.7。

### 原终行高值的无塔反射

针对 Sh:805 定理 2.7 的逆向障碍，`SquareTall k C i` 指原 C 在 i 下方的某个真实终行尾律读数严格超过 κᵢ^{+ω²}，不要求该读数非法。若 cf(i)>ω，则 `SquareTall.local_club` 使 i 下方某局部 club 上 C 的每个聚点也有这样的原尾律；既不用递归峰值塔，也不把辅助坐标当成原来的有限行。证明把 ω² 段中所有可能的正规标签列入同一辅助数组，以紧致性给出尾部有限覆盖，按下尾割点并固定有限长度，再逐个正规理想取驻子集。各步嵌套，不交任意驻集。

`FiniteRowClub.countable_square_alternative`：若原结论失败，在任意给定 club 内有一个满足原正有限行要求的 club C。在可数共尾度的驻集多个站上，或有真实高读数，或有实际非法读数且所有原终行尾律都不超过上述高度。第一支不保证非法；第二支不保证高。这不是原定理的无条件证明。

### 可数共尾度：原梯与普通 pp 的同站证书

`CutLaw.square_representations` 对同一尾律上预指定的可数批变高产品同时取一条原 Fréchet 梯。ω² 界内的真读数全部精确保留；更高者仍严格超界且不超过原读数。在本站有严格因子间隙时，每项都给出以 cf(κᵢ) 为宽的实际 `Represented`，而非宽至整个初段。适用的高终值和非法终值自行强制该间隙。

`FiniteRowClub.countable_terminal_certificates`（Sh:805 定理 2.7 障碍）：原失败时在任意给定 club 内取一个满足有限行要求的 C。或驻集多可数共尾度的站上有 ω² 界以上的真实终行梯，因而普通 pp 严格超界；或驻集多这样的站有一对原梯，第一条真读到非法 τ，第二条同时把终行和所有充分晚的正有限行读得严格高于 τ，且各行不超过第二条的终值。两梯同站但非同律；第一种情形高值可以合法，尚未排除任一情形。

### Sh:805 定理 2.7：可数共尾度的严格双块障碍

`FiniteRowClub.stationary_strict_ladders`：在原有限行与逐站 pp 假设下，若终行转移失败，对任意给定驻集 S 都有一个统一起始高度，驻集多个可数共尾度切点 i 各有一条位于 S∩i 的严格递增共尾原梯。终行在这条梯的余有限滤子上真读到严格高于 κᵢ^{+(ω+ω)} 的值，所有充分晚的正有限行（高度 n+1）在同一梯上真读到至少 κᵢ^{+(ω+n+1)} 且不高于该终值。所有读数均由普通 cf(κᵢ) 宽度实现。高值不一定是非法值。

`FiniteRowClub.stationary_strict_pp` 因而把普通 pp 必要下界从大于等于改为严格大于，并把切点限制在可数共尾度。`FiniteRowClub.omega_of_countable_two_block_cap` 给出含等号的 club 上界充分条件。只需对 club 内可数共尾度的奇异切点设限；这个上界不是原假设，不据此宣称无条件转移。

### Sh:805 定理 2.7：原列首个可用地址与两种真迭代积

`FiniteRowClub.stationary_first_gap` 仍允许预先指定任意驻集 S 作为梯的来源。令 t 是原列中第一个 κₜ ≥ κᵢ^{+ω} 的位置。若终行转移失败，在驻集多个 cf(i)=cf(κᵢ)=ω 的切点上，同一原梯的充分晚正行读数都至少是 κₜ 的相应有限后继，终行真值至少是 Θₜ=κₜ^{+ω+1}。`FiniteRowClub.omega_of_ordinary_gap` 因而只用普通 pp，且允许 pp(κᵢ)=κₜ^{+ω}，不要求这些初段可数或总长度为 ω₁。

`FirstGapLadder.two_orders`：若该梯的终行真值恰好是 Θₜ（例如普通 pp 只允许再多一个后继），去掉首槽后所有正行地址都指向同一个 ω 块。先沿梯再按高度取真共尾数、先按高度再沿梯取真共尾数，结果均为 Θₜ。两边的内理想可分别取不同的满足尾条件的真理想，高度表可重复、重排但须在相应滤子上趋于无穷。分别证明两个积的真值，不断言理想相等、任意图上同值或已得原无条件转移。

### Sh:805 定理 2.7：两条加厚轴上的整矩形

`FiniteRowClub.stationary_thick_transfer` 在上条结论的同一个原梯上再给出 `GapMeshTransfer`。给定任意附加可数名单后，分别抽取两个轴 M、N，二者都在任意远处含任意长的连续区间。对 (e(x),a+y+1)，x∈M，y∈N，任一同时越过两轴所有有界条带的超滤，其真读数不超过该梯的原终值，而且或严格超过 κₜ^{+ω}，或严格超过 κᵢ^{+ω²} 且避开名单。若普通 pp(κᵢ)≤Θₜ 且 κₜ^{+ω}≤κᵢ^{+ω²}，整个条带理想即有真 Θₜ 尺度，因而包含该网格内的混合图读数。更一般地，可用名单列出两个高度之间的正规基数。

`thick_cross_thinning` 将每项条件的双向逐截面门槛变成删去两个有界条带后的统一矩形门槛。原矩形未必通过；不保证预先指定的图或超滤仍落在新网格上。没有把先前的两个迭代次序当成任意混合积，也未证明无条件终行转移。

### Sh:805 §2.7：首个间隙的固定地址与真实尺度初段

对每个给定驻集取 #447 的同一原梯；源基数均奇异。要么充分高的行值都由同一原地址 s≥t 给出，且 κ_s 是 κ_t 的固定有限次后继；要么对每个延伸原梯尾滤子的超滤子 U 和每个门槛 R，都有 n,r≥R，使 κ_t 的第 r+1 次后继 ν 严格小于第 a+n+1 行的真值，且 U 下此前每行都不读 ν。
第二支对每条预先给定的尺度成立：该行任一余终性 ν 的真初段若有精确上界，其坐标余终性在 U 上严格低于原移动基数。并非空条件：在任意 club 内从给定尺度选守梯子序列，得到驻集多个这样的点，精确界的坐标余终性仍趋向源奇异基数。原 Fréchet 梯和 U 各自都有此驻集结论；原梯的低界断言只模 U。不通过改写尺度前缀或移动坐标制造低表示。不排除任一分支，未证原转移。

### Sh:805 2.7：保留原梯的双斜带转移

- `FiniteRowClub.stationary_slope_transfer` 保留原定理的失败输入和任一预给驻集。坐标不稀疏化：`SeparatedSlopes` 用同一严格递增 F 在原矩阵 (e x, a+y+1) 的 y≥F x 和 x≥F y 两个整带得到真正尺度，分别读 c 0 与 Θ t。任一原梯尾超滤之上的相应发散图都适用，见 `SeparatedSlopes.graphs`。
- 只要晚行的真实地址均在 t 的 ω 块（可换地址），就有此双带或一侧 `SlopeFrontier`：一个共尾度在 𝔟 到 𝔡 间、对正向 ω² 迭代封闭的极限 χ。任一门槛以上有共尾逼近 χ 的真实逃逸图谱，并有逼近 χ 的可数共尾奇异数 ν，真表示该侧目标且 ν 不等于任何原站的 ω 步。
- 接收站在来源 ω² 窗内且 c 0 = Θ t 时两带都真读该值，不再假设低谱可数。不覆盖中带，不推出原定理。依赖 `FirstGapRigidity`、`RawSlab`；文献 [Sh:805, 2.7](https://shelah.logic.at/files/199386/805.pdf#page=10)，此为形式化中的推论，不是原文的额外假设。

### Sh:805 2.7：在逐个预给原律上定位相邻跳跃

- `FiniteRowClub.stationary_wall_transfer` 保留原失败合同、原驻集及同一梯。在任意延拓该梯的真理想 K 上取整矩形真实谱最小值 ρ。若 ρ<Θ_t，取所有能在某统一起点后命中 Gρ 的站 R，不随意稀疏化。在 K 局部化至 R 上首次及末次命中的高度都发散，这两个原图都有真 ρ 尺度；两侧任何逃逸图在每个延拓超滤上都严格更高且不超过 c 0。
- 接收块稳定（包括端点或锚点）时，`WallAlternative` 另两支是 c 0=ρ=Θ_t 时全矩形真尺度，或 ρ=Θ_t<c 0 时原 K 上末次命中真 Θ_t 且所有严格更高图读取更大值。`WallAlternative.adjacent` 专门化至预给超滤 U，同一个 U 上读相邻各值；不要求主值相异的两个壁本身不同。
- 复用 `SlopeTransfer`、`RowRectangle` 和 `AdjacentEnvelope`。文献 [Sh:805, Theorem 2.7](https://shelah.logic.at/files/199386/805.pdf#page=10)。未解决非锚定、相邻跳跃的排除或原结论。

### Sh:805 2.7：不假设锚点的共同横向阈值

- `FiniteRowClub.stationary_threshold` 从原失败输入、任一驻集取同一梯。在选择站理想 K **之前**定 σ 为各真实固定行值 c(n+1) 的自由高度超滤积最小真值，Θ_t≤σ≤c 0，且某无界高度集上模有限真读 σ。若晚行同接收块则 σ=Θ_t，反向不作假设。
- `switchedRows.descend` 允许每行独立挑选反例超滤。固定自由外律时，这些选择都保留原 c(n+1)，故真合成值不变。由此对任意 ρ<σ，充分晚的每行在原梯最终避开 Gρ；同时无界多高度在原梯最终进入 Gσ。
- `ThresholdStage` 因而对任意预给延拓真理想 K 给出双壁、整矩形真尺度、或单壁；`ThresholdResponse` 保留任一预给 U 上的实际相邻跳跃。不再假设固定地址、块稳定、σ<μ 或窄间隙。仍未排除跳跃或证明原 ω+1 club。引文：[Sh:805, 2.7](https://shelah.logic.at/files/199386/805.pdf#page=10)；复用 #450、`heightFr` 与 `fubini_tcf`。

### Sh:805 2.7：共同阈值在原地址的回返

- `FiniteRowClub.stationary_arrival` 保留 #451 原梯与任意站理想上的三分，并给出无界高度集 Z。任意无界 Y⊆Z 保留模有限真读 σ 和逐项上界。若 Y 上有无界多个实值小于 μ，必有单一 ω 块内回返，或原序列更晚的可数共尾切点 q 回返；否则 Y 上最终 μ<c(n+1)≤σ。后一项没有被默认排掉。
- `ReceiverReentry` 在第二项给 ω²(k_t)≤k_q<σ≤pp(k_q)，有真实可数表示，原固定行地址在 q 以下共尾。q 是原站而非指定 club 的点。若 σ≤ω²(k_t)，则在整个 Z 尾部都回到同一个 ω 块，σ 正是该块的终标，不要求地址相同。
- 引文：[Sh:805, 2.7](https://shelah.logic.at/files/199386/805.pdf#page=10)；使用 `SmallOn.countable_limit`、原严格单调连续序列及逐站垂直 pp。未证明整个高度轴稳定，未给 σ=c(0)，也未证明 ω+1 club。

### Sh:805 2.7：全高度自由律与固定相邻行

- `FirstGapLadder.law_cases` 对原高度轴上每个指定自由律 L 与真读 ν，给出 L 上的同块终值、同 L 真实接收切点，或 L 上 μ<c(n+1)≤ν。第二项中 κ_q 是 L 本身相应的极限，原地址在 L 上趋于 q，且 ω²(κ_t)≤κ_q<ν≤pp(κ_q)；没有把 L 换成任取的子梯。
- `FiniteRowClub.stationary_palette` 保留所有原前件。当无后两障碍，特别是原梯终值 c(0)≤ω²(κ_t) 时，经超滤紧性，全高度轴的真横读恰为有限多个反复出现的终标。每个同色无界子集都有其真实模有限尺度。若高度尾并非全是最小终标 σ，则有无界多个固定相邻行跨 σ 上跳，也有无界多个跨 σ 下跳。两侧均为同一梯上实际行的读数。
- 与 #452 的 σ≤ω²(κ_t) 仅约束 σ 的见证高度集不同，此处较强的 c(0) 界约束的是全部高度；不排除高值、跨块回返或相邻反跳，尚非原 [Sh:805, Theorem 2.7](https://shelah.logic.at/files/199386/805.pdf#page=10) 全证。

### Sh:805 2.7：原共尾梯上的首块全量低切

`FiniteRowClub.stationary_first_block` 从原反设、任给驻集 S，取同一对自然数 a、R，在驻集多个可数共尾切点 i 上，给 S 中趋于 i 的一条严格递增梯。既有终值及原晚行真值原封不变，另将所有早行也同时稳定；首块 ν=κᵢ^{+(r+1)} (r≥R) 被**所有**正行跳过。这里的首块从源 κᵢ 开始，不是接收站 κₜ。

`SimultaneousFirstBlock.cuts` 对原 Fréchet 理想本身及任意真扩展 K、每个 n 和每个 r≥R、每条事先指定的第 a+n 行尺度：余终数 ν 处任何精确上界的逐点余终数都在 K 意义下严格低于原 κⱼ。这样的切点形成驻集，且可规范化到每个坐标都取 κⱼ 以下的正则基数；其实际乘积模同一 K 的真共尾数为 ν，沿 K 趋于 κᵢ。证明通过任意检测反例的超滤扩展和原更早行的稳定性；不要求 K 超滤，不假设锚定、接收端上界或稀疏谱。仍未推出原 2.7 的 club。

### Sh:805 2.7：在源站首块真低切上读回原站终标

在 `stationary_first_block` 的同梯，固定任何原晚行和它的任意尺度。`SimultaneousFirstBlock.low_diagonal` 对所有 r 取该尺度在余终数 κᵢ^{+(R+r+1)} 的真实切点和精确上界，令 v(r,j) 为上界逐点余终数。每个 v(r,j) 都正则且 <κⱼ。存在沿原梯趋于无穷的 H；对原 Fréchet 理想及其任一真扩展 K、所有沿 K 趋于无穷而 K 几乎处处 ≤H 的高度 g，实际对角积 v(g(j),j) 模 K 的真共尾数统为 κᵢ^{+ω+1}。特别可以直接取 H。证明用一套生成元同时控制全部剖面，取有限屏障后才对角化；不转换两个迭代积的次序。

这里读出的是源站终标，不是梯上各站终标的原乘积读数；各切点的对角剖面也不被宣称是单个切点的精确上界。仍未证明原 2.7。

### Sh:805 2.7：两层低切代换，固定压平律并双向保真

`FiniteRowClub.stationary_lowering` 先从任意给定驻集 S 取得内梯终点驻集 T，再在 T 中抽外梯 e，并非相交两个驻集。每个外站 j 的内梯都在 S 内。按最早较大外站 q(ℓ) 定址，内梯的两两不交尾段可直接压回原指标集。对任一包含外梯 Fréchet 理想的真理想 K，压平律 W=K.fubini(innerCutLaw x) 集中在 S∩i 去掉整条外梯，沿 i 共尾；W 经 q 投影**恰等于** K，但 W 本身不是 K。

`LowCutAssembly.transport` 对任意外图 h（0 表终行，r+1 表 R+r 行，允许任意混合）、任意 τ，将对应原乘积模 K 的真共尾数为 τ 与内梯真尺度 EUB 剖面代换积模 W 的真共尾数为 τ 双向等同。新因子在每个坐标 ℓ 都正则且严格低于 κℓ，W 与代换表在选 h 之前已定。`LowCutAssembly.actual` 特别保留外梯的原终行读数 c(0) 与充分晚的全部正行真值。证明用保序兼反映严格序的共尾映射，不要求 K 是超滤。不是把新因子改称原有限行，未推出原 2.7。

### Sh:805 2.7：任意压平扩展上的变有限宽度

`LowCutAssembly.same_law_iff`：固定外律 K，令 U 为 K 压平律的任意真扩展。允许逐内坐标自由选择 h(ℓ)，包括终行和正行混用，只要求 U 几乎处处 h(ℓ)≤M(qℓ)；各外站可有任意不同的有限宽度。则原定址积与相应低切剖面积在**同一 U** 上有完全相同的真共尾数，且 U 几乎处处后者 <κℓ<κ(qℓ)<前者。原积也确实按 (q,h) 推前到两轴律。

证明对给定一对截面，在每个外站上同时满足至多 M(j)+1 个严格比较测试；不从变长有限块强选单值，不假定 U 可析成 Fubini 和，也不假定 U 是超滤。宽度无界于所有随站界的情况不由此证明；仍非 2.7 无条件命题。

### Sh:805 2.7：内高度越过每个随站门槛

`LowCutAssembly.escape_value`：任意压平真扩张 U 上，g 沿 U 超过每个 M(qℓ)，且位于 EUB 已给的 H(qℓ,ℓ) 帽下。则高地址 κ(qℓ)^{+(R+g(ℓ)+1)} 与低剖面 v(qℓ,gℓ,ℓ) 在同一 U 都真读外终值 c₀。原 pp 固定高侧各个带符号的生成元测试；低侧只证明用高度尾和上帽加强的内理想在实际投影上几乎处处为真，且其和理想包含于 U，不假定 U 自身可分解。

结合变有限宽度，`LowCutAssembly.capped_iff` 在任意超滤扩张 U 与任意 h≤_U H+1 上给出原地址与低剖面的双向真积；h=0 指终行，h=g+1 指晚正行。不把例外点、终行或原 U 换掉。此为真实降积，尚非无条件 2.7。

### Sh:805 2.7：先固定一张低表，再取任意两轴真律

`LowCutAssembly.universal_reader` 在两层证书上一次性给出正则表 d(ℓ)<κℓ。对原两轴的任一真理想 P，只要第一投影延长外梯的有限理想，就有真提升 U，其经同一地址与高度映射推前**恰为 P**。对每个 τ，原 P 真读 τ 当且仅当 d 在这个 U 真读 τ。该 U 在原驻集的切点前段共尾，避开外梯站点，d 同时越过每个随外站任意指定的内梯下界。

`reader_spectrum` 把包含提升成等式：每个预先指定外理想锥上的全体原两轴真共尾数，恰是同一张低表在对应压平锥的真共尾数。给定 P 后不再挑表。编码用每站无限次重复的配对色，内帽沿梯发散，因而保留各色余有限站。先证整段低切同时进展，再从超滤检验反射回原真理想。没有假定任意提升可析成和理想，也不主张原高谱不可能，仍非无条件 2.7。

### Sh:805 2.7：先规范真切代表，再读所有无高度限制的原地址

`LowCutAssembly.all_slot_readers` 在同一组原尺度和实际切点上一次选好 EUB 代表；每个外站的每个固定切只在内梯有限例外上改值。之后，对任意外真律、任意压平真扩张 U、任意依内坐标选取的自然数槽位 h（0 为终行，其余为全部晚正行），同一 U 上高原地址与规范低剖面对每个 τ 双向保真。不再对 h 设上界；全低槽位同时超过每个随外站任意给定的内梯门槛。

原 pp 使每个生成元的测试对 h 与截到 H+1 的地址同判；每个测试各用自己的门槛，不作可数交。低侧把偏离的 EUB 代表规范到 H 截面，并由逐切模等保原精确性。不是宣称未规范的旧代表在任意快图上自动保真，更不是证明无条件 2.7。

### Sh:805 2.7：单个原内梯上的混合律，无需分解

`LowCutLayer.mixed_read` 在同一个外站 i、同一内梯 e 与 #460 的规范 EUB 剖面上，允许任意真理想 D、任意投影 p 与沿 D 发散的高度 w，只要求 #X ≤ δ 和 p 推出的律包含原内梯尾律。低剖面在原 D 下真共尾度为 Θᵢ；特别 X 可为 (ℓ,r) 全域而 w 取第二坐标。没有假设 D 由选图或 Fubini 分解得到。

`capped_mixed_test` 对一个落空测试在每内站取帽内最后的失败高度；它在集中失败点的延拓律上仍然发散。逐个生成元移送测试，避免同时挑所有低标签。进展化表只作中介，最终回到原剖面。此处尚非跨外站比较，更不是无条件 2.7。

### Sh:805 2.7：同域、同表、所有合格混合律的真共尾度逐值一致

`LowCutAssembly.joint_iff` 将 #460 的确定截面提升到任意 (ℓ,r) 联合真理想 P，只约束第一投影延拓外律 K 与内尾律的压平。原高表按 (qℓ,r) 取值，低表一次按 #460 规范真 EUB 代表，所有 P、所有 τ 在两张固定表上真共尾度等价。`joint_projected` 还把高端精确送回 P 在外站与槽位上的联合投影。

`stationCylinder` 不限制高度，等价于原第一投影条件。对超滤分有限外站宽与逃离一切外站界两类；前者提升固定真尺度，后者用 #461 读逃逸门上的真低积、逐生成元用原 pp 读高积。再以每个延拓上的进展性回传非超真理想。没有假定 P 可分解；不在第一投影守卫以外断言任何同秩，更不声称已闭无条件 2.7。

### Sh:805 2.7：保留原第一投影守卫，逐阈值比较理想并移送整套生成元

`LowCutAssembly.joint_thresholds` 给所有 τ 上的 J<τ(高) ∨ Cylinder(W) = J<τ(低) ∨ Cylinder(W)，W 为原 K 与内梯律的压平。`cylinder_guard_small` 把任一小集的例外落实成一片 W-小站集，整列槽位一同去掉。对任何合格超滤，只用它自己大集上的进展性；用进展替代表的生成元与相等域相交，回到对全部超滤测试的原绝对阈值。`guarded_threshold_eq_iff` 还给出反向刻画。

`LowCutAssembly.joint_system` 实际选出高表 Jech 生成元，同时生成低表的全部带守卫阈值。若另有独立绝对生成元，`joint_generators` 使两者对称差在去掉同一个小站集后落入两张表的原低理想。这里不能丢掉守卫，不声称所有阈值共用一个小站集，也未证明无条件 2.7。

### Sh:805 2.7：在任意指定的同一原行截面之上实现整张低表

从原结论失败出发，`FiniteRowClub.stationary_ordered` 在给定驻集上先后两次取驻集，先固定内外两层梯、站点归属和各晚行真实读数。此后任给一个充分晚的行号，`OrderedCutSpine.scales` 保证该原行每条内梯有尺度；对任给的这些尺度和同一个任给的下界截面 F，`arrange` 才选真截点和真精确上界。每站截点严格递增；逐个截点使用驻集与尾 club，而不相交各个驻集。

`OrderedCutAssembly.band` 在原压平律的同一大片站点上，使所有正规化槽位的序数端点同时严格位于 F 与该原行因子之间。由 `read`，对于任意第一投影延拓此律的真理想，端点的共尾度积与原高表具有相同真读数。逐站 EUB 仍只断言在各自给定的内尺度上；不将对角端点当作可数极限的 EUB，也未证明外尺度在此命中。不是原定理的无条件证明。

### Sh:805 2.7：同一原行内真区间的共尾性与终标分隔

`intervalScale_iff` 把标记序数端点的共尾度积与原因子中开区间的真尺度双向联系。见证是原截面，严格盖过给定 F，且该标记端点为它们的精确上界。由 `OrderedCutAssembly.interval_iff`，每一许可混合律都可直接在同一原行上读出相应区间。`outer_intervals` 更在不复制槽位的压平积上同时得到原终行与所有足够晚的原正行读数。

正槽位端点逐对严格增加且受终槽位严格控制；`separator` 在原积中给同一截面严格插在整列与终端点之间，所有真延拓同时有效。故终端点不是该可数列的精确上界。区间尺度不是原外尺度的给定初段，并未证明后者命中这些端点。本模块不宣称原 2.7。

### Sh:805 2.7：给定内外尺度的原切点精确互推

`SplitScales.cut_iff` 在实际 K、内律 Dᵢ 和归属 π 上固定 Φ(f)(x)=s_{πx}(f(πx))(x)。压平尺度在 α 的精确上界 g，当且仅当原外尺度在同一 α 有精确上界 z，而且对 K 几乎所有 i，g 在内尺度第 zᵢ 处确是精确上界。若外上界预先指定，`prescribed` 保留该上界。第一步取内尺度中首个不严格低于 g 的项；不把偏序中不严格低于误作支配。逐站若有精确性失败，可沿 π 把全部失败比较函数粘合成单个压平比较函数。反向亦在原律下做。

`stationary_landing` 仅在给定复合尺度上应用一次驻集截点定理，就给外内同时命中的驻多实际截点。既不相交两个驻集，也不另造尺度初段。仅对给定的实际 Fubini 律，不把任一延拓当作 Fubini；没有断言外端点的共尾度已是指定原行。并非 2.7 全证。

### Sh:805 2.7：原行三条给定尺度上的共同驻截点

`FiniteRowClub.stationary_three_scales` 在取内外梯以前先交原有限行 club。固定内外梯、归属 q 后，对任意晚行 a+n 以及任意延外梯的超滤 K，`OrderedCutSpine.lengths` 给内梯同一行的真实长度 Dⱼ、其上外积与原压平积 W 的共同长度 τ。W 本身只需真理想；为调用有限行合法性，另取延 W 的超滤，逐项验证原支撑与所有尾条件，从而 τ≥κᵢ^{+(a+n+1)}。该延拓不替代 W。

`SplitRowLength.scales` 供三方尺度。`OrderedCutSpine.landing` 对任意独立给定的内尺度、外尺度及同 W 的原行尺度，在每个 κᵢ<ν<τ 的正规 ν 处给驻多共同截点 α。另给的原行尺度与压平复合尺度在同一 α 取同一精确上界 g；投回原外尺度的真实截点 z，且 K 几乎处处在内尺度第 zⱼ 处仍为 g。只相交一次驻集和一个初段互共尾 club。各 ν 的驻集无需相交；未把 zⱼ 的共尾度预签为特定行，并非原 2.7 全证。

### Sh:805 2.7：共同真截点的同址共尾度

`ScaleCut.cof_above` 从给定精确上界的逐点共尾度下界反推实际截点的共尾度下界。反证时只在各坐标界住给定共尾子列中当处严格落在端点以下的项，不把逐项例外并成一个小集。
`OrderedCutSpine.profiled_landing` 使用三套给定尺度的同一截点。压平端点 g 与外截点 z 的真实共尾度都沿相应原律趋过 κᵢ 的每个下界，并且真读同一 ν；对外几乎每个 j，同一个 g 在内尺度的 zⱼ 处精确，其共尾度积真读 cf(zⱼ)。`endpointCofs` 只在有限共尾度处用 ℵ₀；不改 g、z 与尺度。`SplitCutReadings.extensions` 允许外与压平理想分别任意真扩张，无需压平扩张可分解。`SplitCutReadings.order` 在原两积上另得共尾比较。
未断言 cf(zⱼ) 属于原固定纯行；未证明无条件 2.7。

### Sh:805 2.7：压平截点的低值或同一外律的严格反序

`OrderedCutSpine.stationary_low_or_alias` 先固定原梯、原内律与外延超滤 K，仅用压平律 W 上前 a+1 行真共尾度的唯一性，排掉有限多个首块索引。其后任一行 a+n、三套给定尺度和任一过阈首块 νᵣ<τ，均有驻多共同截点。若端点共尾度不在 W 下严格低于各自原基数，外超滤压出同一个更早行 a+m，0<m<n 且 a+m≤r。每个相关内律是原有的 Fréchet 律而非超滤：用其全部纯行读数的稳定性反向检验遗漏，再在原 W 还原真 νᵣ。
`EarlierRowAlias` 给出 K 几乎处处真实外截点共尾度等于该内行原长，严格高于原终因子 Θⱼ；其真外读数却严格小于原终行及所有原外晚行读数。没有把逐点次序误作同滤共尾度的单调性。未证明无条件 2.7。

### Sh:805 2.7：可数原行同一外梯的联合回返

`MarginInput.recurrent` 把全部原行因子 A 与各站真内读数 B 一起编入基数仍为 δ 的进展表，取同一光滑生成元。对各有限前缀、各原地址 l，若有更高站同时命中这些帽，就固定一个见证；取对所有这些函数向下封闭的 club。在其与给定 T 的交中，沿站 i 的原内梯依次选 lₚ，满足前 p 项实际读数的帽。用 i 本身作存在见证，反射到严格在 lₚ 与 i 之间的 jₚ∈T，且下次 lₚ₊₁>jₚ。
此后任延 jₚ 的同一外超滤 K 及任一固定 n，推回 lₚ 延原梯，仍读 Bᵢ(n)。若 K 上 Bⱼ(n) 读 τ，光滑性将对应 A(lₚ,n) 带入 τ 帽，得 τ≥Bᵢ(n)。没有取可数驻集交，没有假定全部谱标签进展，也不交换两个滤子的次序。这是为压平律排除首块别名的回返引理，本身不等于无条件 2.7。

### Sh:805 2.7：回返梯上的同律高读数与原三尺度联立低界

`FiniteRowClub.stationary_all_high_return` 在反设下先固定驻集 T 和全套内梯 x、内真值 B，再得驻集多站 i 及回返梯 e。e 与站 i 的内梯不是同一梯。对任一延 e 的外超滤 K，令 W=K⊗D，Dⱼ 为内梯 Fréchet 律。W 本身不必是超滤。
`ReturnedCutSpine.terminal` 给 W 的原终行真值 Ξ>κᵢ^{+(ω+ω)}；`.floor` 给每个晚正行 n 的真值至少 κₜ^{+(a+n+1)}>κᵢ^{+ω}，t 是原序列过 κᵢ^{+ω} 的第一个位置。这是由同一外积在内长度上的读数给出，不假定 K 在原终行直接读高。
`.stationary_clean` 在 K 固定后只选一次 R′，对所有 r≥R′、所有 n（含 0，不限 r<a+n）和任意给定三套尺度，在余终度 κᵢ^{+(r+1)} 的驻集多切点同时保留真实三读数、合成边界，且 W 几乎处处内精确上界的余终度严格小于当地底基数。有限早行用真值唯一性一次避开，后行用上述实下界逐行排除。同律反序不能仅凭因子大小排除；这不是无条件 2.7。

### Sh:805 2.7：先锁全行双 Fréchet 真值，再选律与三尺度

`FiniteRowClub.stationary_locked` 保留回返梯 e 与原内梯 x，在 e 内取严格增子梯 f。对全部水平行（0 为终行，其余为正有限行），同时固定两组真余终度：直接在 f 上的 d、在 f 的 Fréchet 律与各 xⱼ 的 Fréchet 律合成的 W 上的 c。先用 `simultaneous_frechet_minima` 同步所有原行与内长度，再通过实际分裂映射还原 W。没有假设较低谱可数，没有互换乘积。c₀ 严格超过 κᵢ^{+(ω+ω)}，所有晚正行 c_{a+n+1} 严格超过 κᵢ^{+ω}。d 与 c 不混同。
`FullReturnProducts.extension` 让任一延 W 的真理想（proper ideal） U 在原行读 c、在实际地址推前读 d；不要求 U 自身可分解。`LockedReadings.low` 对这些 U 的任一原正行实尺度上的真实切点给出低余终度界。`ReturnedCutSpine.locked_length`、`.locked_landing` 进一步对任一延 f 的 proper 外理想（包括 Fréchet 本身）及任意三套实尺度给出共同着陆和读数。门槛 R′ 在驻集多站上统一，先于站、行、延拓及尺度选择。子梯通过重选真值实现，不许要求它是预指定超滤的大集。尚未由原假设排除此驻集，未证无条件 2.7。

### Sh:805 2.7：同一生成元族下的向右区间与原投影比较

`FiniteRowClub.stationary_gap_relay` 在任意给定驻集 S 及原行表的任意完整 Jech 生成元族 G 上选 C⊆S 及驻集 E⊆C。每个 j∈E 的右邻 yⱼ 决定开区间 (j,yⱼ)；区间内由 C 支撑的真实尾超滤 Vⱼ 同时向 j 反射所有 μ 以下生成元的各正有限行测试，终行用原逐点 pp 和闭性。区间互不交，原地址投影 q 固定。取任意集中于 E 的外真理想 J，`SplitLaw.ultra_refinement` 给其合成理想的任一延伸 U 的精确分解 U=(q∗U)⊗V。这里只因内层都是真超滤才有分解，不能套给旧的双 Fréchet 律。
`OrderedGap.pointwise` 中原行高度 r、被测生成元标签都可依赖 j；0 是终行。若所选行在 J 上真读 ν，则 `OrderedGap.ordered` 给任意 proper 延伸 U 在投影上同读 ν，且新站仍用 r(qℓ) 的任一真值 τ≥min(ν,μ)。若 ν≤μ，同读 ν 等价于新站命中 Gν 这一项，所有低标签均已排除。不覆盖在同一右区间中任意发散的高度，也没有给旧的任意双梯反向不等式或证明无条件 2.7。

### Sh:805 2.7：在同一首隙上交错的真实原行地址

若原结论失败，对任意原生成元族 G 与任意驻集 S，`FiniteRowClub.stationary_relay` 先固定共同的右邻区间、内尾超滤 Vⱼ、全行真实内值表 L、正行地址表 g，再选驻集多可数共尾切点 i 上的首隙梯 e。一次缩到子梯 f，在同一 Fréchet 律上读全表；对应的合成立即给原行全表真值 z。与旧终值及每一正行比较保留 min(旧值,μ) 下界，尤其终行仍至少 Θₜ、晚正行仍至少 κₜ^{+(a+n+1)}。
`InterleavedReturn.shifted_cut` 给 fₘ < y(fₘ) ≤ gₙ(fₘ) < fₘ₊₁，同切点严格增共尾。若 zₙ₊₁ < μ，则 `.displaced` 给原第 n+1 行在这条交错梯上本身模有限真读 zₙ₊₁，且余有限站中间值就是 L；G 的该值生成元命中旧站，该中间地址又在 G 的 zₙ₊₁ 生成元。未把中间地址认成原驻集成员，未声称各高度共用同一位移或 z<μ 总成立；特别不把它等同于无条件 2.7。

### Sh:805 2.7：同一批切点的公共可数支撑

按 Fantasy 的共同切点稿 §§2、4–5。第 n+1 行若有共尾部分落在严格低于 κᵢ 的第 n+1 个后继的帽中，延尾超滤的实际读数同时需达到这个后继并被该帽压住。这里的下界来自全局行谱，既不要求整前缀有模有界的真值，也不假定读数的地址唯一。见 `CutRowData.no_cofinal_low_hat`。§3 的充分上界已由 `FiniteRowClub.omega_of_recurrent_short_rows` 的更一般版本覆盖。

`FiniteRowClub.shared_cut_family` 在原结论失败下对每个给定驻集 S 先取驻 E ⊆ S、统一高度 a、驻多可数共尾切点 H。由 `TracePlateau.shared_anchor` 的同一早站及 `SharedCutAnchor.cross` 的跨目标测试，对 **任意非空至多可数 T ⊆ H** 同取一个可数 X ⊆ E，使 T ⊆ acc X。对每个 i ∈ T 及 X 在 i 的 **所有** 尾超滤 U，终行真值 τ > κᵢ^{+(ω+ω)}，每个 n ≥ a 的第 n+1 行读数在 [Ωᵢ^{+(n+1)}, τ] 中。每个固定目的帽、固定晚行在整个 X 上仅有限命中。各律不要求有相同真值；没有把 X 提升到整个驻集，也没有得到原定理的无条件结论。

再看 `FiniteRowClub.stationary_double_alternatives`。在同一个 E 和同一个生成元系中有以下**两种不同的选择**，各有驻多的顶部切点与统一的两个自然数阈值，并不要求两套梯或两组驻集相同：
1. `SharedHighLeaves`：先选外层站的可数集，再对这些站和顶部一道调用公共 X。全部中间站内梯以及顶部压平梯的原固定晚行、终行都高。外层原行也有真值，但不保证高。
2. `SharedOuterLeaves`：外层原行和压平行均在顶部高，不保证中间站高。先取严格外梯 fᵢ。相邻点 fₛ < fₛ₊₁ 依 `row_anchor_club` 测试，每次只用有限交；外梯严格晚行最终避开顶点终帽，故公共支撑上每一固定晚行随顶部尾滤子避开该帽。

两种选择均给出同样的 `SharedCutWitness`。先在各内梯上稳定可数真假测试，再在外梯稳定这些符号，最后每层仅删有限前缀留 Y。每个测试在整个 Y 趋向顶部时最终决定。故 `OmitsFirstBlock` 排除所有 Y 上趋向顶点 i 的尾超滤、每条正有限原行读取任意 r ≥ R 的 κᵢ^{+(r+1)}，不要求该律来自某一预选 Fubini 和。 `SharedCutWitness.retained` 同时保留已有压平律和每个扩张。 `OmitsFirstBlock.low_profile`、`SharedCutWitness.low` 的结论在原适当律上；`SharedCutWitness.landing` 对预给的真实尺度保持同一截点、外律和各内梯 Fréchet 律。低坐标剖面不是终行，也未证明低剖面与原终行同谱。

本组以 #475 已锁定的 Lean 4.30 为基线；未在 4.36 版主干重验。

### Sh:805 2.7：实际低剖面的同律矩形

在共同切点的两种高值配置上，给定任意可数列 `ProfileRequest`：每项可重新指定晚行、第一块目标秩、三套尺度及该项所需的 club，允许重复。`SharedCutWitness.profile_rectangle` 先在每项实际尺度的 club 上选切点 αₘ 和低剖面 gₘ，再把这批剖面和全部第一块标签收入**新的一套**光滑生成元。只沿用先前证明的实际真共尾性，不迁移任何旧帽的成员关系。

存在 Z ⊆ Y，保留每条内梯的尾部，并有随外站发散的自然数预算 h。对任意大小 ≤ δ 的指标域、任意真理想 K、叶点映射 l 和请求选择 t，只要 K 下叶点集中 Z、沿原序趋 i、且 t ≤ h(q(l)) 几乎处处成立，就有：

* 读到的是实际端点的共尾度，小于对应叶点基数并趋向 κᵢ。
* 这个变化剖面的真共尾性与目标第一块标签 κᵢ^{+(rank(t)+1)} 的乘积在 **同一个 K** 上逐个候选值等价。
* 恰当 rank(t) 在 K 上最终恒为 r 时，读到 κᵢ^{+(r+1)}；最终超过每个有限界时，读到 Θᵢ。若两者均不成立，则没有真共尾性。

此处 K 只需 proper，不要求正规、可数完备、超或可拆成内外和。保留固定尺度上的真实切点，但不把原精确上界对任意新 K 宣称仍然精确；第一块标签的乘积也不是原终行。未证原定理 2.7。

### Sh:805 2.7：每一余叶胞的全谱分离

把 #478 的叶集 Z 按真实外站 j 分胞，Zⱼ = {ℓ ∈ Z | q(ℓ)=j}。在每胞可任取剖面共尾度的 **整个 pcf** 中的一枚标签，含主超滤值。对任意扩张原外层 Fréchet 的 proper 理想 J，以及预算内站变请求 t，所得横切在这个 J 上有真值 τ，当且仅当请求的目标秩在 J 下最终固定于 r 且 τ=κᵢ^{+(r+1)}，或目标秩发散且 τ=Θᵢ。证明为每个局部读数选择实际内超滤，构成一条新的和律，按原 q 投影，以 `SplitLaw.order` 双向传送；不假设给定的任意律可拆成和。

`SharedCutWitness.owner_spectra` 在相同的 Z 和实际切点上给出一起发散的预算。对最终每一外站，预算内每个请求的整胞谱恰为该胞各叶因子加上真实内梯读数 η，后者同时是所选外尺度截点的端点共尾度。原第 n 行的整胞谱同理是叶因子加 Lₙ(j)。**两个集合不交**，同时适用于所有预算内请求与原行，包括 n=0 的原终行。目标秩不同的两项低剖面全谱也不交。由此不能用整胞剖面读数直接认作某固定原行的整胞读数；这不排除高于预算的变行，不是原 2.7 闭合。

### Sh:805 2.7：同一批真低剖面和原行的整表谱

保留 #478、#479 在指定尺度和 club 上选择的实际切点。记 χ=κᵢ，νᵣ=χ^{+(r+1)}，Θ=χ^{+ω+1}。每个请求 m 带实际目标秩 r(m)，不要求秩互异、单调或发散。先定实际切点，再在真剖面与原行的和域上另取同一组光滑生成元，不把旧生成元无依据地延长到新坐标。剖面侧为满足进展性使用的临时填充在所有菜单坐标上都不生效。

`SharedCutWitness.whole_menu` 给同一批叶 V 与逐站预算 t，V 在每个原内梯保留余有限多项，t 沿 V 趋于 i 的普通尾发散。只取 0<t(qℓ) 且 m≤t(qℓ) 的坐标。对**任意**请求子集 M，在这些真实坐标上的整表 pcf 高于 χ 的部分恰为实际 νᵣ₍ₘ₎（m∈M），并且当且仅当秩在 M 无界时再加 Θ。终行及高度 a+2、a+3、… 分别置于 0、1、… 槽，对应预算内全部坐标的整表谱在 (χ,Θ] 为空。这里任取见证律，不要求它支配已给定的外尾或内尾。两项都是索引和域上的 OnSupport；低于或等于 χ 不声称全局分离。

关键是 χ^{+ω} 处的原 pp 假设：Θ 帽连同有限多个初段帽覆盖全部 νᵣ 帽；每个真高原行都可避开这个固定有限并，纵向对角取预算。剖面每个坐标在自身目标帽且不在更低的首块帽，故一个 νᵣ 读数必须来自相应的秩。再用生成元闭性或最大谱取得无界情形的 Θ。这仍不排除预算以外发散高度，也没有给出低剖面到原行的逆向生成元包含。不是原定理的无条件证明。

### Sh:805 2.7：任意 club 限制下的驻集峰值与同律转移

[Sh:805, Theorem 2.7](https://shelah.logic.at/files/199386/805.pdf#page=10) 的反设后果，而非该定理的无条件证明。这里另从共同切点的高值律出发，不要求已经选好的单一阶梯还保持以下所有驻集性质。

* `FiniteRowClub.pressure_tower`：给定任意驻集 S，从 S 选出一个统一的 E 与高度阈值 a。在余终度为 ω 的切点 i，考虑原 E∩i 上延尾超滤的族，其终读数严格超过 κᵢ 的第 ω+ω 次后继，所有 m≥a 的第 m+1 行读数介于第 ω+m+1 次后继和终读数之间。对任意 club D，驻集多个 i 有这样的真实律且 D 为其大集。阈值只取一次；用的是可数个 club 的交，不是可数个驻集的交。
* 对一个乘积取含 D 的候选律的最大读数。实际最大值由生成元及聚点给出；再把 D 选得使任意进一步 club 限制仍驻集多地保留最大值。否则依次缩 club，可从可数交中取到同一存活切点上的严格下降基数列。逐行进行，得固定表 s 和递减真实律族 Wₙ，Wₙ 同时读出前 n 项（第 0 项为终行）。
* `pressureIdeal` 在每个有限阶段都是正规真理想。任意延伸该阶段的外超滤，都有一个集中在 E 且包含所有 club 的原域超滤，同读前 n 行。先在每个指定 club 上显式取和，再按有限检验取聚点；未假定任意超滤有分解。每个正有限行 t 的共同读数大于 μ 而至多 μ 的第 t 次后继；特别 `ClubScoreTower.first_true` 已经给第二阶段理想上第一正行分数的真共尾度 μ⁺。
* 各阶段理想的递增并仍是真理想；`ClubScoreTower.same` 与 `transfer_bound` 在任意延伸并理想的外超滤上给同一个原超滤，保存全部固定行读数。不声称该并仍正规、每个切点可同时达到全部峰值，或这些读数已经矛盾。

### Sh:805 2.7：保留指定原律与任意移动行测试

[Sh:805, Theorem 2.7](https://shelah.logic.at/files/199386/805.pdf#page=10) 反设下的新后果，不是定理本身。这里用真正的高值律，不把峰值表上新选的原超滤说成预先指定的一枚。

* `FiniteRowClub.reservoir`：在任意给定的驻集中选 E 和统一的晚行起点 a。每个驻子迹 S⊆E 都在驻多余终度为 ω 的切点 i 上有集中于 S∩i 的原高值尾律。证明先对每个早站记录能避开其全部晚行的驻多目标切点。若没有统一起点能留下驻多早站，用可数个 club 的交构成反例源，再对这一源使用共同锚点即矛盾。换成任意驻子迹后，重新选其锚点 club，保留实际早站及其驻多目标，不要求两个驻集相交。
* `ClubReservoir.projections`：原二元域 (i,j) 上的同一个真理想，第一边缘恰为压力理想，第二边缘恰为 E 上的非驻理想。两个边缘各自正规；没有宣称二元理想正规。
* `ClubReservoir.lift_source`、`proper_source`：先给任意延伸第二边缘的超滤或真理想 V，再把 V 精确实现为以 (切点，真实尾律) 为指标的和。后者可能是大域；未把任意指定的二元律当作可分解。若改为先指定延伸第一边缘的超滤，`site_triangle` 给另一种选择；不能任意同时指定两边。
* `moving_source`、`moving_ultra`、`MovingTriangle.preserves`：在小的原二元域上仍精确保留 V 及其任何进展乘积的真共尾度判定。每个切点函数 g(i)<i 都在所选律上满足 g(i)<j<i。任意由 i 选择的 n(i)≥a，在第 n(i)+1 行对所有低于 Ωᵢ 的第 n(i)+1 次后继的移动帽子分别检验不命中；终行对至多 Ωᵢ 的第 ω 次后继的帽子同样成立。各测试在同一律上分别成立，不能逐点把所有测试相交，也没有允许 n 依赖 j。

### Sh:805 2.7：保一条精确边缘的全宽小支撑和

[Sh:805, Theorem 2.7](https://shelah.logic.at/files/199386/805.pdf#page=10) 反设下，`FiniteRowClub.reservoir` 已在任意指定驻集内给出 E 和高度 a。这里不把反设后果当作原定理。

* `joint_law_marginal`：给定外超滤 K、内超滤 Wₓ、取值域势至多 κ 的投影 π，以及同一进展表上至多 κ 个乘积与 K-大事件。真和的每一目标值严格大于对应乘积的每个坐标。则可用至多 κ 个真实内律组成一个小和，保留所有所列真读数与大集，并且 **π 边缘按全部子集精确保持**。构造先用正帽内的严格低值做关闭标记，统一定位再恢复原律。对每个 K-大集在原边缘 L=π₊K 上选穿过该集的截面，K 本身是这些截面抬升律的超滤和；对这层作定位，最后展成小域。标记与检验均在同一枚外律上分别成立，不取 κ 个大集之交。
* `ClubReservoir.small_source`：给定任意延伸 E 上非驻理想的原超滤 V，先固定一枚相容的切点超滤 L，再给任意至多 δ 个按原站点变动的高度表、club 及 V-大事件。存在大小至多 δ 的一个外域 Y、其上一枚超滤 D 和真正的高值切点律 e(y)。切点投影恰为 L。每张给定表和所有固定行（包括终行）在 V、小和以及 D 上的局部真读数积三处同读；每个指定事件仍大。若已给相容的原大和，`schedules_over` 保该和的原切点边缘。
* `ScheduledLift.high` 给每个抽中切点原来的余终度、晚行及终行双层高界；`reselect` 还允许构造后按 y 重选行，在这套小和内与分数积同读。重选不保证在原 V 上有同一个读数；未要求两边缘可任意同时给定，也未断言小和的源边缘逐集合等于 V。

### Sh:805 2.7：同一大域上的小标签商与移动高度的精确谱

沿 #482、#483 的原切点和内超滤。这里不先抽样，允许外指标集 X 的势很大。
若每一内读数在外理想 K 模下由小标签 π(x) 对应的正则基数表示，且固定内因子与标签表各自进展，
则 `LabelQuotient.proper_iff`、`LabelQuotient.spectrum` 同时给出真共尾度与全部延拓超滤谱的精确传递。
先用小表上的截面作中介，再逐一提升商上的超滤；不假设给定的外超滤在各纤维上可分解。

对任一 `ClubReservoir`，原有限行读数有共同 club 上的地址表，正有限行 n+1 的标签在原第 n+1 行、
或 μ 的第 1 至 n+1 个后继中。晚行在第一种情形下的接收基点至少是原站的第 ω 个后继。
对任意依赖整对 (站,内律) 的选择 m，`AddressTable.mixed` 把地址商的谱算成所有实际固定高度命中标签组成的 pcf；
真值存在恰须命中标签一致。用到外层 club 理想的可数完备性，不把各个延拓超滤当作可数完备。
`AddressTable.escape` 刻画越过 μ 的第 ω 后继的分支，不假定其 pp 最小。
这里没有得到终行 club 结论，也没有把有限行的谱纯性用于任意混合图。

文献：[Gitik–Schindler–Shelah, Sh:805, Theorem 2.7](https://shelah.logic.at/files/199386/805.pdf#page=10)。

### Sh:805 2.7：全局有限回返与无有限回返时的真共尾度

沿 `ClubReservoir` 的原驻集 E、原光滑闭生成元 G，写 Θμ=μ 的第 ω+1 个后继。
`CutRowData.cofinal_graph_test` 对同一共尾真滤律 V 给出有限回返的充要条件：
终行真值为 μ 的第 r+1 个后继，当且仅当每个给定的逐站下界都允许一张高于它的正有限行图在 V 上真读同值。
证明用一个正帽和全部较低有限后继的负帽；不能把逐站下界随意换成常数。

`FiniteRowClub.top_return_alternatives` 在原失败假设下抽取可数共尾站上的驻集 E。若 NS|E 某超滤延拓把终行读入有限后继带，
就在某个驻子集上实现同一有限标签，且所有充分高的正有限行与终行同时满足这组帽测试。
这里只选驻子集，并不宣称它属于原超滤。
否则 `AboveGlobalOmega.terminal_hat` 用正规高度上界逐个排除驻反例块，得 NS|E 几乎处处进入 Θμ 帽。
于是终行在 NS|E 上真读 Θμ；`AboveGlobalOmega.exact_spectrum` 对任意依赖整对（切点，内律）的高度选择，
把整个地址谱精确算为实际固定高度命中的有限码，外加且仅当码无界时的 Θμ。

后一分支中，一次选取可数个不交驻块、原站图、整对高度表和提升超滤列，使任一延拓余有限律的真滤律下，
终行、原站图、实际地址投影、所选有限码列都真读 Θμ（`SlotRealization.simultaneous`）。
未预设 pp(μ 的第 ω 个后继) 最小。以上只控制全局顶带，未排除 μ 以下原终行的非法标签。
来源：[Sh:805，Theorem 2.7](https://shelah.logic.at/files/199386/805.pdf#page=10) 的原问题；这里是必要条件分析，不是无条件定理。

### Sh:805 2.7：有限行窗的精确局部缺口与双边同律

- `CutRowData.short_hat_iff`：在切点竖向门槛之后，同一尾超滤确读低于 Ωᵢ 的该行后继界，当且仅当该行在终帽中几乎处处。对尚未越过这个门槛的统一起点，改用全部横标帽；有限真低帽控制该并。
- `CutRowData.contact_gap`：固定平台、正起点不低于平台门槛时，对任意 T，完整高内律能含 T 的切点，恰为有非空前段且共尾度 ω、在平台与 T 交集的任一后缀都没有有限行窗被单个谱上限 ≤ Θᵢ 的集合逐站命中的点。每个有限窗可选不同站；经有限交才得到单一超滤。反设原结论失败，任意驻集内有固定平台与起点，平台的任一驻子集、任一更高起点都有驻集多个这样的点。反过来只需一个驻源在 club 多数相应极限点每个正起点有覆盖即可。
- `CutRowData.joint_gap_iff`、`joint_gap_ultra_iff` 的共同底域是实际对 (i,U)，不是仅含两站的域。给定两侧超滤，逐一把每个源大集的完整缺口检成切点大集，恰好可同取指定边缘。一般适当律还需保正集。`cutSelfReturn_iff` 则不预定共同边缘，等价于每个有限着色、每个 club 都有真切点与其内律几乎处处同色并同落该 club。
- 不假定自返，未从原前提推出有限窗覆盖，不是 2.7 全证；只对叠支 4.30 验收，不表示已与 4.36 主线集成。

### Sh:805 2.7：自返与同律原行反序的二分

- 允许各真切律各有起点，记 R(S) 为能在 S 上承载这种律的切点。若无自返，有限着色与同一 club 上没有同色边。使 R(S) 的驻颜色数最小，再把 S 精缩到原平台 E。取 R(E) 中一个驻颜色，缩到 T；每个驻 H⊆T 必有驻集多个点落在 R(H) 而不落在 R(E)，否则 R(H) 的驻颜色真少于 R(E)。
- `FiniteRowClub.reversal_alternatives`：先固定 T 上 Wⱼ 与实际所有后继行的地址表 sₙ(j)，再对这唯一一表的可数个闭包 club 取交，之后才取外切 i。任合格的外律 U 在任意晚处有同一行 n：其读数至少 Ωᵢ 的第 n+1 后继，推迟到 sₙ(j) 反而恰读 κᵢ 的第 r+1 后继（r≥n）。U 几乎处处 j<sₙ(j)<i，κ 的该地址值不低于 Ωⱼ；推迟地址就是 Wⱼ 的真读数地址。
- `ReversalPacket.mixed`：还可按每站有限测试，一次选出较早原站 z(j)<j。对预算之内、站边缘保持原 U 的任意适当混合律，两侧同读第一块分级谱。发散时两侧真读 Θᵢ，中间的每个真读数都严格越过 κᵢ 的第 ω+ω 后继。取预算前一位即得到单一确定高度图与同一 U 的三个真值，不必换律。`FiniteRowClub.fork_alternatives` 保留驻集遗传结论。
- 自返和反序都未排除。没有用逐点因子大小推 tcf 单调，不是 2.7 的无条件证明。当前仅为 4.30 叠支，不含 4.36 主线验收。

### Sh:805 2.7：两条相反的嵌套终列及混合谱的严格分离

- `FiniteRowClub.pair_alternatives` 在原反设下区分自返与两条固定驻列 E、T。无自返时，在同一套生成元、先限 club 和颜色的真实源上做 RowAnchor。漏掉同色早站会给同色全高边，故每条列的早终标逐一落入后终帽。任一切点、任一原尾律读出的帽必吞整条同侧前缀，给出同一个真极大值。
- 在各自的积点上记真读数为 p、q。再读一次列值可用真 Fubini 返回原前缀；相等点无界将迫使在交叉高读站相等。故同一个 club D 上 p 与 q 处处不等，且两侧次序在两个驻集上相反。对任意后选共尾子迹，`TerminalColumnPair.bounded` 仍给模有界的真反序。`TraceColumn.exit_pp` 把真实接收点提升到首个过 Ωᵢ 的原地址，不混同 κᵢ 与 Ωᵢ 的伪幂。
- `TerminalColumnPair.strong` 允许两边各先给任意驻子迹，随后仅各缩一次且用同一高度门槛。所有晚原行在每个相反站的全局谱都跳过整个初区间，每个相反切点的全部原尾律同时合格。连终槽与任意晚高度混合的两份完整 κ 以下谱也不交：若有无界公共谱，取共同标签列的一个真实外读，在同侧原前缀被夹到第一块内，成为已排除的共同原载体标签。此步不把任意混合标签当作原固定行。
- 这是无自返分支的必要结构，取材于 Sh:805 定理 2.7 与同律整行谱缺口思路。未排除自返，也不由真同律反序直接推出矛盾；不声称原定理已证。

## 尾序尺度

[ScalePoints](../InfinitaryCombinatorics/PCF/ScalePoints.lean) 在同一 universe 内分开尺度长度 X、坐标 I 和正规基数族 a。这里的比较是最终逐点严格小于。尺度要求每个截面都被某项最终严格支配。通常取 I 为奇异基数 κ 的共尾度，X 为 κ⁺。定理逐一列出对这些参数用到的条件。

[好点、反射和弱平方](SquareCichon.md) 说明同一乘积上的尺度比较、club 和驻集两种结论、双基数反射的量词，以及坏点如何阻碍弱平方。这部分独立于精确上界的幂集间隙。

## 来源

Exact 的树码大小估计、Trichotomy 的有向性论证和 Transfer 中的共尾序嵌入论证改编自上述固定版本的 CanonicalProduct、PcfGeneratorConstruction 和 PcfNoHoles。此处递归值、闭坐标、剖面、谱表示和理想归纳均使用本库的固定指标接口。

本次沿用同一版本的 `PcfIdempotence` 的 Fubini 比较、`PcfPointwiseCover` 的有限逐点最大值、`Generators` 的理想刻画及 `PcfTransitiveGenerators` 的特征截面与路径方法。逐点覆盖只需每个谱值一条通用序列。传递性证明用同层截点的最小上界取代对所有长初段的预先精确化。
