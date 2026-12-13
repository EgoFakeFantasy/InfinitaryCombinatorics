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

## 同层的精确上界与生成元

取无限的 I。除基数和序数参数本身外，以下证明中用来取基数、枚举或递归的指标、坐标、截面、树码与映射支撑都属于 Type u。标签允许重复。

1. [Exact](../InfinitaryCombinatorics/PCF/Exact.lean) 在每个坐标添一个顶点。W 型叶子表示全顶截面，节点取各子截面的对角，并在有反例时选一个反例截面。若 θ 正则且 2^|I| < θ，整组坐标的最小上界代码只有至多 2^|I| 种，因而有一个代码共尾出现。加入反例的节点会违背最小性。这证明了任意理想上逐点最终严格递增 θ 序列的精确上界定理。
2. [Trichotomy](../InfinitaryCombinatorics/PCF/Trichotomy.lean) 按达到顶点的坐标分解。结论为后继有向、全局尺度或局部尺度与剩余有向区域。奇异基数处用较短共尾子集分两次取界。
3. [Ultra](../InfinitaryCombinatorics/PCF/Ultra.lean) 中 `ultra_tcf_indexed` 只要求各坐标正则，允许有限指标和重复坐标。取最小共尾族，用超滤子的全序性给短族取严格上界，排除有限和奇异共尾度，再递归生成尺度。
4. [Generators](../InfinitaryCombinatorics/PCF/Generators.lean) 中 `directed_indexed`、`generator_indexed` 和 `generators_for` 要求各坐标正则且 2^|I| < a(i)。`below_le_of_directed` 由超滤子扩张证明阈值理想在满足相应有向性的理想中最小。`regular_step` 证明局部尺度的支撑 b 满足对所有 s，s ∈ J<θ⁺ 当且仅当 s ∖ b ∈ J<θ。对谱值，b 为正集，局部化后真共尾度为 θ。
5. [Spectrum](../InfinitaryCombinatorics/PCF/Spectrum.lean) 用理想跳跃而非谱的高层子类型编码谱值。`spectrum_enumeration` 同时给出 k 和 b，两者的定义域都是 Set I，k 的值域恰是谱，b(S) 生成 k(S) 对应的层。`maximum_possible` 扩张所有谱值下方理想的并，所得真共尾度就是谱的最大元。

旧单射版公开定理保留。新代码可优先使用不要求单射的版本。原谓词版 PCF/Internal 文件及其枚举转换已退出主库。没有对生成序列额外要求光滑性、闭性或传递性。

## 无空隙

[NoHoles](../InfinitaryCombinatorics/PCF/NoHoles.lean) 的 `no_holes_indexed` 要求各坐标正则，|I| < a(i)，且每个满足 2^|I| < ρ ≤ a(i) 的正则 ρ 都在值域里。若 μ 属于谱，θ 正则且 2^|I| < θ ≤ μ，则 θ 也属于谱。

[Profile](../InfinitaryCombinatorics/PCF/Profile.lean) 把闭坐标下方的开初段表示为原坐标的子类型，用该良序的共尾度定义剖面。若在超滤子大集上各初段共尾度至多 λ，可用 λ^|I| 个截面支配，故 λ^|I| < θ 时不可能。[Transfer](../InfinitaryCombinatorics/PCF/Transfer.lean) 把剖面映回原指标，逐点舍入到共尾列后再在同一纤维上统一取界。该证明允许指标映射多对一。

当前幂集间隙仍强于一般 progressive 条件。更弱假设下的生成元和无空隙定理需要不同的数学论证。

## 尾序尺度

[ScalePoints](../InfinitaryCombinatorics/PCF/ScalePoints.lean) 在同一 universe 内分开尺度长度 X、坐标 I 和正规基数族 a。这里的比较是最终逐点严格小于。尺度要求每个截面都被某项最终严格支配。通常取 I 为奇异基数 κ 的共尾度，X 为 κ⁺。定理逐一列出对这些参数用到的条件。

[好点、反射和弱平方](SquareCichon.md) 说明同一乘积上的尺度比较、club 和驻集两种结论、双基数反射的量词，以及坏点如何阻碍弱平方。这部分不使用生成元定理的幂集间隙。

## 来源

Exact 的树码大小估计、Trichotomy 的有向性论证和 Transfer 中的共尾序嵌入论证改编自上述固定版本的 CanonicalProduct、PcfGeneratorConstruction 和 PcfNoHoles。此处递归值、闭坐标、剖面、谱表示和理想归纳均使用本库的固定指标接口。
