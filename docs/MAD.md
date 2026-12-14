# MAD 族的构造与应用 · MAD constructions and applications

[中文](#中文) | [English](#english)

## 中文

导入 `InfinitaryCombinatorics`，打开 `InfinitaryCombinatorics.MADTheory`。例子见 [Examples](../Examples.lean)。这里 MAD 要求族本身无限。正集指不属于生成理想 I(A) 的集合。完全可分要求正集包含一个完整成员。

| 假设 | 结论 | 入口 |
|---|---|---|
| 𝔰 ≤ 𝔞 | 给定可数无限 AD 族，可以扩张为完全可分 MAD。特别地，𝔰 = ℵ₁ 足够。 | [completely_separable_extension_of_s_le_a](../InfinitaryCombinatorics/MAD/CompleteSeparation.lean) |
| 𝔞 = 𝔠 | 可指定任意大小小于 𝔠 的无限 AD 族。 | [completely_separable_extension](../InfinitaryCombinatorics/MAD/Tight.lean) |
| 𝔟 = 𝔠 | 同样可指定初始族。扩张同时完全可分且 tight。对每列正集可取一个成员，它包含于这些正集的并且与每项有无穷交。 | [tight_separable_extension](../InfinitaryCombinatorics/MAD/Tight.lean) |
| 完全可分 | 每个正集包含恰好 𝔠 个完整成员，因而全族大小也是 𝔠。 | [CompletelySeparable.many](../InfinitaryCombinatorics/MAD/Abundance.lean) |

### 可复用步骤

1. [Bookkeeping](../InfinitaryCombinatorics/MAD/Bookkeeping.lean) 在 𝔠 的初始序数上枚举任务，保留两两关系和向上持久的结论。控制每一步的既有族大小无需 𝔠 正则。
2. [Escape](../InfinitaryCombinatorics/MAD/Escape.lean) 在无穷交迹少于 𝔞 时抽取正交子集。[Tight](../InfinitaryCombinatorics/MAD/Tight.lean) 在 𝔟 以下用一个共同上界同时对角化。
3. [块分裂](../InfinitaryCombinatorics/MAD/BlockSplitting.lean) 与 [正分裂](../InfinitaryCombinatorics/MAD/PositiveSplitting.lean) 给出长度 𝔰 的统一分裂序列。[新分支](../InfinitaryCombinatorics/MAD/SplitBranch.lean) 使用每个旧成员至多排除一条分支的事实。[正对角集](../InfinitaryCombinatorics/MAD/PositiveDiagonal.lean)、[指标上界](../InfinitaryCombinatorics/MAD/SplitCofinality.lean) 和 [早期迹计数](../InfinitaryCombinatorics/MAD/EarlyTraces.lean) 使 [node_escape](../InfinitaryCombinatorics/MAD/NodeEscape.lean) 得到新的正交成员和未用节点。最后一步用到 𝔰 ≤ 𝔞，未覆盖 𝔞 < 𝔰 < ℵω。

### Mathias–Příkrý 力迫与旧 MAD

[Chodounský–Guzmán，第 2–3 页及命题 70 前](https://www.matmor.unam.mx/~oguzman/MAD%20survey.pdf#page=3)，[Brendle 等，命题 22 前](https://arxiv.org/pdf/2206.14936#page=9)，[Guzmán–Hrušák–Martínez-Celis，§1](https://www.matmor.unam.mx/~michael/preprints_files/GuzmanHrusakMartinez.pdf#page=1)。使用生成理想 I(B) 的对偶滤子，不是任意正集作储备的版本。命名空间 `Forcing.MadMathias`。

- `MadMathias`：有限茎和其上方的储备，均位于给定的 u 内。储备在 u 中余小；`normalize` 把给定储备收窄到茎上方。相同茎构成中心集，故 σ-中心，布尔完备化满足 ccc。`possible` 精确读出每个条件可能加入的点。
- `MadMathiasImage`：茎并名字在 u 内，恰在 u 正时无穷。对任意旧集 s，`finite_iff` 与 `meets_iff` 分别判定与 s 有限交、无穷交的真值为顶，判据是 u ∩ s 属于、不属于 I(B)。`destroys` 因而给出破坏旧 MAD 的具体名字。
- `MadMathiasReduction`：对任意旧函数 f，像与 s 有限交当且仅当去掉 s 的一个有限子集后，逆像在 u 上小。u = ℕ 时，额外要求有限集逆像小（或有限）分别得到 `katetov_iff` 和 `katetovBlass_iff`。无纤维条件且目标 A 是 MAD 时，`image_iff_local_reduction` 恰需在 u 的某个正子集上有约化。这里只刻画地模函数给出的直接像，不涵盖任意名字，也未由 ccc 推出保不支配性。

### Shelah–Steprāns：同时选取与力迫保持

- [Brendle–Guzmán–Hrušák–Raghavan](https://arxiv.org/pdf/2206.14936)，定义 7、命题 12、引理 17、命题 30(3) 的 SS → Random、Cohen 两项。这里不涵盖 Sacks 或 fin×fin-like 假设。
- `MAD/ShelahSteprans`：`SetIdeal.FinPositive` 要求对每个小集有一整块与之不交。`ShelahSteprans.select_nat` 的有限打包给出 `simultaneous`，即对任意可数多行，**同一**小集逐行包含无穷多块。经单点块与 `ss_iff_generated` 得到 `SS.tight`、`SS.mad`（还需无穷 AD）。
- `Forcing/RandomMad`：`Random.finite_cut` → `hitTests_positive` → `simultaneous_small`。对任意有限测度、非零布尔条件及可数多正集名字，找同一旧小集，在原条件下与各名字交无穷；不要求独立性。`mad_below_of_ss` 排除任何条件下的新正交无穷集，`ground_mad_of_ss` 同时给出 AD 与极大性。`Cohen.preserves_ss_mad` 复用 tight 保持。均不声明新模型中的最小基数。

### Shelah–Steprāns 性与理想的开覆盖

`MAD/SSHurewicz` 形式化 [Brendle–Guzmán–Hrušák–Raghavan](https://arxiv.org/pdf/2206.14936#page=9) 定义 21 的两种有限选择与命题 22。由彼此不交的有限子族给出列选择；对每个理想小集，存在固定一列最终避开它。第 n 行只需取前 n+1 列。

`MAD/IdealCovers` 在 Cantor 空间的实际理想编码上处理任意环境开覆盖。`SetIdeal.selectCodes_iff` 把一次有限选择按指定行集的覆盖性质化为有限块选择。对真理想，这分别给出 Menger 与 Hurewicz 的充要条件；后者等价于每一点最终被每行覆盖。`SS.hurewiczCodes` 将结论用于无穷几乎不交族。覆盖论证参考 [Chodounský–Repovš–Zdomskyy](https://arxiv.org/pdf/1401.2283#page=3) 的紧性方法，采用理想而非对偶滤子的记法。此处不以组合定义代替力迫结论。

### Mathias 力迫的保无界性

`Forcing/MadMathiasReading`、`MadMathiasBlocks` 和 `MadMathiasPreservation` 在同一个 Mathias–Prikry 完备布尔代数中证明 [Chodounský–Repovš–Zdomskyy](https://arxiv.org/pdf/1401.2283#page=7) 引理 1.3、定理 1.4 的生成理想版本。对任意真生成理想，理想编码子空间为 Hurewicz，当且仅当此力迫几乎有界，当且仅当它保持每个地模无界族。无限指标集在地模函数之后选取；截断比较在指标集外填零。这里不是 ω^ω-有界性的断言。

正向按每个有限茎统一控制所有余集；反向由任一正块列构造一个布尔分割名字，同时最终支配每个旧小集的首个避让端点函数。`ss_preserves_and_destroys` 表明：无穷 AD 族满足 SS 时，同一 σ-中心力迫保留所有地模无界族，却破坏该 MAD 族的极大性。

### Canjar 判据与对偶滤子

`Forcing/MadMathiasCanjar` 用同一 Mathias 有限茎读取及首端点名字证明：真生成理想的 Menger 性当且仅当其对偶滤子的 Mathias 力迫不加支配实。若有限选择失败，一个名字以布尔值顶支配所有旧函数；若成功，每个名字都被某个固定旧函数以布尔值顶逃开。这比保持所有旧无界族的要求弱，不把 Menger 与 Hurewicz 混同。

`Forcing/MadMathiasFilter` 证明真自由滤子的余集条件与原力迫完全一致；利用逐位取反把环境开覆盖在理想编码与滤子自身编码之间双向搬运。因此 [Chodounský–Repovš–Zdomskyy](https://arxiv.org/pdf/1401.2283) 定理 1.1、1.4 的滤子原述不再要求给定 AD 生成族。

### Mathias 力迫中的旧分裂集

`Forcing/MadMathiasSplit` 在原完备布尔代数中处理任意子集名字，仅读取其无穷部分。对小于 𝔟 个名字有同一列旧区间，使每个名字在其无穷部分都与任意旧无穷子列的区间并无穷相交；取奇偶子列即得同一个旧分裂集。这用的是 Hurewicz 选择，不只是 Menger 选择。`shelah_steprans_mathias` 把 [Chodounský–Guzmán](https://www.matmor.unam.mx/~oguzman/MAD%20survey.pdf#page=18) 命题 70 的各项接在一起：同一 σ-中心力迫满足 ccc，不加未被旧集分裂的无穷集、不加支配实且几乎有界，保持所有旧无界族，但由泛实本身破坏原 MAD 的极大性。没有迭代假设或迭代结论。

### 函数、谱与拓扑

- [van Douwen 族](../InfinitaryCombinatorics/MAD/VanDouwen.lean) 在无额外基数假设下构造大小为 𝔠 的两两最终不同函数族。用未使用的函数作为储备，每步处理一个无穷定义域上的部分函数。[Graphs](../InfinitaryCombinatorics/MAD/Graphs.lean) 给出真正的子类型定义域表述，并证明加入竖列后函数图像构成 MAD 当且仅当原族满足 van Douwen 条件。
- [谱](../InfinitaryCombinatorics/MAD/Spectrum.lean) 的最小元为 𝔞，最大元为 𝔠。把 MAD 族 A 的各成员细分成谱中大小 κₐ 的 MAD 族，得到大小 max(|A|, supₐ κₐ)。由此谱对可数上确界封闭。
- [Ψ 空间](../InfinitaryCombinatorics/MAD/Psi.lean) 中自然数子集的闭包紧当且仅当它属于 I(A)。tight 等价于对每列闭包非紧的自然数子集，存在同一个紧集与每项有无穷交。[经典应用](../Formalizations/Classics/Psi.lean) 用非空开集列的聚点判据表述伪紧性。

## English

Import `InfinitaryCombinatorics` and open `InfinitaryCombinatorics.MADTheory`. See [Examples](../Examples.lean). MAD families are infinite here. A positive set lies outside the generated ideal I(A). Complete separability requires literal containment of a member.

| Hypothesis | Result | Entry point |
|---|---|---|
| 𝔰 ≤ 𝔞 | Any countably infinite AD family extends to a completely separable MAD family. In particular 𝔰 = ℵ₁ suffices. | [completely_separable_extension_of_s_le_a](../InfinitaryCombinatorics/MAD/CompleteSeparation.lean) |
| 𝔞 = 𝔠 | Any infinite AD family of size below 𝔠 may be prescribed. | [completely_separable_extension](../InfinitaryCombinatorics/MAD/Tight.lean) |
| 𝔟 = 𝔠 | For the same range of seeds the extension is also tight. One member lies inside the union of any sequence of positive sets and meets each term infinitely. | [tight_separable_extension](../InfinitaryCombinatorics/MAD/Tight.lean) |
| Complete separability | Each positive set contains exactly 𝔠 members. The family has size 𝔠. | [CompletelySeparable.many](../InfinitaryCombinatorics/MAD/Abundance.lean) |

### Reusable steps

[Bookkeeping](../InfinitaryCombinatorics/MAD/Bookkeeping.lean) schedules persistent requirements on the initial ordinal of 𝔠 and preserves pairwise constraints even for singular 𝔠. [Escape](../InfinitaryCombinatorics/MAD/Escape.lean) extracts an orthogonal subset from a positive set with fewer than 𝔞 infinite traces. Below 𝔟 one common bound supports simultaneous diagonalization.

For 𝔰 ≤ 𝔞, use a sequence of 𝔰 positive splitters. Each old member rules out at most one branch. Along a fresh branch, take a positive diagonal and bound the countably many indices below 𝔰. Counting earlier traces leaves fewer than 𝔰, hence fewer than 𝔞. [NodeEscape](../InfinitaryCombinatorics/MAD/NodeEscape.lean) produces an orthogonal member with a fresh label. The argument leaves 𝔞 < 𝔰 < ℵω untreated.

### Shelah–Steprāns selection and forcing preservation

- [Brendle–Guzmán–Hrušák–Raghavan](https://arxiv.org/pdf/2206.14936), Definition 7, Proposition 12, Lemma 17 and the SS → Random and Cohen cases of Proposition 30(3). Not the Sacks case or the fin×fin-like hypothesis.
- `MAD/ShelahSteprans`: `SetIdeal.FinPositive` requires one **whole** block disjoint from any given small set. Finite packing in `ShelahSteprans.select_nat` gives `simultaneous`: one small set contains infinitely many blocks from each of countably many rows. Singletons and `ss_iff_generated` give `SS.tight` and `SS.mad` for infinite AD families.
- `Forcing/RandomMad`: `Random.finite_cut` → `hitTests_positive` → `simultaneous_small`. For any finite measure and countable list of positive names below a nonzero Boolean condition, one ground small set meets every name infinitely often **below that same condition**. No independence needed. `mad_below_of_ss` rules out a new infinite orthogonal set locally and `ground_mad_of_ss` supplies AD and maximality. `Cohen.preserves_ss_mad` uses the existing tight preservation. No minimality in the extension is asserted.

### Shelah–Steprāns families and open covers of ideals

`MAD/SSHurewicz` proves Definition 21's selection criteria and Proposition 22 of [Brendle–Guzmán–Hrušák–Raghavan](https://arxiv.org/pdf/2206.14936#page=9). Disjoint finite supports give columns: for each ideal member one fixed column eventually misses it. Only the first n+1 columns are needed in row n.

`MAD/IdealCovers` uses arbitrary ambient open covers of the actual Cantor subspace of ideal codes. `SetIdeal.selectCodes_iff` tests one finite selection along prescribed sets of rows. For proper ideals this gives Menger and Hurewicz equivalences; the latter also has the eventual pointwise formulation. `SS.hurewiczCodes` applies it to infinite AD families. The compactness argument adapts [Chodounský–Repovš–Zdomskyy](https://arxiv.org/pdf/1401.2283#page=3) in the ideal rather than dual filter convention. These statements do not identify a selection predicate with a forcing conclusion by definition.

### Mathias–Příkrý forcing for MAD ideals

[Chodounský–Guzmán, pp. 2–3 and before Proposition 70](https://www.matmor.unam.mx/~oguzman/MAD%20survey.pdf#page=3), [Brendle et al., before Proposition 22](https://arxiv.org/pdf/2206.14936#page=9), [Guzmán–Hrušák–Martínez-Celis, §1](https://www.matmor.unam.mx/~michael/preprints_files/GuzmanHrusakMartinez.pdf#page=1). All declarations below use `Forcing.MadMathias` and the dual filter, not arbitrary positive reservoirs.

- `MadMathias`: the finite stem and reservoir live on u. The reservoir is co-small there. `normalize` places it above the stem. Equal stems are centered, so the poset is σ-centered with ccc completion. `possible` identifies possible points below every cone.
- `MadMathiasImage`: the union of the stems is supported on u and is infinite exactly for positive u. `finite_iff` and `meets_iff` give the two truth values against each ground set s according as u ∩ s is small or positive. `destroys` supplies a concrete name destroying the given ground MAD family.
- `MadMathiasReduction`: an image under a ground f has finite intersection with s exactly when the preimage of s minus a finite exception is small on u. On ℕ, requiring preimages of finite sets to be small or finite gives `katetov_iff` or `katetovBlass_iff`. Without a fibre bound, for a MAD target A, `image_iff_local_reduction` uses precisely a reduction on a positive part of u. These last tests concern ground direct images of this name, not all names. No bounding property follows here merely from ccc.

### Preservation of unbounded families by Mathias forcing

`Forcing/MadMathiasReading`, `MadMathiasBlocks` and `MadMathiasPreservation` prove the generated-ideal form of [Chodounský–Repovš–Zdomskyy](https://arxiv.org/pdf/1401.2283#page=7), Lemma 1.3 and Theorem 1.4. For every proper generated ideal, Hurewicz of its Cantor codes is equivalent both to almost bounding of the Mathias–Prikry poset of its dual and to preservation of every ground unbounded family. The infinite index set comes after the ground bound and comparison is by zero extension on its complement. This does not assert ω^ω-bounding.

One implication reads each finite stem uniformly over all reservoirs. Conversely each sequence of positive block families gives one Boolean partition name dominating the first avoidance endpoints for every old small set. `ss_preserves_and_destroys` specializes to infinite SS AD families: the same σ-centered forcing preserves old unbounded families but destroys this MAD family.

### Canjar's criterion and the dual filters

`Forcing/MadMathiasCanjar` uses the same finite-stem reading and first-endpoint names. For any proper generated ideal the Menger property is equivalent to adding no dominating real by the Mathias forcing of its dual. If selection fails, one name dominates every old function at Boolean top. If it holds, for each name some fixed old function escapes at top. This does not equate Menger with preservation of all unbounded families.

`Forcing/MadMathiasFilter` identifies the admissible reservoirs for every proper free filter and transfers ambient open covers in both directions by bitwise complement. The original filter-subspace versions of [Chodounský–Repovš–Zdomskyy](https://arxiv.org/pdf/1401.2283), Theorems 1.1 and 1.4, thus need no AD generating-family hypothesis.

### Ground splitting in Mathias forcing

`Forcing/MadMathiasSplit` reads the infinite part of arbitrary subset names in the same Boolean completion. A single ground interval sequence works for fewer than 𝔟 names: whenever a name is infinite it meets every old infinite subunion infinitely often. Even and odd intervals give one simultaneous ground splitter. The argument uses Hurewicz, not just Menger, selections. `shelah_steprans_mathias` assembles [Chodounský–Guzmán](https://www.matmor.unam.mx/~oguzman/MAD%20survey.pdf#page=18), Proposition 70: the same σ-centered forcing is ccc, adds no unsplit or dominating real, is almost bounding and preserves all old unbounded families, yet its own generic union destroys the old MAD. No iteration claim.

### Functions, spectrum and topology

- [VanDouwen](../InfinitaryCombinatorics/MAD/VanDouwen.lean) spends one reserve function per task to construct a continuum-sized eventually different family meeting every infinite partial function infinitely often, without cardinal hypotheses. [Graphs](../InfinitaryCombinatorics/MAD/Graphs.lean) gives the subtype-domain version and the characterization by maximality of the graphs together with all vertical columns.
- [Spectrum](../InfinitaryCombinatorics/MAD/Spectrum.lean) proves minimum 𝔞, maximum 𝔠 and closure under countable suprema. Refining each member a of a MAD family A by a MAD family of size κₐ realizes max(|A|, supₐ κₐ).
- In [Ψ(A)](../InfinitaryCombinatorics/MAD/Psi.lean), a set of natural numbers has compact closure exactly when it belongs to I(A). Tightness means a single compact set meets every term of any sequence of such sets with noncompact closures infinitely often. The [classical application](../Formalizations/Classics/Psi.lean) uses the open-family criterion for pseudocompactness.

## 参考文献 · References

- [Mildenberger, Raghavan & Steprāns](https://arxiv.org/abs/1204.1810) · 𝔰 ≤ 𝔞.
- [Shelah](https://arxiv.org/abs/0904.0816) · The stronger small-splitting-number problem.
- [Raghavan](https://arxiv.org/abs/0711.4400) · Van Douwen families.
- [Topology by Example](TopologyByExample.md) · Ψ topology and the MAD ideal.
