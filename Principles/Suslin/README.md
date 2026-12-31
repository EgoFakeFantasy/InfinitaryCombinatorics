# Suslin's hypothesis · Suslin 假设

[Independence](Independence.lean) proves independence of the tree sentence. [Equivalence](Equivalence.lean) proves its equivalence to the line sentence in the YesMetaZFC Project proof system and transfers both models. The import entry point is [Suslin.lean](Suslin.lean).

[Independence](Independence.lean) 证明树版本的独立性。[Equivalence](Equivalence.lean) 在 YesMetaZFC 原有的 Project 推导核中证明树与线两个闭句等价，并将正反模型转到线版本。统一入口为 [Suslin.lean](Suslin.lean)。

| Declaration · 声明 | Conclusion · 结论 |
| --- | --- |
| `ma_implies_sh` | ZFC ⊢ MA₍ℵ₁₎ → SH |
| `diamond_implies_negSH` | ZFC ⊢ ◇ω₁ → ¬SH |
| `constructible_negSH` | ZF + V=L ⊢ ¬SH |
| `opposite_models` | From any countable ZF ground, L satisfies ¬SH and a generic extension of L satisfies SH. 从任意可数 ZF 地模型得到满足 ¬SH 的 L 及满足 SH 的泛型扩张。 |
| `sh_consistency` | Con(ZFC + SH) ∧ Con(ZFC + ¬SH) |
| `sh_independent` | (ZFC ⊬ SH) ∧ (ZFC ⊬ ¬SH) |
| `interval_equivalence` | ZFC ⊢ ccc by interiors ↔ ccc by open intervals · 两种区间链条件等价 |
| `tree_iff_line` | ZFC ⊢ SH ↔ SHₗᵢₙₑ |
| `opposite_line_models` | The same extension and L satisfy SHₗᵢₙₑ and ¬SHₗᵢₙₑ respectively. 同一泛型扩张和 L 分别满足线版本及其否定。 |
| `line_consistency` | Con(ZFC + SHₗᵢₙₑ) ∧ Con(ZFC + ¬SHₗᵢₙₑ) |
| `line_independent` | (ZFC ⊬ SHₗᵢₙₑ) ∧ (ZFC ⊬ ¬SHₗᵢₙₑ) |

## 证明

[Tree](Tree.lean) 中的闭句 `sh` 断言每棵满足 ccc 的 ω₁ 树都有穿过每一层的链。`negSH` 直接否定该公式。R(x,y) 表示 x 延伸 y。每层非空，每个节点有高度和所有较低层的前驱。有公共延伸的节点可比，真延伸严格升高，所以同层不同节点不相容，ccc 已蕴含每层可数。ω₁ 是模型内部 ω 的 Hartogs 数。

**正侧。** [Cone](Cone.lean) 在与某层完全不相容的节点中取极大反链，给每个反链成员选一层，再用 ω₁ 的正则性取严格上界。选取该高度的节点后，其下每个条件都与每一层相容，原树允许有终端节点。[Branch](Branch.lean) 在模型内收集至多 ℵ₁ 个稠密集，用 MA 得到滤子并取前驱闭包。[Extension](Extension.lean) 在 L 中用 GCH，调用 [MA 准备力迫](https://github.com/lanxinge/YesMetaZFC/blob/7c3c00a3e12d30cc6026a53c7613f764ed708cc8/YesMetaZFC/SetTheory/Pmax/Prep/MAPrepRel.lean) 构造泛型扩张。

**反侧。** [Diamond](Diamond.lean) 直接导入同仓的 [Jensen 钻石证明](../../Jensen/Jensen.lean)，与构造宇宙子工程共用闭句、模型语义和推导。[Levels](Levels.lean) 用 ω₁ × ω 为节点集，递归选择每层的前驱记录。[Sequences](Sequences.lean) 和 [Rows](Rows.lean) 在模型内用依赖选择构造穿过所有旧层的链。每个旧节点有两个不同的延伸。[Construction](Construction.lean) 用内部序数归纳验证每一步均满足选层要求。[Sealing](Sealing.lean) 给稠密集中的延伸见证的高度与编码同时取界。在界函数的闭点，钻石猜中的初段仍然稠密。[Countermodel](Countermodel.lean) 用这一性质将每条反链限制在可数初段，并用避开假定共尾枝的稠密集排除共尾枝。

两条条件蕴涵经小模型完备性进入对象推导。两侧模型由上游 `countable_ground_l` 实例化，Lean 元理论中由可靠性得到一致性和不可推导性。表中的 SH 采用树表述。

### 线与树的等价性

[Line](Line.lean) 的 `lineSH` 断言每个非空、稠密、无端点、Dedekind 完备且满足 ccc 的线序都有可数序稠密子集。完备性量化所有内部非空有上界的子集。[Intervals](Intervals.lean) 在模型内为每个有内点的集合选择一对端点，证明 ccc 等价于每族两两不交的非空开区间至多可数。

**从不可分线序构造树。** [Gaps](Gaps.lean) 把相对于所有旧标记处于同一侧的点归为一类。[Marks](Marks.lean) 在各类的内部各选一个代表。[GapTree](GapTree.lean) 用 ccc 和可数并的可数性证明旧标记可数，不可分性保证下一层非空。[GapOrder](GapOrder.lean) 按空隙的细化定义树序，反链给出不交空隙。[LineToTree](LineToTree.lean) 证明共尾枝在每一层都丢掉一段开区间，违反 ccc。

**从无共尾枝的 ccc 树构造线。** 在剪枝得到的锥内，若某节点下没有不相容的两个延伸，所有延伸的前驱会给出共尾枝。[MaxChain](MaxChain.lean) 在模型内递归构造[正则开集](RegularOpen.lean)的极大包含链。[Cuts](Cuts.lean) 取并后正则化得到上确界，取交得到下确界。[ChainLine](ChainLine.lean) 去掉首尾得到完备稠密线序。[LineCCC](LineCCC.lean) 把不交区间族映入树的一条反链。[Decisions](Decisions.lean) 给决定每个割的极大反链取高度界，再对可数多个界取共同上界。[Nonseparable](Nonseparable.lean) 在该高度以上用同一个条件将这族割分成两组，两组之间的开区间见证它不稠密。[TreeToLine](TreeToLine.lean) 合并这些步骤。

## Proof

[Tree](Tree.lean) defines `sh` as the closed sentence saying every ccc tree of height ω₁ has a chain meeting every level. The sentence `negSH` is its literal negation. R(x,y) means that x extends y. Levels are inhabited. Every node has a height and predecessors at all earlier levels. Nodes with a common extension are comparable, and proper extensions strictly increase height. Distinct nodes on a level are incompatible, so ccc implies countable levels. Each model computes ω₁ as the Hartogs number of its own ω.

**Positive side.** [Cone](Cone.lean) allows terminal nodes. A maximal antichain of nodes incompatible with an entire level yields a countable set of missed levels. Below a node at a strict bound on those levels, each condition is compatible with some member of every level. [Branch](Branch.lean) collects at most ℵ₁ dense sets inside the model, applies MA and closes the filter under predecessors. [Extension](Extension.lean) uses GCH in L and the upstream MA preparation.

**Negative side.** [Diamond](Diamond.lean) imports the [Jensen proof](../../Jensen/Jensen.lean) from the local Lake package. Both projects use the same sentence, model semantics and derivations. [Levels](Levels.lean) chooses predecessor records recursively on ω₁ × ω. [Sequences](Sequences.lean) and [Rows](Rows.lean) use internal dependent choice to meet all earlier levels and give every old node distinct extensions. [Construction](Construction.lean) verifies the recursion by internal ordinal induction. [Sealing](Sealing.lean) bounds both heights and codes of witnesses to density. At a closure point, a correct guess is still dense in the initial tree. [Countermodel](Countermodel.lean) bounds each antichain by a countable initial segment and excludes a cofinal branch using a dense set avoiding it.

Small-model completeness gives both object implications. Instantiating the models via `countable_ground_l` and applying soundness gives consistency and non-derivability in Lean's metatheory. SH in the table denotes the tree formulation.

### Lines and trees

[Line](Line.lean) defines `lineSH` for nonempty dense linear orders without endpoints satisfying Dedekind completeness and ccc. Every nonempty bounded-above subset in the model must have a supremum. The conclusion asks for a countable subset meeting every open interval. [Intervals](Intervals.lean) proves equivalence of the interior and open-interval versions of ccc by choosing pairs of endpoints in the model.

**From a nonseparable order to a tree.** [Gaps](Gaps.lean) groups points by their position relative to every earlier mark. [Marks](Marks.lean) chooses one representative from each nonempty class interior. In [GapTree](GapTree.lean), ccc and countable unions bound the old marks, so nonseparability keeps the next level inhabited. [GapOrder](GapOrder.lean) orders marks by refinement of gaps. An antichain gives disjoint gaps. In [LineToTree](LineToTree.lean) a cofinal branch discards an open interval at each level, contradicting ccc.

**From a branchless ccc tree to a line.** Work in the cone meeting all levels. If no two extensions of a node were incompatible, their ancestors would form a cofinal branch. [MaxChain](MaxChain.lean) constructs a maximal inclusion chain of [regular open sets](RegularOpen.lean) by internal recursion. [Cuts](Cuts.lean) computes joins by regularizing unions and meets by intersection. [ChainLine](ChainLine.lean) removes the endpoints. [LineCCC](LineCCC.lean) maps disjoint intervals injectively into an antichain. [Decisions](Decisions.lean) bounds the heights of a maximal deciding antichain for each cut, then bounds countably many such heights simultaneously. A condition above the bound divides the cuts into two groups. [Nonseparable](Nonseparable.lean) finds an open interval between them. [TreeToLine](TreeToLine.lean) assembles the construction.

## Verification · 验证

Run from this directory on x86-64 Linux with elan, Git and Python 3. The script restores the pinned cache, rebuilds all local modules and checks their axiom dependencies. Set `YESMETA_ROOT` to reuse a built checkout at the pinned commit.

在本目录运行，使用 x86-64 Linux、elan、Git 和 Python 3。脚本恢复固定版本的上游缓存，在新目录中编译本地模块并审计全部本地声明。可设置 `YESMETA_ROOT` 复用同一提交的已构建仓库。

```bash
bash verify.sh
```

Lean 4.37.1 · [YesMetaZFC 7c3c00a3](https://github.com/lanxinge/YesMetaZFC/tree/7c3c00a3e12d30cc6026a53c7613f764ed708cc8) · `propext`, `Classical.choice`, `Quot.sound`.

[Sequences](Sequences.lean) adapts [Closed/Basic](https://github.com/lanxinge/YesMetaZFC/blob/cce4b9748698ad67a1250d1e823a7f2bcf89574d/YesMetaZFC/Model/Forcing/Closed/Basic.lean) by retaining the descending chain before the closure step. 该模块改写了上游可数闭性证明，提取取下界之前的递降链。[MaxChain](MaxChain.lean) adapts the internal recursion in [AntichainChoice](https://github.com/lanxinge/YesMetaZFC/blob/cce4b9748698ad67a1250d1e823a7f2bcf89574d/YesMetaZFC/Model/Forcing/Stage/AntichainChoice.lean) to inclusion chains. 极大链构造沿用上游内部递归，将筛选条件改为包含可比性。Copyright 2026 lanxinge and the YesMetaZFC contributors. [Apache 2.0](LICENSE-YesMetaZFC) · [NOTICE](NOTICE-YesMetaZFC).
