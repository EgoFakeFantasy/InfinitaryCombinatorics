# Suslin's hypothesis · Suslin 假设

[Independence.lean](Independence.lean) proves both directions of independence for one sentence in the original YesMetaZFC Project proof system. The import entry point is [Suslin.lean](Suslin.lean).

[Independence.lean](Independence.lean) 在 YesMetaZFC 原有的 Project 推导核中证明同一闭句的双向独立性。统一入口为 [Suslin.lean](Suslin.lean)。

| Declaration · 声明 | Conclusion · 结论 |
| --- | --- |
| `ma_implies_sh` | ZFC ⊢ MA₍ℵ₁₎ → SH |
| `diamond_implies_negSH` | ZFC ⊢ ◇ω₁ → ¬SH |
| `constructible_negSH` | ZF + V=L ⊢ ¬SH |
| `opposite_models` | From any countable ZF ground, L satisfies ¬SH and a generic extension of L satisfies SH. 从任意可数 ZF 地模型得到满足 ¬SH 的 L 及满足 SH 的泛型扩张。 |
| `sh_consistency` | Con(ZFC + SH) ∧ Con(ZFC + ¬SH) |
| `sh_independent` | (ZFC ⊬ SH) ∧ (ZFC ⊬ ¬SH) |

## 证明

[Tree](Tree.lean) 中的闭句 `sh` 断言每棵满足 ccc 的 ω₁ 树都有穿过每一层的链。`negSH` 直接否定该公式。R(x,y) 表示 x 延伸 y。每层非空，每个节点有高度和所有较低层的前驱。有公共延伸的节点可比，真延伸严格升高，所以同层不同节点不相容，ccc 已蕴含每层可数。ω₁ 是模型内部 ω 的 Hartogs 数。

**正侧。** [Cone](Cone.lean) 在与某层完全不相容的节点中取极大反链，给每个反链成员选一层，再用 ω₁ 的正则性取严格上界。选取该高度的节点后，其下每个条件都与每一层相容，原树允许有终端节点。[Branch](Branch.lean) 在模型内收集至多 ℵ₁ 个稠密集，用 MA 得到滤子并取前驱闭包。[Extension](Extension.lean) 在 L 中用 GCH，调用 [MA 准备力迫](https://github.com/lanxinge/YesMetaZFC/blob/7b7a99ed15fc877936e71d97396066f94c7c4fea/YesMetaZFC/SetTheory/Pmax/Prep/MAPrepRel.lean) 构造泛型扩张。

**反侧。** [Diamond](Diamond.lean) 将[已有钻石证明](../../Jensen/Jensen.lean)适配到当前依赖的闭公式接口。[Levels](Levels.lean) 用 ω₁ × ω 为节点集，递归选择每层的前驱记录。[Sequences](Sequences.lean) 和 [Rows](Rows.lean) 在模型内用依赖选择构造穿过所有旧层的链。每个旧节点有两个不同的延伸。[Construction](Construction.lean) 用内部序数归纳验证每一步均满足选层要求。[Sealing](Sealing.lean) 给稠密集中的延伸见证的高度与编码同时取界。在界函数的闭点，钻石猜中的初段仍然稠密。[Countermodel](Countermodel.lean) 用这一性质将每条反链限制在可数初段，并用避开假定共尾枝的稠密集排除共尾枝。

两条条件蕴涵经小模型完备性进入对象推导。两侧模型由上游 `countable_ground_l` 实例化，Lean 元理论中由可靠性得到一致性和不可推导性。本页的 SH 采用树表述。

## Proof

[Tree](Tree.lean) defines `sh` as the closed sentence saying every ccc tree of height ω₁ has a chain meeting every level. The sentence `negSH` is its literal negation. R(x,y) means that x extends y. Levels are inhabited. Every node has a height and predecessors at all earlier levels. Nodes with a common extension are comparable, and proper extensions strictly increase height. Distinct nodes on a level are incompatible, so ccc implies countable levels. Each model computes ω₁ as the Hartogs number of its own ω.

**Positive side.** [Cone](Cone.lean) allows terminal nodes. A maximal antichain of nodes incompatible with an entire level yields a countable set of missed levels. Below a node at a strict bound on those levels, each condition is compatible with some member of every level. [Branch](Branch.lean) collects at most ℵ₁ dense sets inside the model, applies MA and closes the filter under predecessors. [Extension](Extension.lean) uses GCH in L and the upstream MA preparation.

**Negative side.** [Diamond](Diamond.lean) adapts the [Jensen proof](../../Jensen/Jensen.lean) to the pinned closed-formula interface. [Levels](Levels.lean) chooses predecessor records recursively on ω₁ × ω. [Sequences](Sequences.lean) and [Rows](Rows.lean) use internal dependent choice to meet all earlier levels and give every old node distinct extensions. [Construction](Construction.lean) verifies the recursion by internal ordinal induction. [Sealing](Sealing.lean) bounds both heights and codes of witnesses to density. At a closure point, a correct guess is still dense in the initial tree. [Countermodel](Countermodel.lean) bounds each antichain by a countable initial segment and excludes a cofinal branch using a dense set avoiding it.

Small-model completeness gives both object implications. Instantiating the models via `countable_ground_l` and applying soundness gives consistency and non-derivability in Lean's metatheory. SH here is the tree formulation.

## Verification · 验证

Run from this directory on x86-64 Linux with elan, Git and Python 3. The script restores the pinned cache, rebuilds all local modules and checks their axiom dependencies. Set `YESMETA_ROOT` to reuse a built checkout at the pinned commit.

在本目录运行，使用 x86-64 Linux、elan、Git 和 Python 3。脚本恢复固定版本的上游缓存，在新目录中编译本地模块并审计全部本地声明。可设置 `YESMETA_ROOT` 复用同一提交的已构建仓库。

```bash
bash verify.sh
```

Lean 4.36.0 · [YesMetaZFC 7b7a99e](https://github.com/lanxinge/YesMetaZFC/tree/7b7a99ed15fc877936e71d97396066f94c7c4fea) · `propext`, `Classical.choice`, `Quot.sound`.

[Sequences](Sequences.lean) adapts [Closed/Basic](https://github.com/lanxinge/YesMetaZFC/blob/7b7a99ed15fc877936e71d97396066f94c7c4fea/YesMetaZFC/Model/Forcing/Closed/Basic.lean) by retaining the descending chain before the closure step. 该模块改写了上游可数闭性证明，提取取下界之前的递降链。Copyright 2026 lanxinge and the YesMetaZFC contributors. [Apache 2.0](LICENSE-YesMetaZFC) · [NOTICE](NOTICE-YesMetaZFC).
