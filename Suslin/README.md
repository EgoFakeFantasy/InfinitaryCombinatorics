# Suslin's hypothesis · Suslin 假设

[Suslin.lean](Suslin.lean) uses the original YesMetaZFC Project language and proof relation.
[Suslin.lean](Suslin.lean) 使用 YesMetaZFC 原有的 Project 语言和推导关系。

| Theorem · 定理 | Conclusion · 结论 |
| --- | --- |
| `ma_implies_sh` | ZFC ⊢ MA₍ℵ₁₎ → SH |
| `sh_consistent` | Con(ZFC + SH) |
| `not_derives_negSH` | ZFC ⊬ ¬SH |

## 证明

[Tree](Tree.lean) 中的闭句 `sh` 断言每棵满足 ccc 的 ω₁ 树都有穿过每一层的链。关系 R(x,y) 表示 x 延伸 y。每层非空，每个节点有高度和所有较低层的前驱。有公共延伸的节点可比，真延伸严格升高，所以同层的不同节点不相容，ccc 已蕴含每层可数。模型内部的 ω₁ 取 ω 的 Hartogs 数。

[Cone](Cone.lean) 允许终端节点。在与某层完全不相容的节点中取极大反链，给每个反链成员选一层，利用 ω₁ 的正则性取严格上界。选取该高度的节点后，其下每个条件都与每一层相容。[Branch](Branch.lean) 在模型内收集至多 ℵ₁ 个稠密集，用 MA 得到滤子，再取其在原树中的前驱闭包。

[Extension](Extension.lean) 从上游可数地模型出发，在其构造内模型中用 GCH，调用 [MA 准备力迫](https://github.com/lanxinge/YesMetaZFC/blob/7b7a99ed15fc877936e71d97396066f94c7c4fea/YesMetaZFC/SetTheory/Pmax/Prep/MAPrepRel.lean) 并构造泛型扩张。条件定理由小模型完备性返回对象推导。一致性和不可推导性由 Lean 元理论中的扩张模型及可靠性得到。

这里完成树版本的正侧。反侧仍需同一闭句的反模型。[主库的 ◇ 构造](../InfinitaryCombinatorics/Principles/DiamondSuslin.lean) 使用宿主 Lean 的树。这里也没有证明与 Suslin 线版本的等价性。

## Proof

[Tree](Tree.lean) expresses SH as a closed sentence saying that every ccc tree of height ω₁ has a chain meeting every level. R(x,y) means that x extends y. Levels are inhabited. Every node has a height and predecessors at all earlier levels. Nodes with a common extension are comparable, and proper extensions strictly increase height. Distinct nodes on a level are therefore incompatible, so ccc implies countable levels. The model computes ω₁ as the Hartogs number of its own ω.

[Cone](Cone.lean) allows terminal nodes. Take a maximal antichain among nodes incompatible with an entire level. Choose a missed level for each antichain member and take a strict bound by regularity. Below any node at the bounding level, every condition is compatible with some member of each level. [Branch](Branch.lean) collects at most ℵ₁ dense sets inside the model, applies MA and closes the filter under predecessors in the original tree.

[Extension](Extension.lean) takes the constructible inner model of an upstream countable ground, uses GCH there and constructs a generic extension for the [MA preparation](https://github.com/lanxinge/YesMetaZFC/blob/7b7a99ed15fc877936e71d97396066f94c7c4fea/YesMetaZFC/SetTheory/Pmax/Prep/MAPrepRel.lean). Small-model completeness gives the object derivation. The model constructed in Lean and soundness give consistency and non-derivability.

This proves the positive side for trees. The other side still needs a countermodel for the same sentence. The [main library's diamond construction](../InfinitaryCombinatorics/Principles/DiamondSuslin.lean) works with trees in Lean. Equivalence with the Suslin line formulation is also separate.

## Verification · 验证

Run from this directory on x86-64 Linux with elan, Git and Python 3. The script uses the pinned YesMetaZFC cache, rebuilds the local modules in a fresh directory and checks all local declarations. Set `YESMETA_ROOT` to reuse a built checkout at the pinned commit.

在本目录运行，使用 x86-64 Linux、elan、Git 和 Python 3。脚本恢复固定版本的上游缓存，在新目录中编译本地模块并审计全部本地声明。可设置 `YESMETA_ROOT` 复用同一提交的已构建仓库。

```bash
bash verify.sh
```

Lean 4.36.0 · [YesMetaZFC 7b7a99e](https://github.com/lanxinge/YesMetaZFC/tree/7b7a99ed15fc877936e71d97396066f94c7c4fea) · `propext`, `Classical.choice`, `Quot.sound`.
