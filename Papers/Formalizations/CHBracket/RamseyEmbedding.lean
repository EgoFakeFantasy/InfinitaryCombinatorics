import Formalizations.CHBracket.WorldOrdinal

/-!
# Strongly Ramsey cardinals

We use the transitive-set, elementary-embedding formulation of V. Gitman,
*Ramsey-like cardinals*, Definition 1.4 (arXiv:0801.4723). Parameters are
single subsets of the initial ordinal. In the absence of power set we
use collection and the well-order principle. The models and embeddings
are data in the metatheory.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

variable {κ : Cardinal.{0}}

/-- Every set of the model admits a bijection in the model with an ordinal. -/
def World.hasWellOrders (W : World) : Prop :=
  ∀ x ∈ W.U, ∃ α : Ordinal.{0}, α.toZFSet ∈ W.U ∧
    ∃ f : ↥α.toZFSet ≃ ↥x, ZFSet.range (fun i => ZFSet.pair i.val (f i).val) ∈ W.U

/-- An external closure requirement for every ordinal length below κ. -/
structure KModel (κ : Cardinal.{0}) where
  W : World
  wellorders : W.hasWellOrders
  size : W.U.card = κ
  base : K κ ∈ W.U
  closed : ∀ (i : Stage κ) (f : Iio i → Z), (∀ a, f a ∈ W.U) → seq i f ∈ W.U

/-- The source is a κ-model. The embedding has critical point κ and
the two transitive models have exactly the same subsets of κ. -/
structure Witness (κ : Cardinal.{0}) extends KModel κ where
  V : World
  e : Elementary W V
  fixed : ∀ i : Stage κ, e.j (idx i) = idx i
  moves : K κ ∈ e.j (K κ)
  preserves : ∀ x : Z, x ⊆ K κ → (x ∈ W.U ↔ x ∈ V.U)

namespace Witness
variable (C : Witness κ)

theorem src (i : Stage κ) : idx i ∈ C.W.U := World.down C.base (entry i)
theorem dst : K κ ∈ C.V.U := World.down (C.e.maps C.base) C.moves
theorem target (i : Stage κ) : idx i ∈ C.V.U := World.down C.dst (entry i)

theorem fixed_mem {A : Z} (a : A ∈ C.W.U) (i : Stage κ) :
    idx i ∈ C.e.j A ↔ idx i ∈ A := by
  simpa only [C.fixed] using (C.e.member (C.src i) a).symm

theorem fixed_pair {A x : Z} (a : A ∈ C.W.U) (b : x ∈ C.W.U) (i : Stage κ) :
    (idx i).pair (C.e.j x) ∈ C.e.j A ↔ (idx i).pair x ∈ A := by
  simpa only [C.fixed] using (C.e.edge (C.src i) b a).symm

end Witness

end Ramsey

/-- The subset-parameter form of strong Ramseyness. -/
def IsStronglyRamsey (κ : Cardinal.{0}) : Prop :=
  Cardinal.aleph0 < κ ∧ ∀ A : Ramsey.Z, A ⊆ Ramsey.K κ → ∃ C : Ramsey.Witness κ, A ∈ C.W.U

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
end
