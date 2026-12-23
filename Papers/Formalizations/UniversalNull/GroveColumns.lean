import Formalizations.UniversalNull.RightCarry
import Formalizations.UniversalNull.FullFixedProduct
import Formalizations.UniversalNull.TupleAmalgam

/-! The pinned forest is the actual relative product. The fixed
factor, inclusions of new positions and the sampler are all on the
same chosen columns. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open Relative
variable {R T : Type u} [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra T]
    (f : CompleteLatticeHom R T)
variable (hi : Function.Injective f)


abbrev pinnedGrove (I : Type) [Fintype I] := ProductBA (Grove.base f) (tupleBase f I)

def groveCol (I : Type) [Fintype I] :=
  Classical.choice (columns _ _ (Grove.base_inj f hi) (tupleBase_inj f hi I))

def groveAct (I : Type) [Fintype I] :=
  carriedAction (groveCol f hi I) (Grove.motion f).act (Grove.fixed f)

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

def grovePos (d : I ↪ J) :=
  carryR (groveCol f hi I) (groveCol f hi J) (tupleMap f d) (tupleMap_inj f hi d)
    (tupleMap_base f d)

theorem grovePos_left (d : I ↪ J) (x : GroveBA f) :
    grovePos f hi d ((groveCol f hi I).left x) = (groveCol f hi J).left x :=
  carryR_left _ _ _ _ _ _

theorem grovePos_right (d : I ↪ J) (x : TupleBA f I) :
    grovePos f hi d ((groveCol f hi I).right x) = (groveCol f hi J).right (tupleMap f d x) :=
  carryR_right _ _ _ _ _ _

theorem grovePos_self (v : pinnedGrove f I) :
    grovePos f hi (Function.Embedding.refl I) v = v := by
  have e : grovePos f hi (Function.Embedding.refl I) = CompleteLatticeHom.id _ := by
    apply rectangle_ext (groveCol f hi I)
    · intro x; rw [grovePos_left]; rfl
    intro t; rw [grovePos_right,tupleMap_self]; rfl
  exact DFunLike.congr_fun e v

theorem grovePos_comp (d : I ↪ J) (e : J ↪ K) :
    grovePos f hi (d.trans e) = (grovePos f hi e).comp (grovePos f hi d) := by
  apply rectangle_ext (groveCol f hi I)
  · intro x; simp only [CompleteLatticeHom.comp_apply,grovePos_left]
  intro t; simp only [CompleteLatticeHom.comp_apply,grovePos_right,tupleMap_comp]

theorem grovePos_fix (x : pinnedGrove f I) :
    x ∈ range (groveCol f hi I).right ↔ ∀ g, (groveAct f hi I).act.map g x = x :=
  ProductAction.full_fixed _ (groveAct f hi I) (Grove.base_inj f hi) (Grove.fixed_iff f) x

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
