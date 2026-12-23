import Formalizations.UniversalNull.CoverCoding
import Formalizations.UniversalNull.LabelRows

/-! The relation supplied by an arbitrary name for a family cannot
have both null rows and total union. The indexed test therefore
excludes every internal cover by this many sets. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Forcing.Boolean (Name Reads)


open TopologicalSpace Cardinal SetIdeal Invariants

open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal

open YesMetaZFC.Model.Forcing

variable {B : Type u} [CompleteBooleanAlgebra B] {K : Type}

def Viewer.everywhere (U : Viewer B) (K : Type) (F : U.model.Domain) :=
  ∀ x, U.model.mem x (U.proj (powerName B)) → ∃ i,
    U.model.mem i (U.proj (labelsName B K)) ∧ EdgeRel_d U.model F i x

theorem ExcludesCover.internal (h : ExcludesCover B K) (U : Viewer B) (F : U.model.Domain)
    (r : U.allRows K F) : ¬ U.everywhere K F := by
  obtain ⟨F,rfl⟩ := U.onto F
  intro y
  let P (V : Viewer B) := V.allRows K (V.proj F) ∧ V.everywhere K (V.proj F)
  have a : Visible P := by
    apply Visible.conj (allRows_visible _ _)
    unfold Viewer.everywhere
    visible_names
  apply under_not_of_bottom a _ U U.top ⟨r,y⟩
  intro b d
  apply h _ b ((rows_value K F b).mp (fun V e => (d V e).1))
  intro x
  apply Boolean.le_of_points
  intro V e
  apply ((RealFamily.union (familyRows K F)).archive_point V x).mp
  exact (union_point _ _ _ _).mpr ((d V e).2 _ ((Viewer.powerName_power V _).mpr (Viewer.bitSet_sub V x)))

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
