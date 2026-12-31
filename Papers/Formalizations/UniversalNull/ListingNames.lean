import Formalizations.UniversalNull.NoListing
import Formalizations.UniversalNull.LabelRows
import Formalizations.UniversalNull.CardinalConclusion

/-! A putative injection in the Boolean quotient gives a matrix on
the ground labels. Bounded quantification takes care of all mixed
names for the labels. -/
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

variable {B : Type u} [CompleteBooleanAlgebra B] {J K : Type}

abbrev Viewer.modelPair (U : Viewer B) :=
  kpair_interpretation_l U.model U.extensional
    (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l U.models_zfc)))

def Viewer.listsAll (U : Viewer B) (J K : Type) (F : U.model.Domain) :=
  (∀ k, U.model.mem k (U.proj (labelsName B K)) →
    ∃ j, U.model.mem j (U.proj (labelsName B J)) ∧ EdgeRel_d U.model F k j) ∧
  ∀ j, U.model.mem j (U.proj (labelsName B J)) → ∀ k, U.model.mem k (U.proj (labelsName B K)) →
    ∀ l, U.model.mem l (U.proj (labelsName B K)) →
      EdgeRel_d U.model F k j → EdgeRel_d U.model F l j → k = l

theorem NoListing.internal (h : NoListing B J K) (U : Viewer B) :
    ¬ U.model.CardinalLessOrEqual U.modelPair (U.proj (labelsName B K)) (U.proj (labelsName B J)) := by
  rintro ⟨f,p⟩
  obtain ⟨F,rfl⟩ := U.onto f
  let P (V : Viewer B) := V.listsAll J K (V.proj F)
  have a : P U := by
    constructor
    · intro k m
      obtain ⟨j,g,t⟩ := p.1.2.2 k m
      exact ⟨j,g,(edge_entry _ _ _).mpr t⟩
    intro j _ k _ l _ b c
    exact p.2 k l j ((edge_entry _ _ _).mp b) ((edge_entry _ _ _).mp c)
  have visible : Visible P := by unfold P Viewer.listsAll; visible_names
  apply under_not_of_bottom visible _ U U.top a
  intro b d
  let A (j : J) (k : K) := edgeValue F (letter B k) (letter B j)
  apply h A b
  · intro k
    apply (under_iff (packet_ex (letter B : J → Name B)
      (R := fun V j => EdgeRel_d V.model (V.proj F) (V.proj (letter B k)) j)
      (p := fun j => edgeValue F (letter B k) j) (fun _ => edge_read _ _ _))).mp
    exact fun V e => (d V e).1 _ (packet_in V (letter B) k)
  intro j k l ne
  apply bot_unique
  apply Boolean.le_of_points
  intro V m
  rw [V.inf,V.inf] at m
  have eq := (d V m.1.1).2 _ (packet_in V (letter B) j) _ (packet_in V (letter B) k)
    _ (packet_in V (letter B) l) ((edge_read _ _ _ V).mp m.1.2) ((edge_read _ _ _ V).mp m.2)
  exact False.elim (ne (letter_inj V eq))

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
