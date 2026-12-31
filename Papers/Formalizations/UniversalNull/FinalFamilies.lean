import Formalizations.UniversalNull.IndexedSeparation
import Formalizations.UniversalNull.InternalScale

/-! Transfer the witnesses to one quotient model. The universal
premise is evaluated on its entire Boolean truth value. This permits
a family to be universally null only locally. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Forcing.Boolean (Name Reads)

variable {B : Type u} [CompleteBooleanAlgebra B]

variable {P T : Viewer B → Prop} {v a b : B} {I : Type u} {J : Type}
    {R : (U : Viewer B) → U.model.Domain → Prop}

theorem under_not_of_bottom (g : Visible P) (h : ∀ v, Under v P → v = ⊥) :
    Under ⊤ (fun U => ¬ P U) := by
  have e := h (valOf P) (g.under.mpr le_rfl)
  intro U _ p
  have b := (g.read U).mpr p
  rw [e] at b
  exact U.bot b

theorem haar_break (X : J → RealFamily B)
    (h : ∀ j, (X j).NullAt (WindowBound.constant B cantorHaar) ⊤)
    (k : ∀ v : B, (RealFamily.union X).NullAt (WindowBound.constant B cantorHaar) v → v = ⊥) :
    Under ⊤ (fun U => HaarBreak_d U.model (U.proj omegaPacket) (U.proj (powerName B))
      (U.proj (clopenName B)) (U.proj (windowName B ⊥)) (U.proj (rationalName B))
      (U.proj (halfName B)) (U.proj (haarName B)) (U.proj (labelsName B J))
      (U.proj (indexedName X))) := by
  apply under_and.mpr
  constructor
  · apply (under_packet (letter B : J → Name B)
      (R := fun U i => U.haarRow (U.proj (indexedName X)) i)
      (haarRow_visible _)).mpr
    intro j U e
    apply (U.haar_iff _ _).mpr
    rw [row_indexed]
    exact (haar_outer_value _ _).mpr (h j) U e
  have n := under_not_of_bottom
    (outer_visible (haarName B) (RealFamily.union X).archive)
    (fun v d => k v ((haar_outer_value _ _).mp d))
  intro U e
  refine ⟨_,U.total J (indexedName X),?_⟩
  rw [familyRows_indexed]
  exact n U e

theorem IndexedSeparation.closed (h : IndexedSeparation B J) :
    Under ⊤ (fun U => UniversalClosed_d U.model (U.proj omegaPacket)
      (U.proj (powerName B)) (U.proj (clopenName B)) (U.proj (windowName B ⊥))
      (U.proj (rationalName B)) (U.proj (ltName B)) (U.proj (sumName B))
      (U.proj (ratName B 0)) (U.proj (ratName B 1)) (U.proj (halfName B))
      (U.proj (labelsName B J))) := by
  let r (U : Viewer B) (F : U.model.Domain) := ∀ X,
    TotalSet_d U.model (U.proj (powerName B)) (U.proj (labelsName B J)) F X →
    U.allLaws X
  apply (under_names (R := fun U F => U.allRows J F → r U F)).mpr
  intro F
  apply (under_imp (T := fun U => r U (U.proj F)) (allRows_visible J F)).mpr
  intro v _ p U k X f
  rw [U.total_eq J F f]
  exact (allLaws_value _ v).mpr (h.universal _ v ((rows_value J F v).mp p)) U k

theorem IndexedSeparation.witness (h : IndexedSeparation B J) (U : Viewer B) :
    ∃ F, StrictWindow_d U.model (U.proj omegaPacket) (U.proj (powerName B))
      (U.proj (clopenName B)) (U.proj (windowName B ⊥)) (U.proj (rationalName B))
      (U.proj (ltName B)) (U.proj (sumName B)) (U.proj (ratName B 0))
      (U.proj (ratName B 1)) (U.proj (halfName B)) (U.proj (haarName B))
      (U.proj (labelsName B J)) F := by
  obtain ⟨X,g,k⟩ := h.ordinary
  exact ⟨U.proj (indexedName X),U.windows,U.scale,haar_name_valid B U U.top,
    haar_name_fair B U U.top,haar_break X g k U U.top,h.closed U U.top⟩

theorem IndexedSeparation.realize (h : IndexedSeparation B J) (U : Viewer B) :
    StrictAdditivity_d U.model := by
  exact ⟨U.proj omegaPacket,U.proj (powerName B),U.proj (clopenName B),
    U.proj (windowName B ⊥),U.proj (rationalName B),U.proj (ltName B),
    U.proj (sumName B),U.proj (ratName B 0),U.proj (ratName B 1),U.proj (halfName B),
    U.proj (haarName B),U.proj (labelsName B J),h.witness U⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
