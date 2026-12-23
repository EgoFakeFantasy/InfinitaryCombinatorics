import Formalizations.UniversalNull.ReadFibers

/-! The index may have any cardinality in the quotient. Its sole
role is to witness an upper bound on ordinary additivity and a
strict lower bound on universal additivity, simultaneously. -/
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

structure IndexedSeparation (B : Type u) [CompleteBooleanAlgebra B] (J : Type*) : Prop where
  proper : (⊤ : B) ≠ ⊥
  ordinary : ∃ X : J → RealFamily B,
    (∀ j, (X j).NullAt (WindowBound.constant B cantorHaar) ⊤) ∧
    ∀ v : B, (RealFamily.union X).NullAt (WindowBound.constant B cantorHaar) v → v = ⊥
  universal : ∀ (Y : J → RealFamily B) (v : B), (∀ j, (Y j).CutNull v) →
    (RealFamily.union Y).CutNull v

theorem RealFamily.union_comp {K L : Type*} (f : K → L) (h : Function.Surjective f)
    (X : L → RealFamily B) : RealFamily.union (X ∘ f) = RealFamily.union X := by
  apply RealFamily.extensional
  intro x
  exact h.iSup_comp (fun j => (X j).val x)

theorem IndexedSeparation.reindex {K L : Type*} (h : IndexedSeparation B K)
    (f : L ≃ K) : IndexedSeparation B L := by
  obtain ⟨X,n,o⟩ := h.ordinary
  refine ⟨h.proper,⟨X ∘ f,fun _ => n _,?_⟩,?_⟩
  · rw [RealFamily.union_comp _ f.surjective]
    exact o
  intro Y v g
  have t := h.universal (Y ∘ f.symm) v (fun _ => g _)
  rwa [RealFamily.union_comp _ f.symm.surjective] at t

theorem final_indexed : IndexedSeparation FinalAlgebra.{u} (Set ℕ) := by
  have a : IndexedSeparation FinalAlgebra.{u} Label.{u+1} :=
    ⟨boolean_separation.proper,boolean_separation.ordinary,final_cut_union⟩
  exact a.reindex Equiv.ulift.symm

def Viewer.allRows (U : Viewer B) (J : Type) (F : U.model.Domain) :=
  ∀ i, U.model.mem i (U.proj (labelsName B J)) → U.rowTest F i

theorem allRows_visible (J : Type) (F : Name B) :
    Visible (fun U => U.allRows J (U.proj F)) := by
  unfold Viewer.allRows
  apply Visible.all
  intro i
  exact (Visible.rel i _).imp (test_visible F i)

theorem rows_value (J : Type) (F : Name B) (v : B) :
    Under v (fun U => U.allRows J (U.proj F)) ↔
      ∀ j, (familyRows J F j).CutNull v := by
  unfold Viewer.allRows labelsName
  rw [under_packet (letter B : J → Name B) (R := fun U i => U.rowTest (U.proj F) i)
    (test_visible F)]
  exact forall_congr' fun j => (under_congr (fun U => U.test_iff F (letter B j))).trans
    (allLaws_value _ _)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
