import StrongGuessExistence
import InfinitaryCombinatorics.StrongGuessing.ReadSentences

/-! # Reading the object derivations in the graph universe

The relativized theorem quantifies over all ordinal pairs satisfying
the two cardinal tests in L. Neither ordinal is required to be a
cardinal in the ambient universe. The unrestricted conclusions are
separate applications of soundness in the full graph model.
-/

noncomputable section
namespace InfinitaryCombinatorics.Constructible
open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.StrongGuessing
open InfinitaryCombinatorics.Jensen.StrongGuessing

universe u v

open YesMetaZFC.Model.SmallGraph
namespace Universe
variable {α β θ δ : Ordinal.{u}} {κ : Cardinal.{u}}
variable {a : α.ToType → Set θ.ToType} {b : θ.ToType → Set θ.ToType}


theorem ostaszewski_in_L (ha : InfiniteCardinalInL α) (unc : omega0 < α)
    (ht : SuccessorInL α θ) : OstaszewskiInL α θ :=
  ostaszewski_statement_in_L_iff.mp
    (FirstOrderSemantics.sound_l zf Jensen.StrongGuessing.statement_in_L_derives) α θ ha unc ht

theorem ostaszewski_at_cardinal (hk : ℵ₀ < κ) :
    ∃ θ : Ordinal.{u}, θ ≤ (Order.succ κ).ord ∧ SuccessorInL κ.ord θ ∧
      OstaszewskiInL κ.ord θ := by
  obtain ⟨θ,b,h⟩ := successor_in_L κ
  exact ⟨θ,b,h,ostaszewski_in_L (.of_cardinal hk.le) (omega0_lt_ord.mpr hk) h⟩

/-- The local object theorem gives the unrestricted native theorem. -/
theorem ostaszewski_from_ZFC (hk : ℵ₀ < κ) (ch : 2 ^ κ = Order.succ κ)
    (sq : JensenSquare κ) : OstaszewskiSquare κ :=
  ostaszewski_localStatement_iff.mp
    (FirstOrderSemantics.sound_l sg_project_zfc Jensen.StrongGuessing.localStatement_derives)
    κ hk ch sq

/-- Reading the ZFL derivation in a full universe satisfying V = L. -/
theorem ostaszewski_from_ZFL (vl : V.{u}.SatisfiesSentence Axioms.vl_axiom)
    (hk : ℵ₀ < κ) : OstaszewskiSquare κ := by
  have model : V.{u}.Models ZFL := by
    refine ⟨zf.1,fun s h => ?_⟩
    cases h with
    | zf h => exact zf.2 _ h
    | constructible => exact vl
  exact ostaszewski_statement_iff.mp
    (FirstOrderSemantics.sound_l model Jensen.StrongGuessing.statement_derives) κ hk

end Universe

end InfinitaryCombinatorics.Constructible
