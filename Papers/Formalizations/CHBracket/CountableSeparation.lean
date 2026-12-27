import Formalizations.CHBracket.CommonGround
import Formalizations.CHBracket.StrongIteration

/-!
# Countable transitive models for the joint separation

Haoxuan Ye

The positive and negative theories hold at the same ordinal height.
Their common transitive ground satisfies every first-order sentence
true in the full graph universe.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal Cubical Cubical.Ramsey

variable {κ : Cardinal.{0}}
open CountableModels Constructible.Universe

theorem positive_point (U : Point ProductModel.B) : U.model.Models positive := by
  have a := U.proj naturals
  have t := U.mono U.top ProductModel.truth.symm.le
  have phi := (at_env _ a).mp ((U.sentence_iff _).mpr t)
  obtain ⟨w,k,c,P,bg,yes⟩ := (existsStrong_sat_l U.pairs U.extensional _).mp phi
  have s := setting U.pairs U.models_zfc ⟨w,k,c,P,bg⟩
  have p := (Unordered.strong_at (ZFC.models_zf_l s.zfc)).mpr
    ((at_env _ a).mpr ((strong_sat_l U.pairs U.extensional _).mpr
      ⟨w,k,c,bg.1,bg.2.1,bg.2.2.1,yes⟩))
  have q : U.model.SatisfiesSentence Unordered.question := (implication_at _ _).mpr fun _ => p
  exact insert_model (insert_model (insert_model s.native s.cont) p) q

def SameHeight : Prop :=
  ∃ G M N : TransitiveModel, G.model.Models ZFC ∧
    (∀ φ : Sentence, G.model.SatisfiesSentence φ ↔ V.{0}.SatisfiesSentence φ) ∧
    Over G M ∧ Over G N ∧ M.model.Models positive ∧ N.model.Models negative ∧
    ∀ x : 𝕍, x.IsOrdinal → (x ∈ M.V ↔ x ∈ N.V)

theorem same_height {A : Type} [CompleteBooleanAlgebra A] (it : IterationConclusion κ A) :
    SameHeight := by
  have := it.1
  obtain ⟨G,E,F,_,_,e,f⟩ := two_evaluations (top_ne_bot : (⊤ : ProductModel.B) ≠ ⊥)
    (top_ne_bot : (⊤ : A) ≠ ⊥)
  exact ⟨G.result,E.result,F.result,G.zfc,fun φ => (G.sentence φ).trans (Graph.sentence φ),
    e,f,E.part.models (positive_point E.U),F.part.models (every_point it F.U).1,e.compare f⟩

theorem transitive_from_supply {L : World → Prop} (h : Supply κ L) : SameHeight := by
  obtain ⟨M⟩ := h.sectionNine.hasHulls.witness
  let := M.botStructure
  exact same_height (iteration _ (CS.charts _) h)

theorem transitive_stronglyRamsey (h : IsStronglyRamsey κ) : SameHeight :=
  transitive_from_supply (stronglyRamsey_iff_supply.mp h)

theorem transitive_sectionNine (h : SectionNine κ) : SameHeight :=
  transitive_from_supply (sectionNine_iff_supply.mp h)

end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
