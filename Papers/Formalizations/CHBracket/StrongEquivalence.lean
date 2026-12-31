import Formalizations.CHBracket.EmbeddingEquivalence
import Formalizations.CHBracket.EmbeddingAlternatives

/-!
# Interchanging the two presentations of the ground theory

Theories with either large cardinal axiom have the very same models
and prove the same sentences. The common ground in the two-step diagram
can be chosen to satisfy both presentations simultaneously.

Haoxuan Ye
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal Cubical Cubical.Ramsey

variable {κ : Cardinal.{0}}
open CountableModels CountableModels.SetForcing Constructible.Universe
variable {M : Structure.{1}}
open Cubical.Ramsey.Relative Cubical.Ramsey.Relative.Alternating
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open Axiomatization Axiomatization.Inside

open Embeddings

theorem embedding_iff_measure : M.Models embeddingTheory ↔ M.Models strongTheory := by
  refine ⟨measure_model,fun h => ?_⟩
  have z : M.Models ZFC := ⟨h.1,fun _ t => h.2 _ (.inr t)⟩
  exact insert_model z (embedding_of_strong z (h.2 _ (.inl rfl)))

theorem embedding_derives_iff (p : Sentence) :
    Derives embeddingTheory p ↔ Derives strongTheory p := by
  constructor
  · intro h
    apply LargeModels.complete (.inr (.zf .extensionality))
    exact fun _ m => FirstOrderSemantics.sound_l (embedding_iff_measure.mpr m) h
  intro h
  apply LargeModels.complete (.inr (.zf .extensionality))
  exact fun _ m => FirstOrderSemantics.sound_l (embedding_iff_measure.mp m) h

theorem embedding_consistent_iff : Consistent embeddingTheory ↔ Consistent strongTheory := by
  constructor
  · intro h
    obtain ⟨G,m,_⟩ := ground (.inr (.zf .extensionality)) h
    exact FirstOrderSemantics.consistent_l (embedding_iff_measure.mp m)
  intro h
  obtain ⟨G,m,_⟩ := ground (.inr (.zf .extensionality)) h
  exact FirstOrderSemantics.consistent_l (embedding_iff_measure.mpr m)

theorem common_diagram_iff : Consistent strongTheory ↔
    ∃ G : Structure.{1}, Enumerated G ∧ G.Models strongTheory ∧ G.Models embeddingTheory ∧
      Diagram G := by
  constructor
  · intro h
    obtain ⟨G,u,k,d⟩ := relative_diagram h
    exact ⟨G,u,k,embedding_iff_measure.mpr k,d⟩
  rintro ⟨_,_,m,_⟩
  exact FirstOrderSemantics.consistent_l m

end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
