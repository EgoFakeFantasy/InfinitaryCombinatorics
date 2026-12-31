import Formalizations.CHBracket.EmbeddingMeasure
import Formalizations.CHBracket.StrongDiagram

/-!
# Relative consistency from the elementary embedding axiom

The source theory uses the full internal elementary map predicate.
Its consistency alone suffices for both forcing extensions.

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

abbrev embeddingTheory := add hasEmbedding ZFC

theorem measure_model (h : M.Models embeddingTheory) : M.Models strongTheory := by
  have z : M.Models ZFC := ⟨h.1,fun _ t => h.2 _ (.inr t)⟩
  exact insert_model z (strong_of_embedding z (h.2 _ (.inl rfl)))

theorem embedding_alternatives : Derives embeddingTheory alternatives := by
  apply LargeModels.complete (.inr (.zf .extensionality))
  exact fun _ n => FirstOrderSemantics.sound_l (measure_model n) strong_alternatives

theorem embedding_in_zfc : Derives ZFC (implies hasEmbedding alternatives) := by
  apply LargeModels.complete (.zf .extensionality)
  exact fun _ z => (implication_at _ _).mpr fun h =>
    FirstOrderSemantics.sound_l (insert_model z h) embedding_alternatives

theorem embedding_counter : Derives embeddingTheory (forceable counterGoal) := by
  apply LargeModels.complete (.inr (.zf .extensionality))
  exact fun _ n => FirstOrderSemantics.sound_l (measure_model n) strong_counter

theorem embedding_relative (h : Consistent embeddingTheory) :
    Consistent strongTheory ∧ Fork embeddingTheory ∧ Separation ∧
      ∃ G : Structure.{1}, Enumerated G ∧ G.Models embeddingTheory ∧ Diagram G := by
  obtain ⟨G,k,u⟩ := ground (.inr (.zf .extensionality)) h
  have a := FirstOrderSemantics.consistent_l
    (insert_model k (FirstOrderSemantics.sound_l k embedding_alternatives))
  obtain ⟨f,t⟩ := fork (fun _ p => .inr p) (T := embeddingTheory) a
  exact ⟨FirstOrderSemantics.consistent_l (measure_model k),f,t,G,u,k,diagram (measure_model k) u⟩

end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
