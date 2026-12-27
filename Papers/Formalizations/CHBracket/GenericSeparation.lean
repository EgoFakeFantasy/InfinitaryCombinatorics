import Formalizations.CHBracket.GenericValuation
import Formalizations.CHBracket.CountableSeparation

/-!
# Both sides as generic extensions of a common transitive model

Haoxuan Ye

The choices of points can be made below arbitrary nonzero conditions.
The two forcing orders belong to the same countable transitive ground.
The ordinal height is shared by all three models.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal Cubical Cubical.Ramsey

variable {κ : Cardinal.{0}}
open CountableModels CountableModels.SetForcing Constructible.Universe

/-- The ground may be required to satisfy any additional theory true
in the ambient universe. -/
def Extensions (T : YesMetaZFC.SetTheory.Theory) : Prop :=
  ∃ G M N : TransitiveModel, G.model.Models ZFC ∧ G.model.Models T ∧
    Extends G M ∧ Extends G N ∧ Over G M ∧ Over G N ∧
    M.model.Models positive ∧ N.model.Models negative ∧
    ∀ x : 𝕍, x.IsOrdinal → (x ∈ M.V ↔ x ∈ N.V)

variable {A : Type} [CompleteBooleanAlgebra A]

theorem generic_models (it : IterationConclusion κ A)
    {p : ProductModel.B} {q : A} (hp : p ≠ ⊥) (hq : q ≠ ⊥) :
    ∃ (G : Ground) (E : Evaluation G ProductModel.B) (F : Evaluation G A),
      E.U.holds p ∧ F.U.holds q ∧ Linked E ∧ Linked F ∧
      E.result.model.Models positive ∧ F.result.model.Models negative := by
  let W := 𝕍 ⊕ Name ProductModel.B ⊕ Name A
  let i : 𝕍 ↪ W := .inl
  let e : Name ProductModel.B ↪ W := Function.Embedding.inl.trans .inr
  let f : Name A ↪ W := Function.Embedding.inr.trans .inr
  obtain ⟨s,⟨G,t⟩,a,b⟩ := ((grounds i).and
    ((linked i e _ hp).and (linked i f _ hq))).exists
  obtain ⟨E,u,c⟩ := a G t
  obtain ⟨F,v,d⟩ := b G t
  exact ⟨G,E,F,u,v,c,d,E.part.models (positive_point _),F.part.models (every_point it _).1⟩

theorem extensions {T : YesMetaZFC.SetTheory.Theory} (t : V.{0}.Models T)
    (it : IterationConclusion κ A) : Extensions T := by
  have := it.1
  obtain ⟨G,E,F,_,_,c,d,y,n⟩ := generic_models it (top_ne_bot : (⊤ : ProductModel.B) ≠ ⊥)
    (top_ne_bot : (⊤ : A) ≠ ⊥)
  have base : sets.Models T := ⟨sets_ext,fun s h => (Graph.sentence s).mpr (t.2 s h)⟩
  exact ⟨G.result,E.result,F.result,G.zfc,G.part.models base,c.extends_ground,d.extends_ground,
    E.over,F.over,y,n,E.over.compare F.over⟩

theorem extensions_of_supply {L : World → Prop} (h : Supply κ L)
    {T : YesMetaZFC.SetTheory.Theory} (t : V.{0}.Models T) : Extensions T := by
  obtain ⟨M⟩ := h.sectionNine.hasHulls.witness
  let := M.botStructure
  exact extensions t (iteration _ (CS.charts _) h)

theorem generic_stronglyRamsey (h : IsStronglyRamsey κ) : Extensions ZFC :=
  extensions_of_supply (stronglyRamsey_iff_supply.mp h) YesMetaZFC.Model.SmallGraph.sg_project_zfc

theorem generic_sectionNine (h : SectionNine κ) : Extensions ZFC :=
  extensions_of_supply (sectionNine_iff_supply.mp h) YesMetaZFC.Model.SmallGraph.sg_project_zfc

end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
