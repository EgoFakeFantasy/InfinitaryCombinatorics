import Formalizations.CHBracket.SentenceModels
import YesMetaZFC.Model.FirstOrder.Elementary
import YesMetaZFC.Model.SetTheory.ProjectCompleteness

/-!
# Applying completeness with set-theoretic models in Type 1

Lift a small model by an isomorphism of its pure membership structure.
This allows the universe of the semantic checks to agree with the
universe used for the Boolean models. The resulting derivations remain
derivations in the original first-order calculus.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

open FirstOrderSemantics
namespace LargeModels

def up (M : Structure.{0}) : Structure.{1} where
  Domain := ULift.{1} M.Domain
  nonempty := ⟨⟨M.nonempty.some⟩⟩
  mem x y := M.mem x.down y.down

theorem ext {M : Structure.{0}} (h : Extensional M) : Extensional (up M) := by
  refine ⟨?_⟩
  rintro ⟨x⟩ ⟨y⟩ e
  exact congrArg ULift.up (h.eq_of_same_members x y (fun z => e ⟨z⟩))

def emb (M : Structure.{0}) : Logic.FirstOrder.Str_emb (model_l M) (model_l (up M)) where
  map _ x := ULift.up x
  map_injective _ := fun _ _ e => congrArg ULift.down e
  function_eq f := nomatch f
  relation_iff := by
    intro r ts
    cases r
    cases ts with
    | cons x t =>
      cases t with
      | cons y t => cases t; rfl

theorem transfer {M : Structure.{0}} (h : Extensional M) (s : Sentence) :
    M.SatisfiesSentence s ↔ (up M).SatisfiesSentence s := by
  refine (sentence_correct (ℳ := model_l M) h s).symm.trans (Iff.trans ?_
    (sentence_correct (ℳ := model_l (up M)) (ext h) s))
  have onto : ∀ a, Function.Surjective ((emb M).map a) := by
    rintro _ ⟨x⟩
    exact ⟨x,rfl⟩
  simpa only [Logic.FirstOrder.Formula.TrueIn,Logic.FirstOrder.Env.map_empty] using
    (emb M).formula_iff onto (fo_sentence s) Logic.FirstOrder.Env.empty

theorem complete {T : YesMetaZFC.SetTheory.Theory} {s : Sentence}
    (ex : T Axioms.extensionality)
    (h : ∀ M : Structure.{1}, M.Models T → M.SatisfiesSentence s) : Derives T s := by
  apply complete_l
  · have a := Logic.FirstOrder.Derives.theory_axiom (free := []) (Γ := []) (T := fo_theory T)
      (show fo_theory T (fo_sentence Axioms.extensionality) from ⟨_,ex,rfl⟩)
    simpa [Logic.FirstOrder.Formula.fromSentence,Logic.FirstOrder.Renaming.emptyFree] using! a
  intro M m
  exact (transfer m.1 s).mpr (h (up M) ⟨ext m.1,
    fun t ht => (transfer m.1 t).mp (m.2 _ ht)⟩)

end LargeModels

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
