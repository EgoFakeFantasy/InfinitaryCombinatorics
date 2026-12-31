import Formalizations.CHBracket.ForceableSentence
import YesMetaZFC.Model.SetTheory.ProjectReflection
import Formalizations.CHBracket.LargeModels

/-!
# From syntactic consistency to a countable ground

This use of completion and downward reflection makes no assumption on
external well-foundedness or on the standardness of the ground naturals.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
open Set Filter
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open Cubical.Ramsey
open InfinitaryCombinatorics.Forcing.Boolean
namespace SetForcing
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{1}} {B R p : M.Domain} {g : M.Domain → Prop}

open FirstOrderSemantics Object

abbrev Enumerated (M : Structure.{1}) := ∃ e : ℕ → M.Domain, Function.Surjective e

theorem ground {T : YesMetaZFC.SetTheory.Theory} (ex : T Axioms.extensionality) (h : Consistent T) :
    ∃ M : Structure.{1}, M.Models T ∧ Enumerated M := by
  have ext : Derives T Axioms.extensionality := by
    have a := Logic.FirstOrder.Derives.theory_axiom (free := []) (Γ := []) (T := fo_theory T)
      (show fo_theory T (fo_sentence Axioms.extensionality) from ⟨_,ex,rfl⟩)
    simpa [Logic.FirstOrder.Formula.fromSentence,Logic.FirstOrder.Renaming.emptyFree] using! a
  obtain ⟨U,m⟩ := (Logic.FirstOrder.Completeness.consistent_iff_exists_model
    (Automation.SyntaxNatCoding.schedule pure_symbols_l)).mp h
  have e := extensional_iff_l.mp (Logic.FirstOrder.Derives.semantically_entails ext U m)
  have a := (models_iff e T).mp m
  let W := LargeModels.up (reduct U)
  have w : W.Models T :=
    ⟨LargeModels.ext e,fun t ht => (LargeModels.transfer e t).mp (a.2 _ ht)⟩
  obtain ⟨N,_,tr,_,_,enum⟩ := countable_env_l W w.1
    (⟨Fin.elim0,fun _ => W.nonempty.some⟩ : Env W 0)
  exact ⟨N,(tr _).mpr w,enum⟩

def GenericExtension (M N : Structure.{1}) : Prop :=
  ∃ (zf : M.Models ZF) (B R : M.Domain) (g : M.Domain → Prop),
    Cond_order_d M B R B ∧ Generic_d M B R B g ∧ N = extension_l M zf B R B g

theorem realize (z : M.Models ZFC) (enum : Enumerated M) {t : Sentence}
    (a : M.SatisfiesSentence (forceable t)) :
    ∃ N : Structure.{1}, GenericExtension M N ∧ N.Models ZFC ∧ N.SatisfiesSentence t := by
  have zf := ZFC.models_zf_l z
  obtain ⟨B,R,h⟩ := (forceable_iff _ z.1).mp a
  obtain ⟨p,hp⟩ := h.1
  have nz : p ≠ B := by
    rintro rfl
    exact KP.mem_irrefl_d (ZF.modelsKP zf) _ hp
  obtain ⟨e,he⟩ := enum
  obtain ⟨H,k,_⟩ := internal_generic_l h.2.1 e he hp nz
  exact ⟨_,⟨zf,B,R,H,h.2.1,k,rfl⟩,preserves_zfc_l h.2.1 z k,h.all_generics zf k⟩

theorem consistency {t : Sentence} (h : Consistent (add (forceable t) ZFC)) :
    Consistent (add t ZFC) := by
  obtain ⟨W,w,e⟩ := ground (.inr (.zf .extensionality)) h
  obtain ⟨N,_,z,y⟩ := realize (M := W) ⟨w.1,fun _ k => w.2 _ (.inr k)⟩ e (w.2 _ (.inl rfl))
  exact consistent_l (insert_model z y)

end SetForcing
end InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
end
