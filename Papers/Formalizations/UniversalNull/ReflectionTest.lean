import Formalizations.UniversalNull.EvaluatedModel

/-! Truth in every reflected extension detects Boolean value one.
The reverse implication reflects a putative positive condition
forcing the negation and takes a generic through that condition. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open InfinitaryCombinatorics.Forcing
open InfinitaryCombinatorics.Forcing.Boolean (Name Assignment)
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.SmallGraph YesMetaZFC.Model.Forcing.Internal
attribute [local implicit_reducible] sg_model FirstOrderSemantics.reduct
universe u

open YesMetaZFC.Model.Forcing

theorem top_iff_reflected {B : Type u} [CompleteBooleanAlgebra B] (s : Sentence) :
    Boolean.sentence B s = ⊤ ↔
      ∀ (G : ReflectedGround B) (U : G.M.Domain → Prop),
        Generic_d G.M G.D G.R G.z U → (G.extension U).SatisfiesSentence s := by
  refine ⟨fun h G _ g => G.satisfies g h,?_⟩
  intro h
  by_contra a
  let b := (Boolean.sentence B s)ᶜ
  have n : b ≠ ⊥ := fun e => a (compl_eq_bot.mp e)
  obtain ⟨G,p,k⟩ := reflect_condition b
  have m : G.M.mem p G.D := by
    rw [G.mem,k,G.carrier]
    exact groundLabel_in b
  have j : p ≠ G.z := fun e => n (groundLabel_injective
    (k.symm.trans ((congrArg G.incl e).trans G.zero)))
  obtain ⟨U,g,q⟩ := internal_generic_l G.conditions G.enum G.onto m j
  let t : Sentence := ⟨.neg s.formula,s.freeClosed⟩
  have neg : (G.extension U).SatisfiesSentence t := by
    apply G.satisfies_at g q
    intro ρ
    rw [G.transfer,k]
    exact (ground_sentence_iff t _ n).mpr (le_refl b)
  have pos := h G U g
  rw [Structure.satisfiesSentence_iff] at pos neg
  let ρ : Env (G.extension U) 0 := ⟨Fin.elim0,fun _ => Classical.choice (G.extension U).nonempty⟩
  exact (Formula.satisfies_neg_iff ρ
    s.formula).mp (neg ρ.free) (pos ρ.free)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
