import Formalizations.UniversalNull.GroundSentences

/-! One actual generic filter and one proper transitive extension.
Countability here is external. The comparison uses the cardinal
arithmetic and all the probability codes inside that extension. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open InfinitaryCombinatorics.Forcing
open InfinitaryCombinatorics.Forcing.Boolean (Name Assignment)
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.SmallGraph YesMetaZFC.Model.Forcing.Internal
attribute [local implicit_reducible] sg_model FirstOrderSemantics.reduct
universe u

open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC.Model.Forcing

def combinedTheory : YesMetaZFC.SetTheory.Theory :=
  YesMetaZFC.SetTheory.Theory.insert strictAdditivity gapTheory

theorem ReflectedGround.extension_gap (G : ReflectedGround SetAlgebra)
    {U : G.M.Domain → Prop} (g : Generic_d G.M G.D G.R G.z U) :
    (G.extension U).Models combinedTheory := by
  have z := G.extension_zfc g
  refine ⟨z.1,fun s a => ?_⟩
  rcases a with rfl | rfl | a
  · exact G.satisfies g set_union_top
  · exact G.satisfies g set_cardinal_top
  exact z.2 s a

theorem generic_extension :
    ∃ G : ReflectedGround SetAlgebra, G.M.SatisfiesSentence gapWitness ∧
      _root_.WellFounded G.M.mem ∧ Countable G.M.Domain ∧
      ∃ U, Generic_d G.M G.D G.R G.z U ∧ U G.one ∧
        Set.range G.collapse ⊂ {x | Ext_l G.names U x} ∧
        _root_.WellFounded (G.extension U).mem ∧ Countable (G.extension U).Domain ∧
        (G.extension U).Models combinedTheory := by
  obtain ⟨G⟩ := reflect_algebra SetAlgebra
  obtain ⟨U,g,h⟩ := G.generic set_proper
  exact ⟨G,G.witness,G.wellFounded,G.countable,U,g,h,G.strict_inclusion set_splits g,
    G.extension_wf U,G.extension_countable U,G.extension_gap g⟩

theorem transitive_extension :
    ∃ (X : Set SG_set.{1}) (h : Nonempty X),
      (∀ x ∈ X, ∀ y, y ∈ x → y ∈ X) ∧ X.Countable ∧
      (⟨X,h,fun x y => x.val ∈ y.val⟩ : Structure.{2}).Models combinedTheory := by
  obtain ⟨G,_,_,_,U,_,_,_,_,ct,m⟩ := generic_extension
  exact ⟨{x | Ext_l G.names U x},(G.extension U).nonempty,
    fun _ h _ k => G.extension_transitive U h k,Set.countable_coe_iff.mp ct,m⟩

theorem generic_consistency : Consistent combinedTheory := by
  obtain ⟨G,_,_,_,U,_,_,_,_,_,m⟩ := generic_extension
  exact FirstOrderSemantics.consistent_l m

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
