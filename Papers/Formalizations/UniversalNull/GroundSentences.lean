import Formalizations.UniversalNull.SplitCompletion
import Formalizations.UniversalNull.SetConclusion

/-! The two forcing assertions are expressed by one sentence of the
original language. Its four parameters are existentially bound. It is
true in the small-graph model and in each reflected ground. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open InfinitaryCombinatorics.Forcing
open InfinitaryCombinatorics.Forcing.Boolean (Name Assignment)
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.SmallGraph YesMetaZFC.Model.Forcing.Internal
attribute [local implicit_reducible] sg_model FirstOrderSemantics.reduct
universe u

open scoped InfinitaryCombinatorics.Forcing

section
variable {M : Structure.{u}} (hE : Extensional M)
variable (σ τ : Sentence)
@[local simp] private theorem pair_closed (s : Sentence) : s.formula.FreeClosed := s.freeClosed

set_predicate JointWitness_d / jointWitness_m () bound in M using hE :=
  ⟪∃ D R z p, cond_order_sat_l(D,R,z) ∧ p ∈ D ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(p,z) ∧
    force_all_anchor_sat_l[⟨σ.formula,σ.freeClosed⟩] (rowₛ[],D,R,z) ∧
    force_all_anchor_sat_l[⟨τ.formula,τ.freeClosed⟩] (rowₛ[],D,R,z)⟫
end

def gapWitness : Sentence :=
  ⟨jointWitness_m cardinalGap strictAdditivity,jointWitness_m_freeClosed _ _⟩

theorem all_ground_forces {B : Type u} [CompleteBooleanAlgebra B] {s : Sentence}
    (h : Boolean.sentence B s = ⊤) (η : Env sg_structure.{u} 0)
    (p : SG_set.{u}) (hp : p ∈ groundCarrier B) (n : p ≠ groundLabel (⊥ : B)) :
    Forces_d sg_structure (groundCarrier B) (groundOrder B) (groundLabel (⊥ : B))
      s.formula η p := by
  obtain ⟨b,rfl⟩ := groundCarrier_iff.mp hp
  have hb : b ≠ ⊥ := fun e => n (congrArg groundLabel e)
  exact (ground_sentence_iff s η hb).mpr (le_top.trans_eq h.symm)

theorem ground_witness : sg_structure.{0}.SatisfiesSentence gapWitness := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  exact (jointWitness_sat_l sg_extensional cardinalGap strictAdditivity ⟨Fin.elim0,f⟩).mpr
    ⟨groundCarrier SetAlgebra,groundOrder SetAlgebra,groundLabel (⊥ : SetAlgebra),
      groundLabel (⊤ : SetAlgebra),ground_conditions SetAlgebra,groundLabel_in _,
      fun e => set_proper (groundLabel_injective e),all_ground_forces set_cardinal_top _,
      all_ground_forces set_union_top _⟩

theorem ReflectedGround.witness (G : ReflectedGround SetAlgebra) :
    G.M.SatisfiesSentence gapWitness := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  exact (jointWitness_sat_l G.zfc.1 cardinalGap strictAdditivity ⟨Fin.elim0,f⟩).mpr
    ⟨G.D,G.R,G.z,G.one,G.conditions,G.one_mem,G.one_ne set_proper,
      G.force_top set_cardinal_top _,G.force_top set_union_top _⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
