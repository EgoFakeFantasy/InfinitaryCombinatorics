import Formalizations.UniversalNull.GroundReflection
import YesMetaZFC.Model.Forcing.Check.SupportBound

/-! A positive Boolean condition and every forcing judgement at its
reflection. The same enumerable ground supports an actual generic
filter through any of its positive conditions. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open InfinitaryCombinatorics.Forcing
open InfinitaryCombinatorics.Forcing.Boolean (Name Assignment)
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.SmallGraph YesMetaZFC.Model.Forcing.Internal
attribute [local implicit_reducible] sg_model FirstOrderSemantics.reduct
universe u

variable {B : Type u} [CompleteBooleanAlgebra B] (G : ReflectedGround B)

theorem ReflectedGround.wellFounded : _root_.WellFounded G.M.mem :=
  Subrelation.wf (fun {x y} h => (G.mem x y).mp h)
    (InvImage.wf G.incl SG_set.mem_wf)

theorem ReflectedGround.countable : Countable G.M.Domain :=
  Function.Surjective.countable G.onto

theorem ReflectedGround.one_mem : G.M.mem G.one G.D := by
  rw [G.mem,G.top,G.carrier]
  exact groundLabel_in _

theorem ReflectedGround.one_ne (h : (⊤ : B) ≠ ⊥) : G.one ≠ G.z := by
  intro e
  exact h (groundLabel_injective (G.top.symm.trans ((congrArg G.incl e).trans G.zero)))

theorem ReflectedGround.condition {p : G.M.Domain} (m : G.M.mem p G.D) (n : p ≠ G.z) :
    ∃ b : B, G.incl p = groundLabel b ∧ b ≠ ⊥ := by
  rw [G.mem,G.carrier] at m
  obtain ⟨b,t⟩ := groundCarrier_iff.mp m
  exact ⟨b,t,fun e => n (G.inj (t.trans ((congrArg groundLabel e).trans G.zero.symm)))⟩

theorem ReflectedGround.force_top {s : Sentence} (h : Boolean.sentence B s = ⊤)
    (η : Env G.M 0) (p : G.M.Domain) (m : G.M.mem p G.D) (n : p ≠ G.z) :
    Forces_d G.M G.D G.R G.z s.formula η p := by
  obtain ⟨b,t,hb⟩ := G.condition m n
  rw [G.transfer,t]
  exact (ground_sentence_iff s _ hb).mpr (le_top.trans_eq h.symm)

theorem ReflectedGround.generic (h : (⊤ : B) ≠ ⊥) :
    ∃ U, Generic_d G.M G.D G.R G.z U ∧ U G.one :=
  internal_generic_l G.conditions G.enum G.onto G.one_mem (G.one_ne h)

theorem ReflectedGround.someName : ∃ t, Name_d G.M G.D t := by
  obtain ⟨t,_,n,_⟩ := zf_check_l G.M (ZFC.models_zf_l G.zfc) G.one_mem G.D
  exact ⟨t,n⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
