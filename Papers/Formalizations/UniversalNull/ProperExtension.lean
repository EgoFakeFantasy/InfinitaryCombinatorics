import Formalizations.UniversalNull.ReflectedSplitting

/-! The ground collapse is a proper transitive part of the evaluated
extension. A specific witness to properness is the filter on the old
conditions. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open InfinitaryCombinatorics.Forcing
open InfinitaryCombinatorics.Forcing.Boolean (Name Assignment)
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.SmallGraph YesMetaZFC.Model.Forcing.Internal
attribute [local implicit_reducible] sg_model FirstOrderSemantics.reduct
universe u

open YesMetaZFC.Model.Forcing
variable {B : Type u} [CompleteBooleanAlgebra B] (G : ReflectedGround B)
    {U : G.M.Domain → Prop}

theorem ReflectedGround.new_filter (h : SplitsBelow B) (g : Generic_d G.M G.D G.R G.z U) :
    ∃ y, Ext_l G.names U y ∧ y ∉ Set.range G.collapse ∧
      ∀ x, x ∈ y ↔ ∃ p, U p ∧ G.collapse p = x := by
  obtain ⟨y,hy,k⟩ := G.generic_set g
  refine ⟨y,hy,?_,k⟩
  rintro ⟨a,rfl⟩
  refine split_generic_new (ZFC.models_zf_l G.zfc) (G.splits h) g a fun p => ?_
  rw [← G.collapse_mem,k]
  exact ⟨fun ⟨q,u,e⟩ => G.collapse_inj e ▸ u,fun hp => ⟨p,hp,rfl⟩⟩

theorem ReflectedGround.strict_inclusion (h : SplitsBelow B) (g : Generic_d G.M G.D G.R G.z U) :
    Set.range G.collapse ⊂ {x | Ext_l G.names U x} := by
  refine ⟨?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact G.contains g x
  obtain ⟨y,hy,m,_⟩ := G.new_filter h g
  exact fun sub => m (sub hy)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
