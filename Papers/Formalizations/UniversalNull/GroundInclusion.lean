import Formalizations.UniversalNull.EvaluatedModel
import YesMetaZFC.Model.Forcing.Extension.GenericSet

/-! The ground collapse embeds as a transitive substructure. The
valuation of the canonical generic name is exactly the generic filter
on the collapsed conditions. -/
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

abbrev ReflectedGround.collapse := ground_map_l G.M G.wellFounded

theorem ReflectedGround.collapse_inj : Function.Injective G.collapse :=
  ground_map_injective_l G.M G.wellFounded G.zfc.1

theorem ReflectedGround.collapse_mem (x y : G.M.Domain) :
    G.collapse x ∈ G.collapse y ↔ G.M.mem x y := by
  rw [ReflectedGround.collapse,ground_map_full_l]
  exact ⟨fun ⟨a,h,e⟩ => G.collapse_inj e ▸ h,fun h => ⟨x,h,rfl⟩⟩

theorem ReflectedGround.old_transitive (x : G.M.Domain) {y : SG_set.{u+1}}
    (h : y ∈ G.collapse x) : ∃ a, G.M.mem a x ∧ G.collapse a = y :=
  (ground_map_full_l G.M G.wellFounded x y).mp h

theorem ReflectedGround.checked (g : Generic_d G.M G.D G.R G.z U) {b : G.M.Domain}
    (hb : U b) {t x : G.M.Domain} (c : Check_d G.M b x t) :
    Val_d G.M G.D U t (G.collapse x) := by
  have zf := ZFC.models_zf_l G.zfc
  exact check_ground_val_l G.M (ZF.modelsKP zf) (ZF.separates_l zf)
    G.wellFounded (g.proper b hb).1 hb c

theorem ReflectedGround.contains (g : Generic_d G.M G.D G.R G.z U) (x : G.M.Domain) :
    Ext_l G.names U (G.collapse x) := by
  obtain ⟨b,hb⟩ := g.inhabited
  obtain ⟨t,c,_⟩ := zf_check_l G.M (ZFC.models_zf_l G.zfc) (g.proper b hb).1 x
  exact (G.val_range U _).mpr ⟨t,G.checked g hb c⟩

theorem ReflectedGround.generic_set (g : Generic_d G.M G.D G.R G.z U) :
    ∃ y, Ext_l G.names U y ∧ ∀ x, x ∈ y ↔ ∃ p, U p ∧ G.collapse p = x := by
  obtain ⟨b,hb⟩ := g.inhabited
  have m := (g.proper b hb).1
  have zf := ZFC.models_zf_l G.zfc
  obtain ⟨t,ht,entries⟩ := generic_name_l zf m
  obtain ⟨y,v,_⟩ := val_exists_unique_l G.M G.wellFounded (ground_setlike_l G.M) G.D U ht
  refine ⟨y,(G.val_range U _).mpr ⟨t,v⟩,fun x => (val_mem_l G.M v).trans ?_⟩
  constructor
  · rintro ⟨s,p,c,hp,a⟩
    exact ⟨p,hp,val_unique_l (G.checked g hb ((entries s p).mp c).2) a⟩
  rintro ⟨p,hp,rfl⟩
  obtain ⟨s,c,_⟩ := zf_check_l G.M zf m p
  exact ⟨s,p,(entries s p).mpr ⟨(g.proper p hp).1,c⟩,hp,G.checked g hb c⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
