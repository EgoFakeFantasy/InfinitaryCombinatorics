import Formalizations.CHBracket.DefinableFamily
import Formalizations.CHBracket.DefSchemas

/-!
# Exact first-order recognition of transitive models of ZFC minus Power Set

Both directions use full separation and collection with parameters.
All formula sets in the certificate are built in the ambient universe.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

namespace Axiomatization
open InternalPower
open CountableModels


namespace Defined
variable {W : World}

theorem operations (W : World) : Operations_d sets W.U (predicates W) := by
  refine ⟨?_,?_,?_⟩
  · intro A h
    obtain ⟨P,p,rfl⟩ := pred_iff.mp h
    exact ⟨_,listed (P := fun x => ¬ P x) p.neg,fun x t =>
      (region_iff _ ⟨x,t⟩).trans (not_congr (region_iff _ ⟨x,t⟩).symm)⟩
  · intro A h B k
    obtain ⟨P,p,rfl⟩ := pred_iff.mp h
    obtain ⟨Q,q,rfl⟩ := pred_iff.mp k
    exact ⟨_,listed (P := fun x => P x ∧ Q x) (p.both q),fun x t =>
      (region_iff _ ⟨x,t⟩).trans (and_congr (region_iff _ ⟨x,t⟩).symm (region_iff _ ⟨x,t⟩).symm)⟩
  intro A h
  obtain ⟨P,p,rfl⟩ := pred_iff.mp h
  refine ⟨_,listed (project p),fun x t => (region_iff _ ⟨x,t⟩).trans ?_⟩
  exact ⟨fun ⟨y,u⟩ => ⟨_,y.property,(paired P y ⟨_,t⟩).mpr u⟩,
    fun ⟨y,m,k⟩ => ⟨⟨_,m⟩,(paired P ⟨_,m⟩ ⟨_,t⟩).mp k⟩⟩

theorem cut {P : Val W → Prop} (p : Unary P) {A : Z} (h : A ∈ W.U) :
    ZFSet.sep (fun z => z ∈ region P) A ∈ W.U := by
  obtain ⟨_,t,v,m,e⟩ := DefRel.unary p
  apply World.cut h t v m
  intro x
  rw [ZFSet.mem_sep]
  exact and_congr_right fun b => (region_iff P ⟨_,World.down h b⟩).trans
    (e ⟨_,World.down h b⟩).symm

theorem instances (W : World) : Instances_d sets W.U (predicates W) := by
  constructor
  · intro A h X b
    obtain ⟨P,p,rfl⟩ := pred_iff.mp h
    exact ⟨_,cut p b,fun _ => ZFSet.mem_sep⟩
  intro A h X b k
  obtain ⟨P,p,rfl⟩ := pred_iff.mp h
  obtain ⟨_,t,v,m,e⟩ := (unary_pair p).binary
  have l : ∀ x ∈ X, ∃ y ∈ W.U, t.eval W (Fin.cons y (Fin.cons x v)) := by
    intro x hx
    obtain ⟨y,hy,u⟩ := k x hx
    let a : Val W := ⟨_,World.down b hx⟩
    exact ⟨y,hy,(e a ⟨_,hy⟩).mpr ((paired P ⟨_,hy⟩ a).mp u)⟩
  obtain ⟨Y,r,s⟩ := World.collect b t v m l
  refine ⟨Y,r,fun x hx => ?_⟩
  obtain ⟨y,hy,u⟩ := s x hx
  let a : Val W := ⟨_,World.down b hx⟩
  let d : Val W := ⟨_,World.down r hy⟩
  exact ⟨_,hy,(paired P d a).mpr ((e a d).mp u)⟩

end Defined

theorem model_of_world (W : World) : Model_d sets W.U := by
  obtain ⟨x⟩ := W.inhabited
  have p : ∃ z, sets.mem z W.U := ⟨_,x.property⟩
  refine ⟨⟨fun _ a _ b => W.transitive _ a b,p,world_fixed W⟩,?_,
    Defined.graphs W,Defined.predicates W,Defined.slots W,Defined.atomic W,
    Defined.operations W,Defined.instances W⟩
  exact fun x hx y hy => ⟨_,W.pair hx hy,(kpair_iff _ _ _).mpr rfl⟩

theorem model_iff (U : Z) : Model_d sets U ↔ ∃ W : World, W.U = U :=
  ⟨world_of_model,fun ⟨W,h⟩ => h ▸ model_of_world W⟩

end Axiomatization
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
