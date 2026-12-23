import Formalizations.UniversalNull.GroundLabels

/-! Every weighted tree is an actual name in the small-graph model.
Conversely every internal name has such a presentation, with literal
equality of its code. No uniform enumeration of the hierarchy is used. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open InfinitaryCombinatorics.Forcing
open InfinitaryCombinatorics.Forcing.Boolean (Name Assignment)
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.SmallGraph YesMetaZFC.Model.Forcing.Internal
attribute [local implicit_reducible] sg_model FirstOrderSemantics.reduct
universe u

variable {B : Type u} [CompleteBooleanAlgebra B]

def groundTree : Name B → WF_graph.{u}
  | .mk I f w => WF_graph.root_sum fun i : I =>
      kpair_graph_l (groundTree (f i)) (groundGraph (w i))

def groundName (x : Name B) : SG_set.{u} := SG_set.mk (groundTree x)

theorem groundName_mem (x : Name B) (t : SG_set.{u}) :
    t ∈ groundName x ↔ ∃ i : x.idx,
      KPair_d sg_structure t (groundName (x.child i)) (groundLabel (x.weight i)) := by
  cases x with
  | mk I f w =>
    rw [groundName,groundTree,SG_set.mem_sum]
    apply exists_congr
    intro i
    exact ⟨fun h => h ▸ kpair_graph_spec_l (groundTree (f i)) (groundGraph (w i)),
      fun h => kpair_unique_l sg_structure sg_extensional h (kpair_graph_spec_l _ _)⟩

theorem groundName_entry (x : Name B) (s b : SG_set.{u}) :
    Entry_d sg_structure s b (groundName x) ↔
      ∃ i : x.idx, s = groundName (x.child i) ∧ b = groundLabel (x.weight i) := by
  constructor
  · rintro ⟨p,hp,hpx⟩
    obtain ⟨i,hi⟩ := (groundName_mem x p).mp hpx
    exact ⟨i,kpair_injective_l sg_structure hp hi⟩
  rintro ⟨i,rfl,rfl⟩
  have k := kpair_graph_spec_l (groundTree (x.child i)) (groundGraph (x.weight i))
  exact ⟨_,k,(groundName_mem x _).mpr ⟨i,k⟩⟩

theorem groundName_valid (x : Name B) :
    Name_d sg_structure (groundCarrier B) (groundName x) := by
  induction x with
  | mk I f w ih =>
    apply (name_unfold_l sg_structure sg_name_ops_l _ _).mpr
    intro p hp
    obtain ⟨i,k⟩ := (groundName_mem _ _).mp hp
    exact ⟨_,_,k,groundLabel_in (w i),ih i⟩

theorem groundName_onto {t : SG_set.{u}} (ht : Name_d sg_structure (groundCarrier B) t) :
    ∃ x : Name B, t = groundName x := by
  classical
  induction t using SG_set.mem_wf.transGen.induction with
  | h t ih =>
    obtain ⟨I,f,hf⟩ := sg_setlike_l t
    have step (i : I) : ∃ (x : Name B) (b : B),
        KPair_d sg_structure (f i) (groundName x) (groundLabel b) := by
      have hi := (hf _).mpr ⟨i,rfl⟩
      obtain ⟨s,w,k,hw,hs⟩ := (name_unfold_l sg_structure sg_name_ops_l _ _).mp ht _ hi
      obtain ⟨b,rfl⟩ := groundCarrier_iff.mp hw
      obtain ⟨x,hx⟩ := ih s (entry_descent_l sg_structure ⟨f i,k,hi⟩) hs
      exact ⟨x,b,hx ▸ k⟩
    choose x w hw using step
    refine ⟨.mk I x w,SG_set.ext fun z => ?_⟩
    rw [groundName_mem]
    constructor
    · intro h
      obtain ⟨i,rfl⟩ := (hf z).mp h
      exact ⟨i,hw i⟩
    rintro ⟨i,k⟩
    exact (hf z).mpr ⟨i,kpair_unique_l sg_structure sg_extensional k (hw i)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
