import InfinitaryCombinatorics.Forcing.Boolean.Graph
import InfinitaryCombinatorics.Forcing.Names
import YesMetaZFC.Model.Forcing.Boolean.Internal
import YesMetaZFC.Model.Forcing.Truth.OrderCongruence
import Mathlib.SetTheory.Cardinal.Order

/-! A single well-ordering supplies distinct small-graph labels for
all elements of a complete Boolean algebra. The actual order and its
zero are realized inside the ground structure. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open InfinitaryCombinatorics.Forcing
open InfinitaryCombinatorics.Forcing.Boolean (Name Assignment)
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.SmallGraph YesMetaZFC.Model.Forcing.Internal
attribute [local implicit_reducible] sg_model FirstOrderSemantics.reduct
universe u

variable {B : Type u}

def groundGraph (p : B) : WF_graph.{u} where
  Domain := B
  nonempty := ⟨p⟩
  mem := WellOrderingRel
  root := p
  wf := WellOrderingRel.isWellOrder.wf

def groundLabel (p : B) : SG_set.{u} := SG_set.mk (groundGraph p)

theorem groundLabel_mem {p q : B} (h : WellOrderingRel p q) :
    groundLabel p ∈ groundLabel q :=
  (SG_set.mem_mk (groundGraph q) _).mpr ⟨p,h,rfl⟩

theorem groundLabel_injective : Function.Injective (groundLabel (B := B)) := by
  intro p q e
  have ir (x : SG_set.{u}) : x ∉ x := KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l sg_project_zfc)) x
  rcases trichotomous_of WellOrderingRel p q with a | a | a
  · have m := groundLabel_mem a
    rw [e] at m
    exact False.elim (ir _ m)
  · exact a
  have m := groundLabel_mem a
  rw [e] at m
  exact False.elim (ir _ m)

def groundCarrier (B : Type u) : SG_set.{u} :=
  condition_set_l (groundGraph (B := B))

theorem groundCarrier_iff {z : SG_set.{u}} :
    z ∈ groundCarrier B ↔ ∃ p : B, z = groundLabel p :=
  SG_set.mem_sum _ _

theorem groundLabel_in (p : B) : groundLabel p ∈ groundCarrier B :=
  groundCarrier_iff.mpr ⟨p,rfl⟩

variable [CompleteBooleanAlgebra B]

def groundOrder (B : Type u) [CompleteBooleanAlgebra B] : SG_set.{u} :=
  order_set_l (fun p q : B => p ≤ q) groundGraph

theorem ground_entry {p q : B} :
    Entry_d sg_structure (groundLabel p) (groundLabel q) (groundOrder B) ↔ p ≤ q :=
  order_mem_l (fun a b : B => a ≤ b) groundGraph groundLabel_injective p q

theorem ground_boolean (B : Type u) [CompleteBooleanAlgebra B] :
    BooleanZF.Boolean_d sg_kpair_l (groundCarrier B) (groundOrder B) (groundLabel (⊥ : B)) :=
  boolean_model_l (Boolean.algebra B).toBA_alg groundGraph groundLabel_injective

theorem ground_conditions (B : Type u) [CompleteBooleanAlgebra B] :
    Cond_order_d sg_structure (groundCarrier B) (groundOrder B) (groundLabel (⊥ : B)) :=
  cond_order_l sg_structure sg_extensional SG_set.pair (ground_boolean B)

abbrev groundBelow (q : SG_set.{u}) (p : B) :=
  Below_d sg_structure (groundCarrier B) (groundOrder B) (groundLabel (⊥ : B)) q (groundLabel p)

theorem ground_below {p q : B} :
    groundBelow (groundLabel q) p ↔ q ≠ ⊥ ∧ q ≤ p :=
  ⟨fun h => ⟨fun e => h.2.1 (congrArg groundLabel e),ground_entry.mp h.2.2⟩,
    fun h => ⟨groundLabel_in q,fun e => h.1 (groundLabel_injective e),ground_entry.mpr h.2⟩⟩

theorem below_labeled {q : SG_set.{u}} {p : B} (h : groundBelow q p) :
    ∃ b : B, q = groundLabel b ∧ b ≠ ⊥ ∧ b ≤ p := by
  obtain ⟨b,rfl⟩ := groundCarrier_iff.mp h.1
  exact ⟨b,rfl,ground_below.mp h⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
