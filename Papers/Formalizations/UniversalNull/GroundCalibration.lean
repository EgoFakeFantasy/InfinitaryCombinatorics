import Formalizations.UniversalNull.GroundTruth
import Formalizations.UniversalNull.ClassicalConclusion
import YesMetaZFC.Model.Forcing.Boolean.Trivial
import YesMetaZFC.Model.Forcing.Truth.ClosedTruth
import YesMetaZFC.Model.SetTheory.ProjectBounded

/-! On the two-element algebra the internal forcing statement is
ordinary satisfaction in the ground model. Thus the very same model
which contains the forcing understands the unforced sentence in its
classical sense. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open InfinitaryCombinatorics.Forcing
open InfinitaryCombinatorics.Forcing.Boolean (Name Assignment)
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.SmallGraph YesMetaZFC.Model.Forcing.Internal
attribute [local implicit_reducible] sg_model FirstOrderSemantics.reduct
universe u

open InfinitaryCombinatorics.SetIdeal

theorem ground_plain_force (s : Sentence) (ρ : Env sg_structure.{0} 0) :
    Formula.satisfies ρ s.formula ↔ Boolean.sentence Prop s = ⊤ := by
  let D := groundCarrier Prop
  let R := groundOrder Prop
  let z := groundLabel (⊥ : Prop)
  let p := groundLabel (⊤ : Prop)
  have Z := ZFC.models_zf_l sg_project_zfc.{0}
  have only (q : SG_set.{0}) (m : q ∈ D) (n : q ≠ z) : q = p := by
    obtain ⟨a,rfl⟩ := (groundCarrier_iff (B := Prop)).mp m
    exact congrArg groundLabel ((plain_cases a).resolve_right fun e => n (congrArg groundLabel e))
  have pos : (⊤ : Prop) ≠ ⊥ := top_ne_bot
  have hpos : sg_structure.mem p D := groundLabel_in (⊤ : Prop)
  have hn : p ≠ z := fun e => pos (groundLabel_injective e)
  have g : Generic_d sg_structure D R z (· = p) :=
    trivial_generic_l (ground_conditions Prop) hpos hn only
  obtain ⟨j,checks,full,inj⟩ := check_map_l (ground_conditions Prop) Z g rfl
  have onto := trivial_check_onto_l (ground_conditions Prop) Z g j checks full
  have mem x y := (image_member_l j inj full (a := x) (b := y)).symm
  have tr := formula_image_l j onto mem s.formula ρ
  have tf := forcing_closed_truth_l Z (ground_conditions Prop) g s.formula s.freeClosed
    ρ (image_env_l j ρ) (fun i => Fin.elim0 i)
  have key := ground_sentence_iff s ρ pos
  refine tr.trans (tf.symm.trans ?_)
  constructor
  · rintro ⟨q,e,k⟩
    change q = p at e
    subst q
    exact top_unique (key.mp k)
  exact fun e => ⟨p,rfl,key.mpr e.ge⟩

theorem ground_plain_sentence (s : Sentence) :
    sg_structure.{0}.SatisfiesSentence s ↔ Boolean.sentence Prop s = ⊤ := by
  rw [Structure.satisfiesSentence_iff]
  exact ⟨fun h => (ground_plain_force s ⟨Fin.elim0,fun _ => SG_set.empty⟩).mp (h _),
    fun h f => (ground_plain_force s ⟨Fin.elim0,f⟩).mpr h⟩

theorem ground_cardinalGap_iff :
    sg_structure.{0}.SatisfiesSentence cardinalGap ↔
      additivity haarIdeal < additivity universalIdeal :=
  (ground_plain_sentence _).trans classical_cardinalGap_iff

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
