import Formalizations.UniversalNull.GenericConclusion
import MaximumModel
import ClassicalIteration

/-! A consistency reduction using a sentence about one forcing.
This part permits nonstandard and externally ill-founded grounds.
The ground sentence is a hypothesis in the reduction. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open InfinitaryCombinatorics.Forcing
open InfinitaryCombinatorics.Forcing.Boolean (Name Assignment)
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.SmallGraph YesMetaZFC.Model.Forcing.Internal
attribute [local implicit_reducible] sg_model FirstOrderSemantics.reduct
universe u

open InfinitaryCombinatorics.CountableSupport

def witnessTheory := Values.withSentence gapWitness

theorem force_closed_at {M : Structure.{u}} (Z : M.Models ZFC) {D R z p : M.Domain}
    (O : Cond_order_d M D R z) {U} (g : Generic_d M D R z U) (hp : U p)
    (s : Sentence) (ρ : Env M 0) (h : Forces_d M D R z s.formula ρ p) :
    (extension_l M (ZFC.models_zf_l Z) D R z U).SatisfiesSentence s := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  exact (forcing_closed_truth_l (ZFC.models_zf_l Z) O g s.formula
    s.freeClosed ρ ⟨Fin.elim0,f⟩ (fun i => Fin.elim0 i)).mp ⟨p,hp,h⟩

theorem witness_model {M : Structure.{u}} (Z : M.Models ZFC) (e : ℕ → M.Domain)
    (he : Function.Surjective e) (w : M.SatisfiesSentence gapWitness) :
    ∃ N : Structure.{u}, N.Models combinedTheory := by
  rw [Structure.satisfiesSentence_iff] at w
  obtain ⟨D,R,z,p,O,m,n,a,b⟩ :=
    (jointWitness_sat_l Z.1 cardinalGap strictAdditivity (Definable.nilEnv (e 0))).mp
      (w (fun _ => e 0))
  obtain ⟨U,g,hp⟩ := internal_generic_l O e he m n
  have E := preserves_zfc_l O Z g
  refine ⟨extension_l M (ZFC.models_zf_l Z) D R z U,E.1,fun s hs => ?_⟩
  rcases hs with rfl | rfl | h
  · exact force_closed_at Z O g hp strictAdditivity _ (b p m n)
  · exact force_closed_at Z O g hp cardinalGap _ (a p m n)
  exact E.2 s h

theorem relative_to_gapWitness (h : Consistent witnessTheory) : Consistent combinedTheory := by
  obtain ⟨M,z,e,he⟩ := DiagramCodes.ground_of_consistency (σ := gapWitness) h
  have Z : M.Models ZFC := ⟨z.1,fun s hs => z.2 s (Or.inl hs)⟩
  obtain ⟨N,k⟩ := witness_model Z e he (z.2 gapWitness (Or.inr rfl))
  exact FirstOrderSemantics.consistent_l k

theorem witness_reduction (d : Derives ZFC gapWitness) (h : Consistent ZFC) :
    Consistent combinedTheory := by
  have e : Values.withSentence Axioms.extensionality = ZFC := by
    funext s
    exact propext ⟨fun k => k.elim id (fun he =>
      he.symm ▸ (show ZFC Axioms.extensionality from .zf .extensionality)),Or.inl⟩
  obtain ⟨G,z,f,hf⟩ := DiagramCodes.ground_of_consistency (σ := Axioms.extensionality)
    (e.symm ▸ h)
  rw [e] at z
  obtain ⟨N,m⟩ := witness_model z f hf (FirstOrderSemantics.sound_l z d)
  exact FirstOrderSemantics.consistent_l m

theorem witness_derivation_iff :
    Derives ZFC gapWitness ↔ ∀ M : Structure.{0}, M.Models ZFC →
      ∀ e : ℕ → M.Domain, Function.Surjective e → M.SatisfiesSentence gapWitness := by
  constructor
  · exact fun d _ z _ _ => FirstOrderSemantics.sound_l z d
  intro h
  apply Values.derive_on_countable_grounds
  intro M z e he η
  have a := (Structure.satisfiesSentence_iff _ _).mp (h M z e he) η.free
  exact (Formula.closed_env_l _ gapWitness.freeClosed
    (show (Fin.elim0 : Fin 0 → M.Domain) = η.bound from Subsingleton.elim _ _)).mp a

theorem ground_witness_consistent : Consistent witnessTheory := by
  have m : sg_structure.{0}.Models witnessTheory := by
    refine ⟨sg_extensional,fun s hs => ?_⟩
    rcases hs with z | rfl
    · exact sg_project_zfc.2 s z
    exact ground_witness
  exact FirstOrderSemantics.consistent_l m

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
