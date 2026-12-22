import Formalizations.UniversalNull.Calculation

/-! Force the calculation in the very same order. The preparation and
the final order need not be ccc as a combined forcing. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values

section
universe u
variable {M : Structure.{u}} (hE : Extensional M)
variable (σ τ : Sentence)
@[local simp] private theorem closed (s : Sentence) : s.formula.FreeClosed := s.freeClosed

set_predicate ForcingStep_d / forcingStep_m () bound in M using hE :=
  ⟪∀ D V, cond_order_sat_l(D,V,D) →
    force_all_anchor_sat_l[⟨σ.formula,σ.freeClosed⟩] (rowₛ[],D,V,D) →
    force_all_anchor_sat_l[⟨τ.formula,τ.freeClosed⟩] (rowₛ[],D,V,D)⟫

set_predicate Witness_d / witness_m () bound in M using hE :=
  ⟪∃ D V b, cond_order_sat_l(D,V,D) ∧ b ∈ D ∧
    force_all_anchor_sat_l[⟨σ.formula,σ.freeClosed⟩] (rowₛ[],D,V,D)⟫
end

def forcingStep : Sentence :=
  ⟨forcingStep_m configuration separation,forcingStep_m_freeClosed _ _⟩

def witness : Sentence := ⟨witness_m configuration,witness_m_freeClosed _⟩

/-- Transfer a closed calculation without choosing a different forcing. -/
theoremₛ lift_calculation (σ τ : Sentence)
    (read : ∀ {N : Structure.{1}}, N.Models ZFC → ∀ η : Env N 0,
      Formula.satisfies η σ.formula → Formula.satisfies η τ.formula) :
    Derives ZFC ⟨forcingStep_m σ τ,forcingStep_m_freeClosed _ _⟩ := by
  apply Values.derive_on_countable_grounds
  intro G z enum onto η
  apply (forcingStep_sat_l z.1 σ τ η).mpr
  intro D V O all p hp ne
  apply forces_countable_l O (ZFC.models_zf_l z) enum onto τ.formula
    τ.freeClosed _ (fun i => Fin.elim0 i) hp ne
  intro H gen ph ξ _
  have cfg := (forcing_closed_truth_l (ZFC.models_zf_l z) O gen σ.formula
    σ.freeClosed (Definable.nilEnv D) ξ (fun i => Fin.elim0 i)).mp
      ⟨p,ph,all p hp ne⟩
  exact InfinitaryCombinatorics.Forcing.Boolean.Iteration.read_small
    (a := σ) (b := τ) (c := σ)
    (fun z η h => ⟨read z η h,h⟩) (preserves_zfc_l O z gen) ξ cfg

/-- The chart quantifiers are evaluated in the extension for each
generic, even for charts that have no representative in the ground. -/
theoremₛ derives_forcingStep : Derives ZFC forcingStep :=
  lift_calculation configuration separation fun z η h => (read_calculation z η h).1

/-- Use the given order in a single enumerable model, without changing its theory. -/
theoremₛ realize_order {G : Structure.{0}} (z : G.Models ZFC)
    (enum : Nat → G.Domain) (onto : Function.Surjective enum)
    (sat : G.SatisfiesSentence witness) :
    Consistent (Values.withSentence separation) := by
  have step := FirstOrderSemantics.sound_l z derives_forcingStep
  rw [Structure.satisfiesSentence_iff] at sat step
  obtain_dep ⟨D,V,b,O,hb,all⟩ :=
    (witness_sat_l z.1 configuration (Definable.nilEnv (enum 0))).mp
      (sat (fun _ => enum 0))
  have force := (forcingStep_sat_l z.1 configuration separation
    (Definable.nilEnv (enum 0))).mp (step (fun _ => enum 0)) D V O all
  have ne : b ≠ D := fun e =>
    KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l z)) D (e ▸ hb)
  obtain_dep ⟨H,gen,gb⟩ := internal_generic_l O enum onto hb ne
  have ez := preserves_zfc_l O z gen
  have model : (extension_l G (ZFC.models_zf_l z) D V D H).Models
      (Values.withSentence separation) := by
    refine ⟨ez.1,fun s hs => ?_⟩
    rcases hs with ax | rfl
    · exact ez.2 s ax
    rw [Structure.satisfiesSentence_iff]
    intro f
    exact (forcing_closed_truth_l (ZFC.models_zf_l z) O gen separation.formula
      separation.freeClosed (Definable.nilEnv D) ⟨Fin.elim0,f⟩ (fun i => Fin.elim0 i)).mp
        ⟨b,gb,force b hb ne⟩
  exact FirstOrderSemantics.consistent_l model

/-- The outstanding construction obligation is the first argument.
A condition is required, so an empty presentation cannot suffice. -/
theoremₛ relative_of_witness (build : Derives ZFC witness) (h : Consistent ZFC) :
    Consistent (Values.withSentence separation) := by
  have eq : Values.withSentence Axioms.extensionality = ZFC := by
    funext s
    apply propext
    exact ⟨fun hs => hs.elim id (fun e =>
      e.symm ▸ (show ZFC Axioms.extensionality from .zf .extensionality)),Or.inl⟩
  obtain_dep ⟨G,z,enum,onto⟩ := DiagramCodes.ground_of_consistency
    (σ := Axioms.extensionality) (eq.symm ▸ h)
  rw [eq] at z
  exact realize_order z enum onto (FirstOrderSemantics.sound_l z build)

end InfinitaryCombinatorics.Formalizations.UniversalNull
