import ClassicalIteration

/-! A sentence of the membership language asserting the existence
of a countable-support iteration proper at every stage. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Definable

variable (I : kpair_convention_l.Interpretation M) (H : BinarySchema 3) in
set_predicate ProperHistory_d / properHistory_m () bound in M using I, H :=
  ⟪∀ γ, Formula.satisfies_isOrdinal_iff(γ) → ∃ ω δ b F G D V,
    Formula.satisfies_isOmega_iff(ω) ∧ Formula.satisfies_isSuccessor_iff(δ, γ) ∧
    binary_pred_anchor_l(rowₛ[δ,b,ω], F, G, ω) ∧ entry_sat_l(γ, D, F) ∧
    entry_sat_l(γ, V, G) ∧ row_stage_sat_l(γ, D, V, b) ∧
    ∀ i A T, entry_sat_l(i,A,F) → entry_sat_l(i,T,G) → proper_sat_l(ω,A,T,A)⟫

variable (φ : UnarySchema 2)

noncomputable def properHistory : Sentence :=
  ⟨properHistory_m (history φ true), properHistory_m_freeClosed _⟩

include Z in
theoremₛ realizes_proper (spec : IsProper.{u} φ) : M.SatisfiesSentence (properHistory φ) := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (properHistory_sat_l pairs (history φ true) Z.1 (⟨Fin.elim0, f⟩ : Env M 0)).mpr
  intro γ ord
  obtainₛ ω, hw := ⟪ωₛ[M]⟫
  obtain_dep ⟨δ,b,F,G,D,V,next,it,hd,hv,st⟩ := supported Z φ true spec.toOrdered hw ord
  obtain ⟨rule,pr⟩ := rules Z hw (factor Z φ spec (nilEnv ω))
  refine ⟨ω,δ,b,F,G,D,V,hw,next,?_,hd,hv,st,row_iteration_proper_l Z hw rule pr it⟩
  exact (history_iff Z φ true ω δ b F G).mpr it

theoremₛ derives_proper (spec : IsProper.{0} φ) : Derives ZFC (properHistory φ) :=
  FirstOrderSemantics.complete_l Values.extensionality (fun _ nz => realizes_proper nz φ spec)

end Definable
end InfinitaryCombinatorics.CountableSupport
