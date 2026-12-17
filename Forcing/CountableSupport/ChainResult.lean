import ClassicalModels
import ValueSentences

/-! Realization with all-row ccc (finite support) or properness
(countable support) and a prescribed sentence forced at ω₂. The factor
and the final sentence are both parameters of the syntax. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Definable

variable (θ : UnarySchema 2) (τ : Sentence)

/-- A conclusion about the final model, for each CH ground and
each generic over it. Used at level zero for completeness and at
level one with the ground supplied by the collapse construction. -/
def Result (cs : Bool) : Prop :=
  ∀ (G : Structure.{u}) (z : G.Models ZFC) (enum : Nat → G.Domain), Function.Surjective enum →
    ∀ {ω κ γ P δ b F K D V : G.Domain}, GroundCH_d (pairing z) ω κ γ P →
      Row_iteration_d (pairing z) cs ω b (successor (nameSchema θ)) (nilEnv ω) δ F K →
      Entry_d G γ D F → Entry_d G γ V K → ∀ {U}, Generic_d G D V D U →
      ∀ η : Env (extension_l G (ZFC.models_zf_l z) D V D U) 0, Formula.satisfies η τ.formula

theoremₛ Result.map {θ : UnarySchema 2} {τ σ : Sentence} {cs} (proof : Result.{u} θ τ cs)
    (read : ∀ {N : Structure.{u}}, N.Models ZFC → ∀ η : Env N 0,
      Formula.satisfies η τ.formula → Formula.satisfies η σ.formula) :
    Result.{u} θ σ cs := by
  intro G z enum onto ω κ γ P δ b F K D V ch it hd hv U gen η
  exact read (preserves_zfc_l (it.1.stages γ D V hd hv).order z gen) η
    (proof G z enum onto ch it hd hv gen η)

theoremₛ Result.model {θ : UnarySchema 2} {τ : Sentence} {cs} (proof : Result.{1} θ τ cs)
    (extension : HasLongModel θ cs) : ∃ N : Structure.{1}, N.Models (Values.withSentence τ) := by
  obtain_dep ⟨G,z,enum,onto,ω,κ,γ,P,_,_,_,_,D,V,U,ground,_,it,hd,hv,_,gen,ez⟩ := extension
  refine ⟨extension_l G (ZFC.models_zf_l z) D V D U,ez.1,fun s hs => ?_⟩
  rcases hs with h | rfl
  · exact ez.2 s h
  rw [Structure.satisfiesSentence_iff]
  exact fun f => proof G z enum onto ground it hd hv gen ⟨Fin.elim0,f⟩

@[local simp] private theorem sentence_closed (σ : Sentence) : σ.formula.FreeClosed :=
  σ.freeClosed

theoremₛ Result.forces {θ : UnarySchema 2} {τ : Sentence} {cs} (proof : Result.{0} θ τ cs)
    {G : Structure.{0}} (z : G.Models ZFC) (enum : Nat → G.Domain) (onto : Function.Surjective enum)
    {ω κ γ P δ b F K D V} (ground : GroundCH_d (pairing z) ω κ γ P)
    (it : Row_iteration_d (pairing z) cs ω b (successor (nameSchema θ)) (nilEnv ω) δ F K)
    (hd : Entry_d G γ D F) (hv : Entry_d G γ V K) :
    ∀ p, G.mem p D → p ≠ D → Forces_d G D V D τ.formula (nilEnv D) p := by
  have st := it.1.stages γ D V hd hv
  intro p hp nz
  apply forces_countable_l st.order (ZFC.models_zf_l z) enum onto τ.formula
    τ.freeClosed _ (fun i => Fin.elim0 i) hp nz
  intro U gen _ ξ _
  exact proof G z enum onto ground it hd hv gen ξ

variable (I : kpair_convention_l.Interpretation M) in
set_predicate ChainResult_d / chainResult_m () bound in M using I :=
  ⟪∀ ω κ γ P, groundCH_sat_l(ω,κ,γ,P) →
    ∃ δ b F K D V, Formula.satisfies_isSuccessor_iff(δ,γ) ∧
      binary_pred_anchor_l[history θ false] (rowₛ[δ,b,ω],F,K,ω) ∧
      entry_sat_l(γ,D,F) ∧ entry_sat_l(γ,V,K) ∧ row_stage_sat_l(γ,D,V,b) ∧
      (∀ i A T, entry_sat_l(i,A,F) → entry_sat_l(i,T,K) → ccc_sat_l(ω,A,T,A)) ∧
      force_all_anchor_sat_l[⟨τ.formula,τ.freeClosed⟩] (rowₛ[],D,V,D)⟫

noncomputable def chainResult : Sentence :=
  ⟨chainResult_m θ τ,chainResult_m_freeClosed _ _⟩

theoremₛ derives_chain_result (spec : IsCCC.{0} θ) (proof : Result.{0} θ τ false) :
    Derives ZFC (chainResult θ τ) := by
  apply Values.derive_on_countable_grounds
  intro G z enum onto η
  apply (chainResult_sat_l θ τ (pairing z) z.1 η).mpr
  intro ω κ γ P ground
  obtain_dep ⟨δ,b,F,K,D,V,last,it,hd,hv,st⟩ :=
    supported z θ false spec.toOrdered ground.1 ground.2.2.1.1
  refine ⟨δ,b,F,K,D,V,last,(history_iff z θ false ω δ b F K).mpr it,hd,hv,st,
    chain z θ spec ground.1 it,?_⟩
  exact proof.forces z enum onto ground it hd hv

variable (I : kpair_convention_l.Interpretation M) in
set_predicate ProperResult_d / properResult_m () bound in M using I :=
  ⟪∀ ω κ γ P, groundCH_sat_l(ω,κ,γ,P) →
    ∃ δ b F K D V, Formula.satisfies_isSuccessor_iff(δ,γ) ∧
      binary_pred_anchor_l[history θ true] (rowₛ[δ,b,ω],F,K,ω) ∧
      entry_sat_l(γ,D,F) ∧ entry_sat_l(γ,V,K) ∧ row_stage_sat_l(γ,D,V,b) ∧
      (∀ i A T, entry_sat_l(i,A,F) → entry_sat_l(i,T,K) → proper_sat_l(ω,A,T,A)) ∧
      force_all_anchor_sat_l[⟨τ.formula,τ.freeClosed⟩] (rowₛ[],D,V,D)⟫

noncomputable def properResult : Sentence :=
  ⟨properResult_m θ τ,properResult_m_freeClosed _ _⟩

theoremₛ derives_proper_result (spec : IsProper.{0} θ) (proof : Result.{0} θ τ true) :
    Derives ZFC (properResult θ τ) := by
  apply Values.derive_on_countable_grounds
  intro G z enum onto η
  apply (properResult_sat_l θ τ (pairing z) z.1 η).mpr
  intro ω κ γ P ground
  obtain_dep ⟨δ,b,F,K,D,V,last,it,hd,hv,st⟩ :=
    supported z θ true spec.toOrdered ground.1 ground.2.2.1.1
  obtain ⟨rule,pr⟩ := rules z ground.1 (factor z θ spec (nilEnv ω))
  refine ⟨δ,b,F,K,D,V,last,(history_iff z θ true ω δ b F K).mpr it,hd,hv,st,
    row_iteration_proper_l z ground.1 rule pr it,?_⟩
  exact proof.forces z enum onto ground it hd hv

end Definable

end InfinitaryCombinatorics.CountableSupport
