import ClassicalModels
import LocalizationValues
import ValueSentences

/-! At length ω₂ the localization iteration forces 𝔟 = 𝔡 = ℵ₂.
Neither the preservation argument nor the value computation uses CH. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Values

variable (I : kpair_convention_l.Interpretation M) in
set_predicate BDTwo_d / bdTwo_m () bound in M using I :=
  ⟪∃ w k g, Formula.satisfies_isOmega_iff(w) ∧ hartogs_sat_l(k,w) ∧ hartogs_sat_l(g,k) ∧
    unbLeast_sat_l(w,g) ∧ domLeast_sat_l(w,g)⟫

noncomputable def bdTwo : Sentence := ⟨bdTwo_m,bdTwo_m_freeClosed⟩

variable (I : kpair_convention_l.Interpretation M) (H : BinarySchema 3) in
set_predicate BDForced_d / bdForced_m () bound in M using I, H :=
  ⟪∀ ω κ γ b δ F K D V, Formula.satisfies_isOmega_iff(ω) → hartogs_sat_l(κ,ω) →
    hartogs_sat_l(γ,κ) → binary_pred_anchor_l(rowₛ[δ,b,ω], F, K, ω) →
    entry_sat_l(γ,D,F) → entry_sat_l(γ,V,K) →
    force_all_anchor_sat_l[⟨bdTwo_m,bdTwo_m_freeClosed⟩] (rowₛ[],D,V,D)⟫

noncomputable def bdForced (φ : UnarySchema 2) : Sentence :=
  ⟨bdForced_m (Definable.history φ false),bdForced_m_freeClosed _⟩

theoremₛ localization_generic {ω κ γ b δ F K D V} (hw : M.IsOmega ω)
    (one : M.IsHartogsNumber pairs κ ω) (two : M.IsHartogsNumber pairs γ κ)
    (it : Row_iteration_d pairs false ω b (successor (Definable.nameSchema Localization.formula))
      (Definable.nilEnv ω) δ F K)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K)
    {U} (gen : Generic_d M D V D U) (η : Env (extension_l M zf D V D U) 0) :
    Formula.satisfies η bdTwo_m := by
  obtain ⟨wk,kg,_,_,reg⟩ := successor_facts Z hw one two
  have wg := two.1.transitive κ kg ω wk
  obtain_dep ⟨ez,e,chk,full,inj,nat,both⟩ :=
    Localization.exact_values Z hw it reg wg hd hv gen
  have cc := Definable.chain Z _ Localization.chain hw it γ D V hd hv
  have st := it.1.stages γ D V hd hv
  obtain_dep ⟨p,hp⟩ := gen.inhabited
  have gb := gen.upward p b hp st.base (st.top p (gen.proper p hp).1)
  have big : Ccc_d M pairs κ D V D := by
    obtain_dep ⟨i,hi⟩ := ZF.exists_inclusionInjection zf pairs (one.1.transitive.memberSubset wk)
    intro A ant
    obtain_dep ⟨j,hj⟩ := cc A ant
    exact ZF.exists_compositionInjection zf pairs hj hi
  obtain ⟨first,second,regular⟩ := preserve_two Z hw one two st.order
    (ccc_proper_l st.order Z hw cc) big gen gb ez e chk full inj nat
  exact (bdTwo_sat_l (pairing ez) ez.1 η).mpr ⟨e ω,e κ,e γ,nat,first,second,both _ regular⟩

theoremₛ derives_localizationBD : Derives ZFC (bdForced Localization.formula) := by
  apply derive_on_countable_grounds
  intro G z enum onto η
  apply (bdForced_sat_l (pairing z) (Definable.history Localization.formula false) z.1 η).mpr
  intro ω κ γ b δ F K D V hw one two hist hd hv p hp nz
  have it := (Definable.history_iff z Localization.formula false ω δ b F K).mp hist
  have st := it.1.stages γ D V hd hv
  apply forces_countable_l st.order (ZFC.models_zf_l z) enum onto bdTwo_m
    bdTwo_m_freeClosed _ (fun i => Fin.elim0 i) hp nz
  intro U gen _ ξ _
  exact localization_generic z hw one two it hd hv gen ξ

theoremₛ localization_model : ∃ N : Structure.{1}, N.Models (withSentence bdTwo) := by
  obtain_dep ⟨G,z,_,_,ω,κ,γ,_,_,_,_,_,D,V,U,data,_,it,hd,hv,_,gen,ez⟩ :=
    Localization.long_extension
  refine ⟨extension_l G (ZFC.models_zf_l z) D V D U,ez.1,fun s hs => ?_⟩
  rcases hs with h | rfl
  · exact ez.2 s h
  rw [Structure.satisfiesSentence_iff]
  exact fun f => localization_generic z data.1 data.2.1 data.2.2.1 it hd hv gen ⟨Fin.elim0,f⟩

theoremₛ localization_consistent : Consistent (withSentence bdTwo) := by
  obtain ⟨_,h⟩ := localization_model
  exact FirstOrderSemantics.consistent_l h

end Values
end InfinitaryCombinatorics.CountableSupport
