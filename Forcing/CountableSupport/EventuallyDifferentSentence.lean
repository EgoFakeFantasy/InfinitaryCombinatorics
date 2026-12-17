import EventuallyDifferentValues
import LocalizationSentence

/-! Every family of at most ℵ₁ functions is eventually avoided
in the finite support ED iteration of length ω₂. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Values
open EventuallyDifferent

variable (I : kpair_convention_l.Interpretation M) in
set_predicate SmallAvoided_d / smallAvoided_m () bound in M using I :=
  ⟪∃ w k, Formula.satisfies_isOmega_iff(w) ∧ hartogs_sat_l(k,w) ∧
    ∀ X, Formula.satisfies_cardinalLessOrEqual_iff(X,k) →
      (∀ f ∈ X, Formula.satisfies_isFunctionFromTo_iff(f,w,w)) → avoids_sat_l(w,X)⟫

noncomputable def smallAvoided : Sentence := ⟨smallAvoided_m,smallAvoided_m_freeClosed⟩

variable (I : kpair_convention_l.Interpretation M) in
set_predicate EDForced_d / edForced_m () bound in M using I :=
  ⟪∀ ω κ γ b δ F K D V, Formula.satisfies_isOmega_iff(ω) → hartogs_sat_l(κ,ω) →
    hartogs_sat_l(γ,κ) →
    binary_pred_anchor_l[Definable.history EventuallyDifferent.formula false] (rowₛ[δ,b,ω], F, K, ω) →
    entry_sat_l(γ,D,F) → entry_sat_l(γ,V,K) →
    force_all_anchor_sat_l[⟨smallAvoided_m,smallAvoided_m_freeClosed⟩] (rowₛ[],D,V,D)⟫

noncomputable def edForced : Sentence := ⟨edForced_m,edForced_m_freeClosed⟩

theoremₛ ed_generic {ω κ γ b δ F K D V} (hw : M.IsOmega ω)
    (one : M.IsHartogsNumber pairs κ ω) (two : M.IsHartogsNumber pairs γ κ)
    (it : Row_iteration_d pairs false ω b (successor (Definable.nameSchema EventuallyDifferent.formula))
      (Definable.nilEnv ω) δ F K)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K)
    {U} (gen : Generic_d M D V D U) (η : Env (extension_l M zf D V D U) 0) :
    Formula.satisfies η smallAvoided_m := by
  obtain ⟨wk,kg,_,_,reg⟩ := successor_facts Z hw one two
  have wg := two.1.transitive κ kg ω wk
  obtain_dep ⟨ez,e,chk,full,inj,nat,avoid⟩ := small_families Z hw it reg wg hd hv gen
  obtain ⟨first,_,regular⟩ :=
    checked_successors Z EventuallyDifferent.chain hw one two it hd hv gen ez e chk full inj nat
  exact (smallAvoided_sat_l (pairing ez) ez.1 η).mpr ⟨e ω,e κ,nat,first,
    fun X => avoid (e γ) (e κ) X regular ((image_member_l e inj full).mpr kg)⟩

theoremₛ derives_edForced : Derives ZFC edForced := by
  apply derive_on_countable_grounds
  intro G z enum onto η
  apply (edForced_sat_l (pairing z) z.1 η).mpr
  intro ω κ γ b δ F K D V hw one two hist hd hv p hp nz
  have it := (Definable.history_iff z EventuallyDifferent.formula false ω δ b F K).mp hist
  have st := it.1.stages γ D V hd hv
  apply forces_countable_l st.order (ZFC.models_zf_l z) enum onto smallAvoided_m
    smallAvoided_m_freeClosed _ (fun i => Fin.elim0 i) hp nz
  intro U gen _ ξ _
  exact ed_generic z hw one two it hd hv gen ξ

theoremₛ ed_model : ∃ N : Structure.{1}, N.Models (withSentence smallAvoided) := by
  obtain_dep ⟨G,z,_,_,ω,κ,γ,_,_,_,_,_,D,V,U,data,_,it,hd,hv,_,gen,ez⟩ :=
    Definable.long_model EventuallyDifferent.formula false EventuallyDifferent.ordered
  refine ⟨extension_l G (ZFC.models_zf_l z) D V D U,ez.1,fun s hs => ?_⟩
  rcases hs with h | rfl
  · exact ez.2 s h
  rw [Structure.satisfiesSentence_iff]
  exact fun f => ed_generic z data.1 data.2.1 data.2.2.1 it hd hv gen ⟨Fin.elim0,f⟩

theoremₛ ed_consistent : Consistent (withSentence smallAvoided) := by
  obtain ⟨_,h⟩ := ed_model
  exact FirstOrderSemantics.consistent_l h

end Values
end InfinitaryCombinatorics.CountableSupport
