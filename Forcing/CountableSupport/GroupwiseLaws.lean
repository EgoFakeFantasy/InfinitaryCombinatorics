import GroupwiseRegular

/-! Object ZFC proves 𝔥 ≤ 𝔤 ≤ cf(𝔡) and regularity of 𝔤. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Characteristics.Groupwise
open YesMetaZFC.SetTheory.Combinatorics

variable {w k P B X Y f g i j n m a b z s t D F H A L E R Q U V N d γ α β T v x y u c e r h l μ δ C : M.Domain}

theoremₛ g_le_d (hw : M.IsOmega w) (power : M.IsPowerSetOf P w)
    (ga : GAt_d pairs w g) (dn : Values.DomLeast_d pairs w d) :
    g = d ∨ M.mem g d := by
  obtain_dep ⟨N,space⟩ := ZF.exists_functionSpace zf pairs w w
  obtain ⟨dc,hd⟩ := (d_number Z hw space d).mp dn
  have lim := ZF.infiniteCardinal_isLimitOrdinal zf pairs hw (ZF.omega_cardinal_l pairs zf hw)
    ⟨dc,ZF.exists_inclusionInjection zf pairs
      (dc.1.transitive.memberSubset (ev_d_gt_omega_l pairs zf hw space dc hd))⟩
  obtain_dep ⟨γ,cf⟩ := ZF.cofinality_exists_l pairs zf lim
  have le := g_le_cf_d Z hw power space ga dn cf
  rcases cf.2.2 d (lim.hasCofinalOrdinalSequence_self zf pairs) with e | lt
  · exact e ▸ le
  exact .inr (ev_ord_le_lt_l dc.1 le.symm lt)

theoremₛ g_le_continuum (hw : M.IsOmega w) (power : M.IsPowerSetOf P w)
    (cont : M.IsCardinalOf pairs c P) (ga : GAt_d pairs w g) :
    g = c ∨ M.mem g c := by
  obtain_dep ⟨N,space⟩ := ZF.exists_functionSpace zf pairs w w
  obtain_dep ⟨d,dc,hd⟩ := ev_d_exists_l pairs Z hw space
  have le := g_le_d Z hw power ga ((d_number Z hw space d).mpr ⟨dc,hd⟩)
  rcases dc.eq_or_mem_of_cardinalLessOrEqual zf pairs cont.1
      (ev_d_le_continuum_l pairs zf hw space power cont dc hd) with e | lt
  · exact e ▸ le
  exact .inr (ev_ord_le_lt_l cont.1.1 le.symm lt)

section
variable (I : kpair_convention_l.Interpretation M)
set_predicate Laws_d / laws_m () bound in M using I :=
  ⟪∀ w, Formula.satisfies_isOmega_iff(w) →
    (∃ h g d a, hAt_sat_l(w,h) ∧ gAt_sat_l(w,g) ∧ Values.domLeast_sat_l(w,d) ∧
      Formula.satisfies_isCofinality_iff(a,d)) ∧
    (∀ g, gAt_sat_l(w,g) → w ∈ g ∧ Formula.satisfies_isRegularCardinal_iff(g) ∧
      (∀ h, hAt_sat_l(w,h) → Formula.satisfies_extensionalEq_iff_eq(h,g) ∨ h ∈ g) ∧
      (∀ d a, Values.domLeast_sat_l(w,d) → Formula.satisfies_isCofinality_iff(a,d) →
        Formula.satisfies_extensionalEq_iff_eq(g,a) ∨ g ∈ a) ∧
      ∀ α ∈ g, ∀ F, Formula.satisfies_cardinalLessOrEqual_iff(F,α) →
        (∀ D ∈ F, dense_sat_l(w,D)) → ∀ X, sp_inf_sat_l(w,X) →
        ∃ Y, meet_sat_l(w,F,Y) ∧ containsBlocks_sat_l(w,X,Y))⟫
end

noncomputable def laws : Sentence := ⟨laws_m,laws_m_freeClosed⟩

theoremₛ realizes : Laws_d pairs := by
  intro w hw
  obtainₛ P,power := ⟪𝒫(w)⟫
  obtain_dep ⟨N,space⟩ := ZF.exists_functionSpace zf pairs w w
  refine ⟨?_,fun g ga => ⟨g_large Z hw power ga,g_regular Z hw power ga,
    fun _ ha => h_le_g Z hw ha ga,fun _ _ dn cf => g_le_cf_d Z hw power space ga dn cf,
    fun _ lt _ cap dense _ big => simultaneous Z hw power ga lt cap dense big⟩⟩
  obtain_dep ⟨_,h,_,_,_,ha,_⟩ := Characteristics.existence Z hw power
  obtain_dep ⟨g,ga⟩ := existence Z hw power space
  obtain_dep ⟨_,d,a,_,dn,cf⟩ := bd_existence Z hw space
  exact ⟨h,g,d,a,ha,ga,dn,cf⟩

theoremₛ derives_laws : Derives ZFC laws := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  exact fun f => (laws_sat_l (pairing z) z.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr (realizes z)

end Characteristics.Groupwise
end InfinitaryCombinatorics.CountableSupport
