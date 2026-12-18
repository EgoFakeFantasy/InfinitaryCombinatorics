import ClassicalModels
import FamilyReading

/-! Reading small families in proper countable-support and ccc finite-support iterations. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable {ω δ F K γ D V b α B R : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D U

namespace Definable
variable {κ P cf : M.Domain} {θ : UnarySchema 2}
local_alias "iter" => Row_iteration_d pairs false ω b (successor (nameSchema θ))
  (nilEnv ω) δ F K

/-- All members lie in one prefix. The initial domain W can be any
countable ground set. The bound on the family is in the final model. -/
theoremₛ supported_prefix (hw : M.IsOmega ω) (sys : Row_system_d pairs δ F K b)
    (supp : Row_system_supp_d pairs true ω F) (proper : Proper_d pairs ω D V D)
    (hc : M.IsCofinality pairs cf γ) (large : M.mem ω cf)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D U s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) (inj : Function.Injective e)
    {ν μ X} (cof : (later).IsCofinality (pairing ez) ν (e γ)) (lt : μ ∈ ν)
    (size : (later).CardinalLessOrEqual (pairing ez) X μ) {W}
    (count : M.CardinalLessOrEqual pairs W ω) (sub : ∀ x, x ∈ X → (later).MemberSubset x (e W)) :
    ∃ α B R, M.mem α γ ∧ Entry_d M α B F ∧ Entry_d M α R K ∧
      ∃ j, PrefixMap Z B R D V U j ∧ ∀ x, x ∈ X → ∃ y, j y = x := by
  obtain_dep ⟨_,j,cj,_,_,_,read⟩ :=
    read_with_cover Z hw count sys supp proper
      (bounded_limit_of_large Z hc large) hd hv gen
  have same : j = e := by
    funext x
    obtain_dep ⟨s,cs,_⟩ := zf_check_l M zf (sys.stages γ D V hd hv).base x
    exact qval_unique_l (cj x s cs) (chk x s cs)
  subst j
  obtain_dep ⟨_,seq⟩ := hc.hasCofinalSequence
  refine common_prefix Z sys seq.isLimitOrdinal.1 hd hv gen ez e chk full inj ?_ cof lt size sub
  intro x hx
  obtain_dep ⟨a,T,L,r,ag,at',al,_,nr,val⟩ := read x hx
  exact ⟨a,T,L,r,ag,at',al,nr,val⟩

theoremₛ finite_prefix (spec : IsCCC.{u} θ) (hw : M.IsOmega ω) (it : iter)
    (hc : M.IsCofinality pairs cf γ) (large : M.mem ω cf)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D U s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) (inj : Function.Injective e)
    {ν μ X} (cof : (later).IsCofinality (pairing ez) ν (e γ)) (lt : μ ∈ ν)
    (size : (later).CardinalLessOrEqual (pairing ez) X μ) {W}
    (count : M.CardinalLessOrEqual pairs W ω) (sub : ∀ x, x ∈ X → (later).MemberSubset x (e W)) :
    ∃ α B R, M.mem α γ ∧ Entry_d M α B F ∧ Entry_d M α R K ∧
      ∃ j, PrefixMap Z B R D V U j ∧ ∀ x, x ∈ X → ∃ y, j y = x := by
  have st := it.1.stages γ D V hd hv
  have proper := ccc_proper_l st.order Z hw (chain Z _ spec hw it γ D V hd hv)
  exact supported_prefix Z hw it.1 (finite_domains Z hw it.2.1) proper hc large hd hv gen
    ez e chk full inj cof lt size count sub

theoremₛ baire_prefix (spec : IsCCC.{u} θ) (hw : M.IsOmega ω) (it : iter)
    (hc : M.IsCofinality pairs cf γ) (large : M.mem ω cf)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D U s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) (inj : Function.Injective e)
    {ν μ X} (cof : (later).IsCofinality (pairing ez) ν (e γ)) (lt : μ ∈ ν)
    (size : (later).CardinalLessOrEqual (pairing ez) X μ)
    (family : ∀ x, x ∈ X → (later).IsSetFunctionFromTo (pairing ez) x (e ω) (e ω)) :
    ∃ α B R, M.mem α γ ∧ Entry_d M α B F ∧ Entry_d M α R K ∧
      ∃ j, PrefixMap Z B R D V U j ∧ ∀ x, x ∈ X → ∃ y, j y = x := by
  obtainₛ W, prod := ⟪ω × ω⟫ using pairs
  have refl : M.CardinalLessOrEqual pairs ω ω := ZF.exists_inclusionInjection zf pairs (fun _ h => h)
  have count := ZF.countable_product_l pairs zf hw refl refl prod
  have square := image_product_l (hEN := ez.1) (hPN := KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
    e inj full prod
  exact finite_prefix Z spec hw it hc large hd hv gen ez e chk full inj cof lt size count
    (fun x hx => graph_sub ez square (family x hx))

end Definable

end InfinitaryCombinatorics.CountableSupport
