import CategoryCohen
import CategoryFamily
import StemBounds

/-! Read a code for each member of a small cover in one intermediate extension. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable {ω δ F K γ D V b α B : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D U

namespace BaireCategory
open Stem
variable {κ P cf : M.Domain} {C R : BinarySchema 1}
local_alias "iter" => Row_iteration_d pairs false ω b (successor (Definable.nameSchema (formula C R)))
  (Definable.nilEnv ω) δ F K


/-- Covering lower bound for finite-support iterations. Both the
cardinality bound and the family of meager sets are in the final model. -/
theoremₛ no_cover (spec : Definable.IsCCC.{u} (formula C R)) (high : HighFactor.{u} C R)
    (hw : M.IsOmega ω) (it : iter) (hc : M.IsCofinality pairs cf γ) (large : M.mem ω cf)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D U s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) (inj : Function.Injective e)
    (nat : (later).IsOmega (e ω)) {ν} (cof : (later).IsCofinality (pairing ez) ν (e γ)) :
    ∀ S, Fseq_space_d (pairing ez) (e ω) (e ω) S →
      ∀ μ X, μ ∈ ν → (later).CardinalLessOrEqual (pairing ez) X μ →
        (∀ Y, Y ∈ X → Meager_d (later) (e ω) S Y) →
        ∃ g, (later).IsSetFunctionFromTo (pairing ez) g (e ω) (e ω) ∧ ∀ Y, Y ∈ X → ¬ g ∈ Y := by
  intro S space μ X lt size family
  have refl : M.CardinalLessOrEqual pairs ω ω := ZF.exists_inclusionInjection zf pairs (fun _ h => h)
  obtain_dep ⟨L,words,small⟩ := ZF.fseq_countable_space_l pairs zf hw refl
  obtainₛ W,prod := ⟪ω × L⟫ using pairs
  have count := ZF.countable_product_l pairs zf hw refl small prod
  have zn := ZFC.models_zf_l ez
  have eq := unique_space ez space (image_fseq_l zf zn e inj full hw nat words)
  subst S
  have square := image_product_l (hEN := ez.1) (hPN := KP.exists_pair (ZF.modelsKP zn))
    e inj full prod
  obtain_dep ⟨Y,smallY,dense,chosen⟩ := code_family ez square (cof.1.1.mem lt) size family
  obtain_dep ⟨α,B,T,ha,hb,hr,j,h,old⟩ := Definable.finite_prefix Z spec hw it hc large
    hd hv gen ez e chk full inj cof lt smallY count (fun x hx => (dense x hx).1)
  obtain_dep ⟨_,seq⟩ := hc.hasCofinalSequence
  obtain_dep ⟨η,sat,H,sub,gen'⟩ := factor_after_for Z hw spec.toOrdered it seq.isLimitOrdinal
    ha hb hr hd hv gen h
  obtain_dep ⟨w,wn,pos⟩ := (formula_iff h.zfc C R η).mp sat
  have same := PrefixMap.same_omega Z h (it.1.stages γ D V hd hv).order gen wn nat
  obtain_dep ⟨U',up⟩ := ZF.fseq_space_exists_l (pairing h.zfc) (ZFC.models_zf_l h.zfc) wn w
  obtain_dep ⟨g,fn,all⟩ := adds_cohen h.zfc ez wn up pos (high _ h.zfc wn) j h.injective h.full sub gen'
  have final := image_fseq_l (ZFC.models_zf_l h.zfc) zn j h.injective h.full wn
    (show (later).IsOmega (j w) from same.symm ▸ nat) up
  rw [same] at fn all final
  have eq' := unique_space ez final (image_fseq_l zf zn e inj full hw nat words)
  rw [eq'] at all
  refine ⟨g,fn,fun A ha ga => ?_⟩
  obtain_dep ⟨Q,hq,_,miss⟩ := chosen A ha
  obtain ⟨a,rfl⟩ := old Q hq
  have test := (dense _ hq).2
  rw [← same,← eq'] at test
  exact miss g ga (all a (reflect_dense h.zfc ez j h.injective h.full test))

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
