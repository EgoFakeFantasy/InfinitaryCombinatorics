import NaturalPrefix
import ClassicalModels

/-! In the ED iteration, every family smaller than the cofinality
of the length in the final extension is avoided by one function.
The stage is common to the whole family. The threshold may depend on
the individual function. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace EventuallyDifferent

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Avoids_d / avoids_m (w X) in M using I :=
  ⟪∃ d, Formula.satisfies_isFunctionFromTo_iff(d,w,w) ∧
    ∀ f ∈ X, ∃ n ∈ w, ∀ i ∈ w, n ∈ i →
      ∀ x y, entry_sat_l(i,x,f) → entry_sat_l(i,y,d) →
        ¬ Formula.satisfies_extensionalEq_iff_eq(x,y)⟫

variable {ω δ F K γ D V b : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D U

theoremₛ small_families {cf} (hw : M.IsOmega ω)
    (it : Row_iteration_d pairs false ω b (successor (Definable.nameSchema formula))
      (Definable.nilEnv ω) δ F K)
    (hc : M.IsCofinality pairs cf γ) (large : M.mem ω cf)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U) :
    ∃ (ez : (later).Models ZFC) (e : M.Domain → (later).Domain),
      (∀ a s, Check_d M b a s → Qval_d M D V D U s (e a)) ∧
      (∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) ∧ Function.Injective e ∧
      (later).IsOmega (e ω) ∧
      let I := pairing ez
      ∀ ν μ X, (later).IsCofinality I ν (e γ) → μ ∈ ν →
        (later).CardinalLessOrEqual I X μ →
        (∀ f, f ∈ X → (later).IsSetFunctionFromTo I f (e ω) (e ω)) →
        Avoids_d I (e ω) X := by
  obtain_dep ⟨_,seq⟩ := hc.hasCofinalSequence
  have lim := seq.isLimitOrdinal
  have cc := Definable.chain Z _ chain hw it γ D V hd hv
  have pr := ccc_proper_l (it.1.stages γ D V hd hv).order Z hw cc
  obtainₛ W,prod := ⟪ω × ω⟫ using pairs
  obtainₛ i,hi := ⟪idₛ(ω)⟫ using pairs
  have size : M.CardinalLessOrEqual pairs ω ω := ⟨i,hi.1⟩
  have count := ZF.countable_product_l pairs zf hw size size prod
  obtain_dep ⟨ez,e,chk,full,inj,nat,read⟩ :=
    read_with_cover Z hw count it.1 (finite_domains Z hw it.2.1) pr
      (bounded_limit_of_large Z hc large) hd hv gen
  have square := image_product_l (hEN := ez.1) (hPN := KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
    e inj full prod
  refine ⟨ez,e,chk,full,inj,nat,?_⟩
  intro I ν μ X cof lt small family
  obtain_dep ⟨α,B,R,ha,hb,hr,j,h,old⟩ :=
    common_prefix Z it.1 lim.1 hd hv gen ez e chk full inj (W := W) (by
      intro x hx
      obtain_dep ⟨a,P,L,r,aγ,ap,al,_,nr,val⟩ := read x hx
      exact ⟨a,P,L,r,aγ,ap,al,nr,val⟩) cof lt small
      (fun x hx => graph_sub ez square (family x hx))
  obtain_dep ⟨g,fn,all⟩ := avoids_prefix Z hw it lim ha hb hr hd hv gen ez h nat
  refine ⟨g,fn,?_⟩
  intro f hf
  obtain ⟨y,rfl⟩ := old f hf
  exact all y (family _ hf)

end EventuallyDifferent
end InfinitaryCombinatorics.CountableSupport
