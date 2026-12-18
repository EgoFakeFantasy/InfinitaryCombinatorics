import SlalomSize
import SacksProperty
import ChainResult

/-! A small pointwise localizing family after iterations with the Sacks property. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Narrow
variable {w θ U Q O I z d l h g c κ A L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f t P W γ δ α : M.Domain}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate TraceOne_d / traceOne_m () bound in M using I :=
  ⟪∃ w k h Y, Formula.satisfies_isOmega_iff(w) ∧ hartogs_sat_l(k,w) ∧ budget_sat_l(w,h) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(Y,k) ∧
    (∀ s ∈ Y, ∃ a, positive_sat_l(w,a) ∧ fits_sat_l(w,a,h,s)) ∧ traces_sat_l(w,Y)⟫

noncomputable def traceOne : Sentence := ⟨traceOne_m,traceOne_m_freeClosed⟩

/-- The reservoir for a fixed width has size at most the old
continuum. Under CH and properness its image therefore has size at
most the new first uncountable cardinal. -/
theoremₛ old_slaloms (θ₀ : UnarySchema 2) (spec : Definable.IsProper.{u} θ₀)
    (keep : Derives ZFC (sacks θ₀)) : Definable.Result.{u} θ₀ traceOne true := by
  intro G z _ _ ω k c P δ b F K D V ch it hd hv U gen η
  obtain ⟨hw,one,_,py,card⟩ := ch
  obtain_dep ⟨h,width,_⟩ := successor_width z hw
  obtain_dep ⟨Y,stock⟩ := reservoir z ω h
  obtain_dep ⟨j,hj⟩ := relation_size z hw py card (A := Y) (by
    intro s hs
    obtain_dep ⟨a,_,fit⟩ := (stock s).mp hs
    exact fit.1)
  have row := it.1.stages c D V hd hv
  obtain ⟨rule,pr⟩ := rules z hw (Definable.factor z θ₀ spec (Definable.nilEnv ω))
  have properRow := row_iteration_proper_l z hw rule pr it c D V hd hv
  obtain_dep ⟨p,gp⟩ := gen.inhabited
  have gb := gen.upward p b gp row.base (row.top p (gen.proper p gp).1)
  obtain_dep ⟨ez,e,chk,all,inj,nat,first,_⟩ :=
    proper_extension_l row.order z gen hw properRow gb one
  obtain_dep ⟨_,f,cf,good⟩ := preserves_sacks z θ₀ keep hw ⟨h,width,stock⟩ it hd hv gen
  have eq : f = e := by
    funext t
    obtain_dep ⟨s,cs,_⟩ := zf_check_l G (ZFC.models_zf_l z) row.base t
    exact qval_unique_l (cf t s cs) (chk t s cs)
  subst f
  refine (traceOne_sat_l (pairing ez) ez.1 η).mpr
    ⟨e ω,e k,e h,e Y,nat,first,image_budget z ez e inj all width,
      ⟨e j,image_injection_l e inj all hj⟩,?_,good⟩
  intro t ht
  obtain ⟨s,hs,rfl⟩ := (all Y t).mp ht
  obtain_dep ⟨a,fa,fit⟩ := (stock s).mp hs
  exact ⟨e a,image_positive z ez e inj all fa,image_fits z ez e inj all fit⟩

end Narrow

end InfinitaryCombinatorics.CountableSupport
