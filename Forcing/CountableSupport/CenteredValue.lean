import CenteredLaw
import WeakValue

/-! From σ-centered initial segments to cov(𝒩) = ℵ₁ over CH. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Centered
open Bounding
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j o α β δ γ κ τ σ θ ν ρ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

variable (J : kpair_convention_l.Interpretation M) in
set_predicate CoverOne_d / coverOne_m () bound in M using J :=
  ⟪∃ w k P, Formula.satisfies_isOmega_iff(w) ∧ hartogs_sat_l(k,w) ∧
    Formula.satisfies_isPowerSet_iff(P,w) ∧ CantorMass.cov_sat_l(w,P,k)⟫

noncomputable def coverOne : Sentence := ⟨coverOne_m,coverOne_m_freeClosed⟩

variable {Ω : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D Ω

/-- The final row uses properness for reading small supports and
preserving the first uncountable cardinal. Its earlier rows supply
the geometric codes. -/
theoremₛ small_cover (ground : GroundCH_d pairs w κ γ P)
    (sys : Row_system_d pairs δ F K b) (supp : Row_system_supp_d pairs false w F)
    (hd : ent γ D F) (hv : ent γ V K) (pr : Proper_d pairs w D V D)
    (pieces : ∀ α, M.mem α γ → ∀ B R, ent α B F → ent α R K → Sigma_d pairs w B R)
    (gen : Generic_d M D V D Ω) (η : Env (later) 0) :
    Formula.satisfies η coverOne.formula := by
  obtain ⟨hw,one,two,power,ch⟩ := ground
  obtain ⟨wk,kc,_,_,reg⟩ := successor_facts Z hw one two
  have large := two.1.transitive κ kc w wk
  have row := sys.stages γ D V hd hv
  obtain_dep ⟨p,hp⟩ := gen.inhabited
  have gb := gen.upward p b hp row.base (row.top p (gen.proper p hp).1)
  obtain_dep ⟨ez,e,chk,all,inj,nat,first,_⟩ := proper_extension_l row.order Z gen hw pr gb one
  obtain_dep ⟨B,blocks,⟨E,names⟩⟩ := Mad.Blocks.space Z hw
  obtain_dep ⟨Y,stock⟩ := ZF.exists_functionSpace zf pairs w w
  obtain_dep ⟨j,hj⟩ := Narrow.relation_size Z hw power ch (A := Y) (by
    intro g hg
    have fn := (stock g).mp hg
    exact ⟨fn.1.1,fun _ _ ix => ⟨fn.input_mem_of_pairMember ix,fn.output_mem_of_pairMember ix⟩⟩)
  have tests := covered Z ez e inj all nat stock names fun _ sub =>
    predict_limit Z hw sys (finite_domains Z hw supp) pr
      (bounded_limit_of_large Z reg large) two.1 hd hv pieces gen ez e chk nat blocks names sub
  obtain_dep ⟨Q,py⟩ := ZF.exists_powerSet (ZFC.models_zf_l ez) (e w)
  obtain_dep ⟨A,size,cov⟩ := tests Q (e κ) py first.1 ⟨e j,image_injection_l e inj all hj⟩
  exact (coverOne_sat_l (pairing ez) ez.1 η).mpr
    ⟨e w,e κ,Q,nat,first,py,CantorMass.cover_one ez nat py first size cov⟩

end Centered
end InfinitaryCombinatorics.CountableSupport
