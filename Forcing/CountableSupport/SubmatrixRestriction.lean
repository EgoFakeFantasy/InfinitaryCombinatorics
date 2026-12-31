import SubmatrixTest
import SubmatrixTrace

/-! Restriction of strong forcing witnesses to the trace of a single closure operation. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Submatrix
open Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

variable {A' B' R' V' C' D' P' Q' S' T' F' G' X' Y' N' : M.Domain}
variable (ψ : BinarySchema 1)

variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M) in
set_predicate RestrictionLaw_d / restrictionLaw_m () bound in M using I, hE, ψ :=
  ⟪∀ w ν D V b N L c a, Formula.satisfies_isOmega_iff(w) →
    Formula.satisfies_isInfiniteCardinal_iff(w,ν) →
    cond_order_sat_l(D,V,D) → ccc_sat_l(ν,D,V,D) → b ∈ D →
    Formula.satisfies_cardinalLessOrEqual_iff(N,ν) →
    Formula.satisfies_cardinalLessOrEqual_iff(L,ν) → check_sat_l(b,c,a) →
    ∃ P Q T, Pool_d(ν,b,D,N,P) ∧ Pool_d(ν,b,D,L,Q) ∧ Test_d(D,V,a,P,Q,T) ∧
      ∀ S E, Cones.cob_sat_l(P,Q,T,S,E) →
      ∃ F, Rule_d(ν,F) ∧ ∀ H, Stable_d(ν,F,H) → b ∈ H →
        ∃ B R X U W, Trace_d(D,H,B) ∧ Trace_d(S,H,X) ∧
          RegularPart_d(ν,D,V,B,R) ∧ Trace_d(P,H,U) ∧ Trace_d(Q,H,W) ∧
          Pool_d(ν,b,B,N,U) ∧ Pool_d(ν,b,B,L,W) ∧ Test_d(B,R,a,U,W,T) ∧
          Cones.cob_sat_l(U,W,T,X,E)⟫

noncomputable def restriction : Sentence :=
  ⟨restrictionLaw_m ψ,restrictionLaw_m_freeClosed _⟩

/-- A theorem scheme over absolute relations on two subsets of
small ground sets. The left and right stocks, cone and forcing
are cut by the very same H. The parameter can be any checked set. -/
theoremₛ derives_restriction (abs : Absolute.{0} ψ.code.erase) :
    Derives ZFC (restriction ψ) := by
  apply Values.derive_on_countable_grounds
  intro M C enum surj η
  apply (restrictionLaw_sat_l ψ (pairing C) C.1 η).mpr
  intro w ν D V b N L c a hw inf O cc hb sn sl ca
  obtain_dep ⟨P,p⟩ := pool C hb ν N
  obtain_dep ⟨Q,q⟩ := pool C hb ν L
  obtain_dep ⟨T,code⟩ := test C ψ D V a P Q
  refine ⟨P,Q,T,p,q,code,fun S E cone => ?_⟩
  obtain_dep ⟨F,r,rule⟩ := part_rule C hw inf O cc hb sn sl p q cone
  refine ⟨F,r,fun H stable bh => ?_⟩
  obtain_dep ⟨B,tr⟩ := trace C D H
  obtain_dep ⟨X,xs⟩ := trace C S H
  obtain_dep ⟨R,U,W,reg,pp,qq,u,v,sm⟩ := rule H stable B X tr xs
  have bb := (tr b).mpr ⟨hb,bh⟩
  have na := check_name_l M (check_range_l M (ZFC.models_zf_l C)) bb ca
  refine ⟨B,R,X,U,W,tr,xs,reg,pp,qq,u,v,?_,sm⟩
  exact restrict_test C enum surj reg.2.1 O reg.2.2.2 abs na
    (fun x hx => ⟨((pp x).mp hx).1,simple_name C bb ((u x).mp hx).1⟩)
    (fun y hy => ⟨((qq y).mp hy).1,simple_name C bb ((v y).mp hy).1⟩) code

theoremₛ derives_bounded_restriction (h : Formula.IsDelta0 ψ.code.erase) :
    Derives ZFC (restriction ψ) :=
  derives_restriction ψ (bounded h)

end Submatrix
end InfinitaryCombinatorics.CountableSupport
