import Formalizations.MeetingMADNegativeInner.FiniteRamseyBasics
import Formalizations.MeetingMADNegativeInner.PositiveRamseyReceiver

/-! Pair selectivity implies actual diagonal intersection of an internally
countably indexed family; no abstract P-point or external sequence is assumed. -/
namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable {w U F : M.Domain}

theoremₛ selective_diagonal (hw : M.IsOmega w)
    (uf : FilterZF.Maximal_d (ℳ := M) w U)
    (free : ∀ V, M.mem V U → ¬ Finite_d pairs w V)
    (select : ∀ R, ∃ H, M.mem H U ∧ HomPair_d M R H)
    (fn : M.IsSetFunctionFromTo pairs F w U) :
    ∃ H, M.mem H U ∧ ∀ x, M.mem x H → ∀ y, M.mem y H →
      M.mem x y → ∀ V, Entry_d M x V F → M.mem y V := by
  obtain_dep ⟨P,prod⟩ := ZF.exists_cartesianProduct zf pairs w w
  obtainₛ R,law := ⟪p ∈ P | ∃ x y V,
    kpair_sat_l(p,x,y) ∧ entry_sat_l(x,V,F) ∧ y ∈ V⟫
  have edge x y (hx : M.mem x w) (hy : M.mem y w) :
      Entry_d M x y R ↔ ∃ V, Entry_d M x V F ∧ M.mem y V := by
    constructor
    · rintro ⟨p,pair,pr⟩
      obtain_dep ⟨a,b,V,ab,aV,bV⟩ := ((law p).mp pr).2
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair ab
      exact ⟨V,aV,bV⟩
    · rintro ⟨V,xV,yV⟩
      obtain_dep ⟨p,pair⟩ := (pairs).total x y
      exact ⟨p,pair,(law p).mpr ⟨(prod p).mpr ⟨x,hx,y,hy,pair⟩,x,y,V,pair,xV,yV⟩⟩
  obtain_dep ⟨H,hH,hom⟩ := select R
  have hwH := uf.1.1 H hH
  rcases hom with good | bad
  · refine ⟨H,hH,fun x hx y hy xy V xV => ?_⟩
    obtain_dep ⟨T,xT,yT⟩ := (edge x y (hwH x hx) (hwH y hy)).mp
      (good x hx y hy xy)
    exact (fn.1.2 x T V xT xV) ▸ yT
  · obtain_dep ⟨x,hx⟩ := uf.2.1 H hH
    obtain_dep ⟨V,hV,xV⟩ := fn.2.2 x (hwH x hx)
    obtain_dep ⟨D,hD,dH,dV⟩ := uf.1.2.2.2 H V hH hV
    obtain_dep ⟨y,hy,xy⟩ := free_member_cofinal Z hw uf free hD (hwH x hx)
    exact (bad x hx y (dH y hy) xy ((edge x y (hwH x hx) (hwH y (dH y hy))).mpr
      ⟨V,xV,dV y hy⟩)).elim

#print axioms selective_diagonal
end Formalizations.MeetingMADNegativeInner
