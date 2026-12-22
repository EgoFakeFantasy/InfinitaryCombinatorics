import Formalizations.UniversalNull.ReflectEvents
import Formalizations.UniversalNull.QuotientRatings

/-! A finite part of the prescription graph can be priced in one earlier quotient. Two entries suffice to prove independence of the representative. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open Forest Insertion Samples
open Samples.Pricing Samples.Disintegration Birth Samples.Average Samples.Mesh

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate CapturedRates_d / capturedRates_m (w D V E) in M using I₀ :=
  ⟪∃ C S H h, cond_order_sat_l(C,S,C) ∧ rating_sat_l(w,C,S,H) ∧
    Formula.satisfies_isFunctionFromTo_iff(h,C,D) ∧
    (∀ p q x y, entry_sat_l(p,x,h) → entry_sat_l(q,y,h) → entry_sat_l(p,q,S) →
      entry_sat_l(x,y,V)) ∧
    (∀ p q x y, entry_sat_l(p,x,h) → entry_sat_l(q,y,h) → cmp_sat_l(D,V,D,x,y) →
      cmp_sat_l(C,S,C,p,q)) ∧
    ∀ x r, entry_sat_l(x,r,E) → ∃ p s, entry_sat_l(p,x,h) ∧
      entry_sat_l(p,s,H) ∧ valueEq_sat_l(r,s)⟫
end

variable (od : Cond_order_d M D V D)
    (unitG : ∀ x r, ent x r G → UnitReal_d pairs w r)
    (cap : ∀ E, fin E → M.MemberSubset E G → CapturedRates_d pairs w D V E)

include hw od unitG cap in
theoremₛ agree_event (xr : ent x r G) (ys : ent y s G)
    (ax : Rpr_d D V D x X) (ay : Rpr_d D V D y X) : ValueEq_d M r s := by
  obtain_dep ⟨u,ux,ug⟩ := xr
  obtain_dep ⟨v,vy,vg⟩ := ys
  obtainₛ E,both := ⟪{u,v}⟫
  have eg : M.MemberSubset E G := by
    intro m hm
    rcases (both _).mp hm with rfl | rfl
    · exact ug
    exact vg
  obtain_dep ⟨C,S,H,h,_,rate,fh,mon,cmp,hit⟩ := cap E (Guardrail.finite_pair Z hw both) eg
  obtain_dep ⟨p,a,px,pa,ra⟩ := hit x r ⟨u,ux,(both _).mpr (.inl rfl)⟩
  obtain_dep ⟨q,b,qy,qb,sb⟩ := hit y s ⟨v,vy,(both _).mpr (.inr rfl)⟩
  obtain rfl := equal_rates Z od fh mon cmp rate px qy ax ay pa qb
  exact value_agreement Z (unitG _ _ ⟨u,ux,ug⟩) (rating_real Z rate pa) (unitG _ _ ⟨v,vy,vg⟩)
    ra ⟨sb.2,sb.1⟩ hw

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
