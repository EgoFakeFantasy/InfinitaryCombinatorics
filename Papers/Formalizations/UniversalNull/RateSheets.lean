import Formalizations.UniversalNull.DirectedState

/-! Transport a state table H through a stage map J on surviving points only. The extended rating may have new real codes. -/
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
variable (M : Structure.{u})
set_predicate RateSheet_d / rateSheet_m (J H G) in M :=
  ⟪∀ x r, entry_sat_l(x,r,G) ↔ ∃ p, entry_sat_l(p,x,J) ∧ entry_sat_l(p,r,H)⟫
set_predicate SheetExtends_d / sheetExtends_m (J H L K) in M :=
  ⟪∀ p x r, entry_sat_l(p,x,J) → entry_sat_l(p,r,H) →
    ∃ q s, entry_sat_l(q,x,L) ∧ entry_sat_l(q,s,K) ∧ valueEq_sat_l(r,s)⟫
end

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate RatesFrom_d / ratesFrom_m (w D V J H) in M using I₀ :=
  ⟪(∀ p r, entry_sat_l(p,r,H) → unitReal_sat_l(w,r)) ∧
    ∃ C S K h, cond_order_sat_l(C,S,C) ∧ rating_sat_l(w,C,S,K) ∧
    Formula.satisfies_isFunctionFromTo_iff(h,C,D) ∧
    (∀ p q x y, entry_sat_l(p,x,h) → entry_sat_l(q,y,h) → entry_sat_l(p,q,S) →
      entry_sat_l(x,y,V)) ∧
    (∀ p q x y, entry_sat_l(p,x,h) → entry_sat_l(q,y,h) → cmp_sat_l(D,V,D,x,y) →
      cmp_sat_l(C,S,C,p,q)) ∧
    ∀ p x r, entry_sat_l(p,x,J) → entry_sat_l(p,r,H) → entry_sat_l(p,x,h) ∧
      ∃ s, entry_sat_l(p,s,K) ∧ valueEq_sat_l(r,s)⟫

theoremₛ sheet_capture (src : RatesFrom_d pairs w D V J H) (sheet : RateSheet_d M J H G) :
    CapturedRates_d pairs w D V G := by
  obtain_dep ⟨_,C,S,K,h,oc,rate,fh,mon,cmp,hit⟩ := src
  refine ⟨C,S,K,h,oc,rate,fh,mon,cmp,?_⟩
  intro x r xr
  obtain_dep ⟨p,px,pr⟩ := (sheet _ _).mp xr
  obtain_dep ⟨px',s,ps,rs⟩ := hit _ _ _ px pr
  exact ⟨p,s,px',ps,rs⟩

theoremₛ sheet_continue (comp : SheetExtends_d M J H L K)
    (a : RateSheet_d M J H A) (b : RateSheet_d M L K B) : Continues_d M A B := by
  intro x r xr
  obtain_dep ⟨p,px,pr⟩ := (a _ _).mp xr
  obtain_dep ⟨q,s,qx,qs,rs⟩ := comp _ _ _ px pr
  exact ⟨s,(b _ _).mpr ⟨q,qx,qs⟩,rs⟩

theoremₛ make_sheet (src : RatesFrom_d pairs w D V J H)
    (space : M.IsFunctionSpace pairs P w w) (pr : prod Q D P) :
    ∃ G, M.MemberSubset G Q ∧ RateSheet_d M J H G := by
  obtainₛ G,cut := ⟪u ∈ Q | ∃ p x r, kpair_sat_l(u,x,r) ∧ entry_sat_l(p,x,J) ∧
    entry_sat_l(p,r,H)⟫
  refine ⟨G,fun _ h => ((cut _).mp h).1,?_⟩
  intro x r
  constructor
  · rintro ⟨u,key,ug⟩
    obtain_dep ⟨_,p,y,s,pair,py,ps⟩ := (cut _).mp ug
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M key pair
    exact ⟨p,py,ps⟩
  rintro ⟨p,px,ps⟩
  obtain_dep ⟨real,_,_,_,_,_,_,fh,_,_,hit⟩ := src
  obtain_dep ⟨u,key⟩ := (pairs).total x r
  have hx := fh.output_mem_of_pairMember (hit _ _ _ px ps).1
  have hr := (space _).mpr (real _ _ ps).1
  exact ⟨u,key,(cut _).mpr ⟨(pr _).mpr ⟨x,hx,r,hr,key⟩,p,x,r,key,px,ps⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
