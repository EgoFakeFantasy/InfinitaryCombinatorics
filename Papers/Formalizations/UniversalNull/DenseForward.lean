import Formalizations.UniversalNull.DenseRates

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

variable (oc : Cond_order_d M C S C) (od : Cond_order_d M D V D) (map : Dmap_d C S C D V D F)

include oc od map in
theoremₛ push_rating (rate : Rating_d pairs w C S H) :
    ∃ K, Rating_d pairs w D V K ∧ ∀ p q, ent p q F → ∀ r, ent p r H ↔ ent q r K := by
  obtain_dep ⟨A,R,z,f,ro,alg,pf,law⟩ := rate
  obtain_dep ⟨B,T,b,fam,empty,ord,big⟩ := ropen_completion_l zf od
  have reg : Regular_d M D V B T b := ⟨fam,empty,ord⟩
  obtain_dep ⟨h,bij,op,read⟩ := dense_isomorphism Z oc od map ro reg
  obtainₛ g,inv,rev := ⟪invₛ(h)⟫ via bij
  obtain_dep ⟨j,pj,carry⟩ := carry_probability Z alg big inv (fun _ _ _ _ px qy =>
    (op _ _ _ _ ((rev _ _).mp px) ((rev _ _).mp qy)).symm) pf
  obtain_dep ⟨K,rating,out⟩ := condition_rates Z od reg big pj
  obtain_dep ⟨a,fa,pr⟩ := principal_table Z od reg
  refine ⟨K,rating,?_⟩
  intro p q pq r
  obtain_dep ⟨X,hx,qx⟩ := fa.2.2 _ (map.domain _ _ pq).2.1
  obtain_dep ⟨Y,hy,xy⟩ := bij.1.1.2.2 _ hx
  have px := pull_principal Z od map pq (pr _ _ qx) ((ro.1 _).mp hy) ((read _ _).mp xy).2
  exact (rate_at Z law px r).trans ((carry _ _ ((rev _ _).mpr xy) r).trans
    (out _ _ _ (pr _ _ qx)).symm)

include oc od in
theoremₛ compare_dense {P' S' : M.Domain} (small : Cond_order_d M P' S' P')
    (map' : Dmap_d P' S' P' C S C G) (map'' : Dmap_d P' S' P' D V D I)
    (rate : Rating_d pairs w C S H) :
    ∃ K, Rating_d pairs w D V K ∧ ∀ p x y, ent p x G → ent p y I →
      ∀ r, ent x r H ↔ ent y r K := by
  obtain_dep ⟨L,price,left⟩ := pull_rating Z small oc map' rate
  obtain_dep ⟨K,target,right⟩ := push_rating Z small od map'' price
  exact ⟨K,target,fun _ _ _ px py r => (left _ _ px r).symm.trans (right _ _ py r)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
