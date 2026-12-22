import Formalizations.UniversalNull.ConditionRates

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

include Z od map in
theoremₛ pull_principal (pq : ent p q F) (pr : Rpr_d D V D q X)
    (op : Ropen_d C S C Y) (pull : Rpull_d C C F X Y) : Rpr_d C S C p Y := by
  refine ⟨op,(pull.read_l map pq).mpr pr.2.1,?_⟩
  intro U ou pu
  obtain_dep ⟨W,ow,get⟩ := map.ropen_image_l zf od ou
  exact (pull.order_l map od get pr.1 ow).mpr (pr.2.2 _ ow ((get.read_l map pq).mp pu))

include Z in
theoremₛ rate_at (law : ∀ p r, ent p r H ↔ M.mem p C ∧ ∃ X, Rpr_d C S C p X ∧ ent X r f)
    (pr : Rpr_d C S C p X) (r : M.Domain) : ent p r H ↔ ent X r f := by
  refine (law _ _).trans ⟨?_,fun xr => ⟨(pr.1.1 _ pr.2.1).1,X,pr,xr⟩⟩
  rintro ⟨_,Y,py,yr⟩
  exact py.unique_l zf pr ▸ yr

include oc od map in
theoremₛ pull_rating (rate : Rating_d pairs w D V H) :
    ∃ K, Rating_d pairs w C S K ∧ ∀ p q, ent p q F → ∀ r, ent p r K ↔ ent q r H := by
  obtain_dep ⟨B,T,b,g,reg,alg,pg,law⟩ := rate
  obtain_dep ⟨A,R,z,fam,empty,ord,big⟩ := ropen_completion_l zf oc
  have ro : Regular_d M C S A R z := ⟨fam,empty,ord⟩
  obtain_dep ⟨h,bij,op,read⟩ := dense_isomorphism Z oc od map ro reg
  obtain_dep ⟨f,pf,carry⟩ := carry_probability Z alg big bij op pg
  obtain_dep ⟨K,rating,out⟩ := condition_rates Z oc ro big pf
  obtain_dep ⟨a,fa,pr⟩ := principal_table Z od reg
  refine ⟨K,rating,?_⟩
  intro p q pq r
  obtain_dep ⟨X,hx,qx⟩ := fa.2.2 _ (map.domain _ _ pq).2.1
  obtain_dep ⟨Y,hy,xy⟩ := bij.1.1.2.2 _ hx
  have px := pull_principal Z od map pq (pr _ _ qx) ((fam _).mp hy) ((read _ _).mp xy).2
  exact (out _ _ _ px).trans (((carry _ _ xy r).symm).trans (rate_at Z law (pr _ _ qx) r).symm)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
