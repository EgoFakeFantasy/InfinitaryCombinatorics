import Formalizations.UniversalNull.AdjointSection
import Formalizations.UniversalNull.DenseRates
import Formalizations.UniversalNull.FaRestriction

/-! Lift and restrict specified charges along an adjoint section, retaining agreement on each principal class. -/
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
open Forest Insertion
variable (od : Cond_order_d M D V D) (oc : Cond_order_d M C S C)
    (pr : Projection_d pairs C S D V f)
    {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω)
open Samples Samples.Pricing
variable (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
local_alias "atD" => extension_l M zf D V D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
variable (sec : Section_d pairs C S D V f L)

include hw od oc pr hb top sec in
theoremₛ lift_rating (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (fa : Fa_d pairs w D V b C S f) (rate : Rating_d pairs w D V H) :
    ∃ K, Rating_d pairs w C S K ∧
      ∀ i p r s, ent i p L → ent i r H → ent p s K → ValueEq_d M r s := by
  obtain_dep ⟨B,T,z,g,reg,base,pg,law⟩ := rate
  obtain_dep ⟨A,R,F,U,j,ro,big,emb,pj,agree⟩ :=
    lift_order_price Z hw od oc pr hb top enum onto fa reg base pg
  obtain_dep ⟨K,rating,out⟩ := condition_rates Z oc ro big pj
  refine ⟨K,rating,?_⟩
  intro i p r s ip ir ps
  obtain_dep ⟨_,X,px,xr⟩ := (law _ _).mp ir
  obtain_dep ⟨Y,hy,xy⟩ := emb.1.function.2.2 _ ((reg.1 X).mpr px.1)
  have py := section_principal Z od pr sec ip px ((ro.1 _).mp hy) ((emb.2.1 _ _).mp xy).2
  exact agree _ _ _ _ xy xr ((out _ _ _ py).mp ps)

include od oc pr sec in
theoremₛ restrict_rating (rate : Rating_d pairs w C S K) :
    ∃ H, Rating_d pairs w D V H ∧ ∀ i p, ent i p L → ∀ r, ent i r H ↔ ent p r K := by
  obtain_dep ⟨A,R,z,j,ro,big,pj,law⟩ := rate
  obtain_dep ⟨U,⟨B,T,F,reg,base,emb⟩,_,_⟩ := complete_coordinate Z oc od pr ro big
  obtain_dep ⟨g,pg,comp⟩ :=
    restrict_price Z base.toBoolean_d big.toBoolean_d emb.1.toBh_d emb.2.2.1 pj
  obtain_dep ⟨H,rating,out⟩ := condition_rates Z od reg base pg
  obtain_dep ⟨a,fa,table⟩ := principal_table Z od reg
  refine ⟨H,rating,?_⟩
  intro i p ip r
  obtain_dep ⟨X,hx,ix⟩ := fa.2.2 _ (sec.1.input_mem_of_pairMember ip)
  obtain_dep ⟨Y,hy,xy⟩ := emb.1.function.2.2 _ hx
  have py := section_principal Z od pr sec ip (table _ _ ix) ((ro.1 _).mp hy) ((emb.2.1 _ _).mp xy).2
  refine (out _ _ _ (table _ _ ix)).trans ((comp _ _).trans (Iff.trans ?_ (rate_at Z law py r).symm))
  refine ⟨?_,fun yr => ⟨Y,xy,yr⟩⟩
  rintro ⟨y,fy,yr⟩
  exact emb.1.function.1.2 _ _ _ fy xy ▸ yr

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
