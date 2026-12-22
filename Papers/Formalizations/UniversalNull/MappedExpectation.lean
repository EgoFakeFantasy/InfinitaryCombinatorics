import Formalizations.UniversalNull.MappedMeans
import Formalizations.UniversalNull.ExpectedSections
import Formalizations.UniversalNull.QuotientRatings

/-! Pull an arbitrary expected value back across the marginal, even on the old incomplete algebras. The result keeps the same real code. -/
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
open Forest Insertion Samples Samples.Pricing Samples.Mesh Samples.Average Samples.Disintegration Birth BooleanZF RandomInput
variable (op : OrderedOpens_d M E z)
    (emb : Bh_d pairs B S z A E z L)
    (rel : ∀ X X', ent X X' L → ∀ c, M.mem c X' → ∃ t, M.mem t X ∧ ent c t q)
    (ag : ProjectedDigits_d M w T U h q)
    (ba : Boolean_d pairs B S z)
    (cost : Charge_d pairs w B S z σ) (paid : Charge_d pairs w A E z τ)
    (margin : Marginal_d M L σ τ)
    (available : ∀ J G, Panel_d pairs B S z J G → ∃ f, Column_d pairs w J G T x f)

include hw op emb rel ag ba cost paid margin available in
theoremₛ mapped_expectation (xy : ent x y h) (est : Expected_d pairs w A E z τ U y r) :
    Expected_d pairs w B S z σ T x r := by
  obtain_dep ⟨hr,J,I,N,F,g,s,pan,tr,uf,agree,col,ms,rs⟩ := est
  obtain_dep ⟨G,pg,lift⟩ := project_panel_finite Z pan ba emb
  obtain_dep ⟨f,cf⟩ := available _ _ pg
  obtain_dep ⟨t,mt⟩ := mean_exists Z hw tr cf.1
  have ts := mapped_means Z hw op emb rel ag pan pg lift tr uf xy cf col mt ms
  refine ⟨hr,J,I,N,G,f,t,pg,tr,uf,?_,cf,mt,value_agreement Z hr
    (mean_real Z hw tr col.1 ms) (mean_real Z hw tr cf.1 mt) rs ⟨ts.2,ts.1⟩ hw⟩
  intro X hx a xa
  obtain_dep ⟨Y,hy,xy⟩ := emb.function.2.2 _ hx
  obtain_dep ⟨b,_,yb⟩ := paid.1.choose_spec.2.2.2 _ hy
  obtain_dep ⟨d,ld,bd⟩ := agree _ hy _ yb
  obtain_dep ⟨_,_,_,fp,lim⟩ := limits_exist Z hw uf B G
  obtain_dep ⟨c,_,xc⟩ := fp.2.2 _ hx
  have lc := lim _ _ xc
  obtain rfl := same_limit Z hw tr uf lc ld (fun j hj => lift _ hj _ _ xy)
  exact ⟨_,lc,value_agreement Z (cost.2.1 _ _ xa).1 (paid.2.1 _ _ yb).1 (real_limit Z hw tr uf lc)
    (margin _ _ _ _ xy xa yb) bd hw⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
