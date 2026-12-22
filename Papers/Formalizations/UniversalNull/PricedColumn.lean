import Formalizations.UniversalNull.ColumnPrices
import Formalizations.UniversalNull.LegPaths

/-! Both the relative and absolute price statements for the chosen column, without a change of embedding. -/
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
open Forest Insertion Samples BooleanZF Compression Support
variable (base : Cba_d pairs K L o) (part : PositivePart_d M K L o D V)
    (oc : Cond_order_d M C S C) (pr : Projection_d pairs C S D V f)
    (reg : Regular_d M C S A R z) (alg : Cba_d pairs A R z)
    (col : ColumnMap_d pairs K L o A R z f F)
    (completed : Completed_d pairs C D V f z A R X)
    (stage : OpenPart_d pairs C S A R z U T h)
    (pg : Projection_d pairs U T D V g) (sec : Section_d pairs U T D V g I)
    (read : ∀ x y, ent x y I ↔ M.mem x D ∧ ent x y F)
open Samples.Pricing
variable (lo : PositiveCarrier_d pairs K L o D V b) (hom : Cbh_d pairs K L o A R z F)

include base oc pr reg alg col lo in
theoremₛ actual_column :
    ∃ X, Completed_d pairs C D V f z A R X ∧ Image_d M A f X ∧
      Old_d pairs A R z X ∧ ExactImage_d M K F X := by
  have od := part_order Z base (fun _ h => h) lo.1
  obtain_dep ⟨X,cp,im,old⟩ := complete_coordinate Z oc od pr reg alg
  have eq := column_range Z base lo.1 pr reg col cp
  exact ⟨X,cp,im,old,fun y => (eq y).trans
    ⟨fun ⟨x,xy⟩ => ⟨x,col.1.1.input_mem_of_pairMember xy,xy⟩,fun ⟨x,_,xy⟩ => ⟨x,xy⟩⟩⟩

include hw base oc pr reg alg col lo hom in
theoremₛ priced_column (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (paid : Fa_d pairs w D V b C S f) :
    PaidLeg_d pairs w K L o A R z F ∧ ExtendsPrices_d pairs w K L o A R z F := by
  have od := part_order Z base (fun _ h => h) lo.1
  obtain_dep ⟨X,cp,_,_,img⟩ := actual_column Z base oc pr reg alg col lo
  have eq y : M.mem y X ↔ ∃ x, ent x y F := (img y).trans
    ⟨fun ⟨x,_,xy⟩ => ⟨x,xy⟩,fun ⟨x,xy⟩ => ⟨x,hom.function.input_mem_of_pairMember xy,xy⟩⟩
  have ext := column_prices Z hw enum onto od lo.2.2.1 lo.2.2.2 base alg reg hom col.1.2 eq cp paid
  obtain ⟨hb,n⟩ := (lo.1.1 _).mp lo.2.2.1
  obtain_dep ⟨t,ht,bt⟩ := hom.function.2.2 _ hb
  obtain_dep ⟨U,T,c,hi⟩ := positive_carrier Z alg (whole_old Z _ _ _)
    ⟨t,ht,fun e => n (col.1.2 _ _ _ (e ▸ bt) hom.zero)⟩
  obtain_dep ⟨h,st,dm⟩ := completion_points Z oc reg alg hi.1
  obtain_dep ⟨g,I,leg,r⟩ := closed_section Z base alg (whole_old Z K L o) (whole_old Z A R z)
    hom col.1.2 (fun _ _ xy _ => hom.function.output_mem_of_pairMember xy) lo.1 hi.1
  have co := principal_projection Z base pr col st leg.1 leg.2 r lo
  have fa := (fa_dense_upper Z od oc pr lo.2.2.1 lo.2.2.2 (open_part_order Z st)
    leg.1 dm st.2.2.2.1 co enum onto).mp paid
  exact ⟨⟨D,V,b,U,T,c,g,I,lo,hi,leg,r,fa⟩,ext⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
