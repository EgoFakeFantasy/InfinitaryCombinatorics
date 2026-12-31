import Formalizations.UniversalNull.OpenPart
import Formalizations.UniversalNull.ColumnHom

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
variable {θ θ₀ θ₁ u₂ v₀ v₁ v₂ f₀ f₁ F₀ F₁ D₀ D₁ O₀ O₁ R₀ R₁ S₀ S₁ : M.Domain}
variable {Δ Γ Λ Φ Ψ Ξ Θ z₀ z₁ : M.Domain}
variable (stage : OpenPart_d pairs C S A R z U T F)

variable (oc : Cond_order_d M C S C) (pr : Projection_d pairs C S D V f)
    (sec : Section_d pairs C S D V f I)
    (small : BooleanZF.Cba_d pairs K L o) (part : PositivePart_d M K L o D V)
    (col : ColumnMap_d pairs K L o A R z f j)

include stage pr sec small part col in
theoremₛ principal_leg (px : ent p x I) (py : ent p y j) : Rpr_d C S C x y := by
  have hy := col.1.1.output_mem_of_pairMember py
  have openY := (stage.1.1 _).mp hy
  have hp := sec.1.input_mem_of_pairMember px
  have hx := sec.1.output_mem_of_pairMember px
  refine ⟨openY,(col.2.2.2 _ _ py _ _ (sec.2.1 _ _ px)).mpr
    (small.order.refl _ ((part.1 _).mp hp).1),?_⟩
  intro W ow xw q qy
  have hq := (openY.1 _ qy).1
  obtain_dep ⟨r,hr,qr⟩ := pr.1.2.2 _ hq
  have rp := (col.2.2.2 _ _ py _ _ qr).mp qy
  have qx := (sec.2.2 _ _ _ _ qr px).mpr ((part.2 _ _).mpr ⟨hr,hp,rp⟩)
  exact ow.2.1 _ _ hx ⟨hq,proper Z hq,qx⟩ xw

include stage oc pr sec small part in
theoremₛ complete_leg_column (comp : Composite_d M I F J) (fj : fn J D U) :
    ∃ j g, ColumnMap_d pairs K L o A R z f j ∧ BooleanZF.Cbh_d pairs K L o A R z j ∧
      (∀ p y, ent p y J → ent p y j) ∧ Projection_d pairs U T D V g ∧ Section_d pairs U T D V g J := by
  have od := part_order Z small (fun _ h => h) part
  obtain_dep ⟨B,W,reg,alg⟩ := open_part_empty Z stage od
  obtain_dep ⟨l,Y,emb⟩ := cylinder_in_model Z C S D V f B W z A R oc od pr reg stage.1 alg stage.2.1
  obtain_dep ⟨j,col⟩ := column_map Z small part reg pr stage.1 emb
  have hom := column_hom Z small part reg pr stage.1 alg emb col
  have lift p y (py : ent p y J) : ent p y j := by
    obtain_dep ⟨x,px,xy⟩ := (comp _ _).mp py
    obtain_dep ⟨v,_,pv⟩ := col.1.1.2.2 _ ((part.1 _).mp (fj.input_mem_of_pairMember py)).1
    obtain rfl := (stage.2.2.2.2 _ _ xy).unique_l zf (principal_leg Z stage pr sec small part col px pv)
    exact pv
  obtain_dep ⟨g,pg,s,_⟩ := part_adjunction Z small stage.2.1 part stage.2.2.1 hom col.1.2 fj lift
  exact ⟨j,g,col,hom,lift,pg,s⟩

include stage oc pr sec in
theoremₛ complete_leg (source : BooleanStage_d pairs D V) (comp : Composite_d M I F J) (fj : fn J D U) :
    ∃ g, Projection_d pairs U T D V g ∧ Section_d pairs U T D V g J := by
  obtain_dep ⟨_,_,_,small,part⟩ := source
  obtain_dep ⟨_,g,_,_,_,pg,s⟩ := complete_leg_column Z stage oc pr sec small part comp fj
  exact ⟨g,pg,s⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
