import Formalizations.UniversalNull.RegraphAlgebra
import Formalizations.UniversalNull.ProductStage

/-! Choose the product with the shared empty zero and the actual relation graph, retaining the two tilings and both column maps. -/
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
variable {Φ Ψ Θ R₁ z₁ R₂ : M.Domain}
variable (law : ∀ x y, ent x y H ↔ ent x y R₂)

include law in
theoremₛ regraph_product_column (val : ProductColumn_d pairs A R z C S B H o E F j h α Φ) :
    ProductColumn_d pairs A R z C S B R₂ o E F j h α Φ := by
  obtain ⟨col,hom,_,pr,sec,read⟩ := val
  have eh := regraph_embedding Z law hom
  have cl : ColumnMap_d pairs A R z B R₂ o j h := by
    simpa only [ColumnMap_d,law] using col
  exact ⟨cl,eh,⟨cl.1,eh.zero,fun _ _ _ _ p q => (cl.2.2.1 _ _ _ _ p q).mp,eh.neg⟩,pr,sec,read⟩

include law in
theoremₛ regraph_product
    (stage : ProductStage_d pairs P W A R z C S f A₁ R₁ z₁ Q N k X T j l B H o E F Ψ h α Φ g β G) :
    ProductStage_d pairs P W A R z C S f A₁ R₁ z₁ Q N k X T j l B R₂ o E F Ψ h α Φ g β G := by
  obtain ⟨grid,co,pr,pg,⟨reg,alg,pos,leg⟩,col,other,low,dense,meets⟩ := stage
  have ro : Regular_d M X T B R₂ o := ⟨reg.1,reg.2.1,fun x y =>
    (law x y).symm.trans (reg.2.2 _ _)⟩
  refine ⟨grid,co,pr,pg,⟨ro,regraph_algebra Z law alg,?_,leg⟩,
    regraph_product_column Z law col,regraph_product_column Z law other,low,?_,?_⟩
  · simpa only [PositivePart_d,law] using pos
  · simpa only [DenseTiles_d,same_meet Z law,law] using dense
  simpa only [DenseMeets_d,same_meet Z law] using meets

theoremₛ ordered_product (left : Projection_d pairs C S P W f) (side : Projection_d pairs Q N P W k)
    (alg : Cba_d pairs A R z) (part : PositivePart_d M A R z C S)
    (qbase : Cba_d pairs A₁ R₁ z₁) (qpos : PositivePart_d M A₁ R₁ z₁ Q N)
    (sec : Section_d pairs C S P W f I) (sct : Section_d pairs Q N P W k K)
    (op : Cond_order_d M P W P) (empty : ∀ x, ¬ M.mem x z) :
    ∃ X T j l B H E F Ψ h α Φ g β G, M.IsSetRelation pairs H ∧
      ProductStage_d pairs P W A R z C S f A₁ R₁ z₁ Q N k X T j l B H z E F Ψ h α Φ g β G := by
  obtain_dep ⟨X,T,j,l,B,H,o,E,F,Ψ,h,α,Φ,g,β,G,stage⟩ :=
    product_stage Z left side alg part qbase qpos sec sct op
  have reg := stage.2.2.2.2.1.1
  obtain rfl := Z.1.eq_of_same_members z o fun x => iff_of_false (empty x) (reg.2.1 x)
  obtainₛ V,graph,order := ⟪x,y ∈ B | x ⊆ y⟫ using pairs
  exact ⟨X,T,j,l,B,V,E,F,Ψ,h,α,Φ,g,β,G,graph.1,
    regraph_product Z (fun x y => (reg.2.2 x y).trans (order _ _).symm) stage⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
