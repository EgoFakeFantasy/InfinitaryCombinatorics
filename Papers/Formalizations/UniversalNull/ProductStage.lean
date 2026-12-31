import Formalizations.UniversalNull.TiledProduct
import Formalizations.UniversalNull.DenseMeets

/-! Keep the actual projection functions for transporting actions and the two dense families needed by the state argument. -/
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
variable {Φ Ψ Λ Θ u₂ J₀ : M.Domain}
variable (left : Projection_d pairs C S P W f) (side : Projection_d pairs Q N P W k)
    (pa : Projection_d pairs E F C S α) (pb : Projection_d pairs E F Q N β)
    (sa : Section_d pairs E F C S α Φ) (sb : Section_d pairs E F Q N β G)
    (alg : BooleanZF.Cba_d pairs A R z) (part : PositivePart_d M A R z C S)
    (big : BooleanZF.Cba_d pairs B H o) (pos : PositivePart_d M B H o E F)
    (inc : Inclusion_d pairs A R z B H o h)
    (onpos : ∀ x y, M.mem x C → ent x y h → ent x y Φ)
variable (stage : OpenPart_d pairs X T B H o E F Ψ) (ox : Cond_order_d M X T X)
    (raw : Projection_d pairs X T C S j)
variable {R₁ z₁ : M.Domain}
    (grid : Grid_d M C S Q N f k X T) (co : Coords_d M X j l)
    (col : ColumnMap_d pairs A R z B H o j h)
    (col' : ColumnMap_d pairs A₁ R₁ z₁ B H o l g)
    (leg : ∀ x y, ent x y Φ ↔ M.mem x C ∧ ent x y h)
    (leg' : ∀ q d, ent q d G ↔ M.mem q Q ∧ ent q d g)
    (qbase : BooleanZF.Cba_d pairs A₁ R₁ z₁) (qpos : PositivePart_d M A₁ R₁ z₁ Q N)
    (sec : Section_d pairs C S P W f I) (sct : Section_d pairs Q N P W k K)
    (op : Cond_order_d M P W P)

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate ProductStage_d / productStage_m (P W A R z C S f A₁ R₁ z₁ Q N k X T j l B H o E F Ψ h α Φ g β G)
    in M using I₀ :=
  ⟪grid_sat_l(C,S,Q,N,f,k,X,T) ∧ coords_sat_l(X,j,l) ∧
    Insertion.projection_sat_l(X,T,C,S,j) ∧ Insertion.projection_sat_l(X,T,Q,N,l) ∧
    openPart_sat_l(X,T,B,H,o,E,F,Ψ) ∧ productColumn_sat_l(A,R,z,C,S,B,H,o,E,F,j,h,α,Φ) ∧
    productColumn_sat_l(A₁,R₁,z₁,Q,N,B,H,o,E,F,l,g,β,G) ∧ tiles_sat_l(P,W,S,N,f,k,α,β) ∧
    denseTiles_sat_l(B,H,E,f,k,h,G) ∧ denseMeets_sat_l(B,H,E,F,Φ,G)⟫

include left side alg part qbase qpos sec sct op in
theoremₛ product_stage :
    ∃ X T j l B H o E F Ψ h α Φ g β G,
      ProductStage_d pairs P W A R z C S f A₁ R₁ z₁ Q N k X T j l B H o E F Ψ h α Φ g β G := by
  obtain_dep ⟨X,T,j₀,l₀,B,H,o,E,F,Ψ,h,α,Φ,g,β,G,grid,co₀,stage,
    ⟨col,hom,inc,pa,sa,leg⟩,⟨col',hom',inc',pb,sb,leg'⟩,low,dense,_⟩ :=
    tiled_product Z P W A R z C S f I A₁ R₁ z₁ Q N k K op alg part left sec qbase qpos side sct
  obtain_dep ⟨j,l,_,raw,raw',_,co,_⟩ := common_coordinates Z left side grid
  have read : ColumnMap_d pairs A R z B H o j h := by
    refine ⟨col.1,col.2.1,col.2.2.1,?_⟩
    exact fun _ _ xy _ _ px => col.2.2.2 _ _ xy _ _ ((co₀.1 _ _).mpr ((co.1 _ _).mp px))
  have other : ColumnMap_d pairs A₁ R₁ z₁ B H o l g := by
    refine ⟨col'.1,col'.2.1,col'.2.2.1,?_⟩
    exact fun _ _ xy _ _ px => col'.2.2.2 _ _ xy _ _ ((co₀.2 _ _).mpr ((co.2 _ _).mp px))
  exact ⟨X,T,j,l,B,H,o,E,F,Ψ,h,α,Φ,g,β,G,grid,co,raw,raw',stage,⟨read,hom,inc,pa,sa,leg⟩,
    ⟨other,hom',inc',pb,sb,leg'⟩,low,dense,dense_meets Z left pa sa sb stage.2.1 stage.2.2.1
      (fun _ _ hx xy => (leg _ _).mpr ⟨hx,xy⟩) op low dense⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
