import Formalizations.UniversalNull.CompletedTiles
import Formalizations.UniversalNull.DenseTiles

/-! Construct both projections and complete embeddings on the same Boolean completion of the relative product. -/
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

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate ProductColumn_d / productColumn_m (A R z C S B H o E F j h α Φ) in M using I₀ :=
  ⟪columnMap_sat_l(A,R,z,B,H,o,j,h) ∧ BooleanZF.cbh_sat_l(A,R,z,B,H,o,h) ∧
    inclusion_sat_l(A,R,z,B,H,o,h) ∧ Insertion.projection_sat_l(E,F,C,S,α) ∧
    section_sat_l(E,F,C,S,α,Φ) ∧ (∀ x y, entry_sat_l(x,y,Φ) ↔ x ∈ C ∧ entry_sat_l(x,y,h))⟫

set_predicate TiledProduct_d / tiledProduct_m () bound in M using I₀ :=
  ⟪∀ P W A R z C S f I A₁ R₁ z₁ Q N k K, cond_order_sat_l(P,W,P) →
    BooleanZF.cba_sat_l(A,R,z) → positivePart_sat_l(A,R,z,C,S) →
    Insertion.projection_sat_l(C,S,P,W,f) → section_sat_l(C,S,P,W,f,I) →
    BooleanZF.cba_sat_l(A₁,R₁,z₁) → positivePart_sat_l(A₁,R₁,z₁,Q,N) →
    Insertion.projection_sat_l(Q,N,P,W,k) → section_sat_l(Q,N,P,W,k,K) →
    ∃ X T j l B H o E F Ψ h α Φ g β G,
      grid_sat_l(C,S,Q,N,f,k,X,T) ∧ coords_sat_l(X,j,l) ∧ openPart_sat_l(X,T,B,H,o,E,F,Ψ) ∧
      productColumn_sat_l(A,R,z,C,S,B,H,o,E,F,j,h,α,Φ) ∧
      productColumn_sat_l(A₁,R₁,z₁,Q,N,B,H,o,E,F,l,g,β,G) ∧
      tiles_sat_l(P,W,S,N,f,k,α,β) ∧ denseTiles_sat_l(B,H,E,f,k,h,G) ∧
      ∀ i x q y d, entry_sat_l(i,x,I) → entry_sat_l(i,q,K) → entry_sat_l(x,y,Φ) →
        entry_sat_l(q,d,G) → Formula.satisfies_extensionalEq_iff_eq(y,d)⟫
end

theoremₛ tiled_product : TiledProduct_d pairs := by
  intro P W A R z C S f I A₁ R₁ z₁ Q N k K op alg part left sec qbase qpos side sct
  have oc := part_order Z alg (fun _ h => h) part
  have oq := part_order Z qbase (fun _ h => h) qpos
  obtain_dep ⟨X,T,grid⟩ := make_grid Z C S Q N f k
  have ox := Insertion.order Z grid oc oq
  obtain_dep ⟨j,l,_,raw,raw',_,co,_⟩ := common_coordinates Z left side grid
  obtain_dep ⟨B,H,o,E,F,Ψ,stage⟩ := open_part Z ox
  obtain_dep ⟨h,α,Φ,col,hom,inc,pa,sa,leg⟩ := completed_column Z alg part stage ox raw
  obtain_dep ⟨g,β,G,col',hom',inc',pb,sb,leg'⟩ := completed_column Z qbase qpos stage ox raw'
  exact ⟨X,T,j,l,B,H,o,E,F,Ψ,h,α,Φ,g,β,G,grid,co,stage,⟨col,hom,inc,pa,sa,leg⟩,
    ⟨col',hom',inc',pb,sb,leg'⟩,completed_tiles Z left side pa pb sa sb alg part stage grid co
      col col' leg leg' qpos sec sct op,
    dense_tiles Z sb part stage grid co col col' leg' qpos,
    fun _ _ _ _ _ => shared_columns Z part stage grid co col col' leg leg' qpos sec sct⟩

def tiledProduct : Sentence := ⟨tiledProduct_m,tiledProduct_m_freeClosed⟩

theoremₛ derives_tiledProduct : Derives ZFC tiledProduct := by
  apply Values.derive_on_countable_grounds
  intro N z _ _ η
  exact (tiledProduct_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 (ZFC.models_zf_l z) η).mpr (tiled_product z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
