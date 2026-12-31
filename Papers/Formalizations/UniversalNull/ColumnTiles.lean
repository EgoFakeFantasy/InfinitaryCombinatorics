import Formalizations.UniversalNull.SampleExtension
import Formalizations.UniversalNull.AdjointSection

/-! The two rectangle properties used for adjoining a common factor. Density is not required. -/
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

section
variable (M : Structure.{u})

/-- The two projections agree over the base, and any two conditions
with compatible base projections have a joint refinement upstairs. -/
set_predicate Tiles_d / tiles_m (P W S N f k α β) in M :=
  ⟪(∀ e x q, entry_sat_l(e,x,α) → entry_sat_l(e,q,β) → aligned_sat_l(f,k,x,q)) ∧
    ∀ x q i j r, entry_sat_l(x,i,f) → entry_sat_l(q,j,k) → r ∈ P →
      entry_sat_l(r,i,W) → entry_sat_l(r,j,W) →
      ∃ e a d, entry_sat_l(e,a,α) ∧ entry_sat_l(e,d,β) ∧
        entry_sat_l(a,x,S) ∧ entry_sat_l(d,q,N)⟫
end

include left side in
theoremₛ grid_tiles (grid : Grid_d M C S Q N f k E F) (co : Coords_d M E α β) :
    Tiles_d M P W S N f k α β := by
  constructor
  · intro e x q ex eq
    obtain_dep ⟨a,_,d,_,key,good⟩ := (grid.1 _).mp ((co.1 _ _).mp ex).1
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M key (pair_of_coords co ex eq)
    exact good
  intro x q i j r xi qj hr ri rj
  obtain_dep ⟨e,he,a,d,key,ax,dq,_⟩ := refine_rectangle Z left side grid.1
    _ (left.1.input_mem_of_pairMember xi) _ (side.1.input_mem_of_pairMember qj) i j xi qj r hr ri rj
  exact ⟨e,a,d,(co.1 _ _).mpr ⟨he,d,key⟩,(co.2 _ _).mpr ⟨he,a,key⟩,ax,dq⟩

include pa sa sb big pos in
theoremₛ tile_nonzero (tiles : Tiles_d M P W S N f k α β)
    (xi : ent x i f) (qj : ent q j k) (hr : M.mem r P) (ri : ent r i W) (rj : ent r j W)
    (xy : ent x y Φ) (qd : ent q d G) (m : BooleanZF.Meet_d pairs B H y d a) : a ≠ o := by
  obtain_dep ⟨e,s,t,es,et,sx,tq⟩ := tiles.2 _ _ _ _ _ xi qj hr ri rj
  have he := (pos.1 _).mp (pa.1.input_mem_of_pairMember es)
  have ea := (m.2 e he.1).mpr ⟨((pos.2 _ _).mp ((sa.2.2 _ _ _ _ es xy).mpr sx)).2.2,
    ((pos.2 _ _).mp ((sb.2.2 _ _ _ _ et qd).mpr tq)).2.2⟩
  exact fun eq => he.2 (big.order.antisymm _ _ he.1 big.bot_mem (eq ▸ ea) (big.bot_le _ he.1))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
