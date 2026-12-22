import Formalizations.UniversalNull.RandomTiles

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

include left side pa pb sa sb big pos in
theoremₛ tile_meet_iff (tiles : Tiles_d M P W S N f k α β)
    (xi : ent x i f) (qj : ent q j k) (xy : ent x y Φ) (qd : ent q d G)
    (m : BooleanZF.Meet_d pairs B H y d a) : a ≠ o ↔ Cmp_d M P W P i j := by
  constructor
  · intro nz
    have ha := (pos.1 _).mpr ⟨m.1,nz⟩
    obtain_dep ⟨s,_,as'⟩ := pa.1.2.2 _ ha
    obtain_dep ⟨t,_,at'⟩ := pb.1.2.2 _ ha
    obtain_dep ⟨r,sr,tr⟩ := tiles.1 _ _ _ as' at'
    obtain ⟨ay,ad⟩ := BooleanZF.meet_bounds_d pairs big.order m
    have sx := (sa.2.2 _ _ _ _ as' xy).mp ((pos.2 _ _).mpr ⟨ha,sa.1.output_mem_of_pairMember xy,ay⟩)
    have tq := (sb.2.2 _ _ _ _ at' qd).mp ((pos.2 _ _).mpr ⟨ha,sb.1.output_mem_of_pairMember qd,ad⟩)
    have hr := left.1.output_mem_of_pairMember sr
    exact ⟨r,⟨hr,proper Z hr,left.2.2.1 _ _ _ _ sr xi sx⟩,side.2.2.1 _ _ _ _ tr qj tq⟩
  rintro ⟨r,ri,rj⟩
  exact tile_nonzero Z pa sa sb big pos tiles xi qj ri.1 ri.2.2 rj xy qd m

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
