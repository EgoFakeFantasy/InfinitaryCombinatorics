import Formalizations.UniversalNull.TileComposition
import Formalizations.UniversalNull.GroupImage

/-! The group image is already closed under products and inverses. Count its elements by the original group. -/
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
open Support
variable (act : Action_d pairs A R J U) (fix : ∀ i x, ent i x I → M.mem x U)
    (hc : M.mem c C) (top : ∀ x, M.mem x C → ent x c S)
variable {g₀ g₁ g₂ g₃ h₀ h₁ h₂ h₃ : M.Domain}
    (raw' : Projection_d pairs X T Q N l)
    (grp : AutGroup_d M A R J)
local_alias "tm" => TileMotion_d M X T B H j l

include left side alg part stage ox raw grid co sec op act fix hc top raw' grp in
theoremₛ tile_group (small : card J w) :
    ∃ G U' Λ, fn Λ J G ∧ (∀ δ, M.mem δ G ↔ ∃ γ, ent γ δ Λ) ∧
      (∀ γ δ, ent γ δ Λ ↔ M.mem γ J ∧ tm γ δ) ∧ card G w ∧
      AutGroup_d M B H G ∧ Action_d pairs B H G U' := by
  have lifts γ (hγ : M.mem γ J) := tile_motion Z left side alg part stage ox grid co sec op act fix hc top hγ
  have auto {γ δ} (_ : M.mem γ J) (mv : tm γ δ) : Aut_d M B H B δ := by
    obtain_dep ⟨_,_,_,_,a,_⟩ := mv
    exact a
  have comp {g₁ g₂ g₃ h₁ h₂ h₃} (_ : M.mem g₁ J) (_ : M.mem g₂ J) (hg : M.mem g₃ J)
      (one : tm g₁ h₁) (two : tm g₂ h₂) (three : tm g₃ h₃) (seq : Composite_d M g₁ g₂ g₃)
      {x y u} (xy : ent x y h₁) (yu : ent y u h₂) :=
    tile_comp Z stage raw co raw' grp hg one two three seq xy yu
  obtainₛ G,img,Λ,ff,read := ⟪γ ∈ J ↦ δ | tileMotion_sat_l(X,T,B,H,j,l,γ,δ)⟫ using pairs
  case unique =>
    exact fun γ hγ _ _ a b => image_unique Z grp (moved := tm) auto lifts comp hγ a b
  have ran δ : M.mem δ G ↔ ∃ γ, ent γ δ Λ := (img _).trans (exists_congr fun γ => (read _ _).symm)
  have group := push_group Z grp (moved := tm) auto comp ff ran
    (fun γ δ h => ((read _ _).mp h).2)
  obtainₛ U',cut := ⟪x ∈ B | ∀ δ ∈ G, entry_sat_l(x,x,δ)⟫
  exact ⟨G,U',Λ,ff,ran,read,CantorMass.trans Z (family_size Z ff ran) small,
    group,action_of_group Z group cut⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
