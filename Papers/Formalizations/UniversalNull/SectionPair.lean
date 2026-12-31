import Formalizations.UniversalNull.ProductStage
import Formalizations.UniversalNull.OrbitProduct

/-! Restrict two copies of a common algebra along the very same section. -/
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

include left sec in
theoremₛ join_sections (bot : Projection_d pairs P W D V g) (lift : Section_d pairs P W D V g L) :
    ∃ r J, ProjectSection_d pairs C S D V r J ∧ Composite_d M f g r ∧ Composite_d M L I J := by
  obtain_dep ⟨r,pr,comp⟩ := Insertion.compose Z left bot
  obtainₛ J,ff,rule := ⟪I ∘ L⟫ via lift.1, sec.1
  have col : Composite_d M L I J := by
    intro i x
    refine ⟨fun ix => ((rule _ _).mp ix).2,?_⟩
    rintro ⟨a,ia,ax⟩
    exact (rule _ _).mpr ⟨lift.1.input_mem_of_pairMember ia,a,ia,ax⟩
  refine ⟨r,J,⟨pr,ff,?_,?_⟩,comp,col⟩
  · intro i x ix
    obtain_dep ⟨a,ia,ax⟩ := (col _ _).mp ix
    exact (comp _ _).mpr ⟨a,sec.2.1 _ _ ax,lift.2.1 _ _ ia⟩
  intro x i j y xi jy
  obtain_dep ⟨a,xa,ai⟩ := (comp _ _).mp xi
  obtain_dep ⟨d,jd,dy⟩ := (col _ _).mp jy
  exact (sec.2.2 _ _ _ _ xa dy).trans (lift.2.2 _ _ _ _ ai jd)

theoremₛ common_restriction (map : fn L D P) (first : Composite_d M L I J) (next : Composite_d M L K F)
    (ix : ent i x J) (iy : ent i y F) : ∃ a, ent a x I ∧ ent a y K := by
  obtain_dep ⟨a,ia,ax⟩ := (first _ _).mp ix
  obtain_dep ⟨d,id,dy⟩ := (next _ _).mp iy
  obtain rfl := map.1.2 _ _ _ ia id
  exact ⟨_,ax,dy⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
