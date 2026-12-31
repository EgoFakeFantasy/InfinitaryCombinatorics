import Formalizations.UniversalNull.CompleteLeg
import Formalizations.UniversalNull.SampleExtension

/-! Complete a projection from a raw order into a Boolean positive part. Keep the full column, its restriction, and the adjoint in the same diagram. -/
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

include alg part stage ox raw in
theoremₛ completed_column :
    ∃ h α Φ, ColumnMap_d pairs A R z B H o j h ∧ BooleanZF.Cbh_d pairs A R z B H o h ∧
      Inclusion_d pairs A R z B H o h ∧ Projection_d pairs E F C S α ∧ Section_d pairs E F C S α Φ ∧
      ∀ x y, ent x y Φ ↔ M.mem x C ∧ ent x y h := by
  have oc := part_order Z alg (fun _ h => h) part
  obtain_dep ⟨B₀,R₀,reg,src⟩ := open_part_empty Z stage oc
  obtain_dep ⟨l,Y,emb⟩ := cylinder_in_model Z X T C S j B₀ R₀ o B H ox oc raw reg stage.1 src stage.2.1
  obtain_dep ⟨h,col⟩ := column_map Z alg part reg raw stage.1 emb
  have hom := column_hom Z alg part reg raw stage.1 src emb col
  have incl : Inclusion_d pairs A R z B H o h := ⟨col.1,hom.zero,
    fun _ _ _ _ xa yb => (col.2.2.1 _ _ _ _ xa yb).mp,hom.neg⟩
  obtainₛ Φ,ff,rule := ⟪x ∈ C ↦ y ∈ E | entry_sat_l(x,y,h)⟫ using pairs
  case total =>
    intro x hx
    obtain_dep ⟨y,_,xy⟩ := hom.function.2.2 _ ((part.1 _).mp hx).1
    exact ⟨y,xy⟩
  case unique => exact fun _ _ _ _ => hom.function.1.2 _ _ _
  case bound =>
    intro x y hx xy
    exact (stage.2.2.1.1 _).mpr ⟨hom.function.output_mem_of_pairMember xy,fun eq =>
      ((part.1 _).mp hx).2 (col.1.2 _ _ _ xy (eq.symm ▸ hom.zero))⟩
  obtain_dep ⟨α,pr,sec,_⟩ := part_adjunction Z alg stage.2.1 part stage.2.2.1 hom col.1.2 ff
    (fun _ _ xy => ((rule _ _).mp xy).2)
  exact ⟨h,α,Φ,col,hom,incl,pr,sec,rule⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
