import Formalizations.UniversalNull.SharedColumns
import Formalizations.UniversalNull.ColumnTiles

/-! The rectangle test holds for arbitrary elements of the completed product, with no identification of a condition with a pair. -/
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

include left side pa pb sa sb alg part sec sct op in
theoremₛ columns_aligned
    (same : ∀ i x q y d, ent i x I → ent i q K → ent x y Φ → ent q d G → y = d)
    (ex : ent e x α) (eq : ent e q β) : Aligned_d M f k x q := by
  obtain_dep ⟨i,hi,xi⟩ := left.1.2.2 _ (pa.1.output_mem_of_pairMember ex)
  obtain_dep ⟨j,hj,qj⟩ := side.1.2.2 _ (pb.1.output_mem_of_pairMember eq)
  have law r (hr : M.mem r P) : ent i r W ↔ ent j r W := by
    obtain_dep ⟨a,ha,ra⟩ := sec.1.2.2 _ hr
    obtain_dep ⟨b,hb,rb⟩ := sct.1.2.2 _ hr
    obtain_dep ⟨y,_,ay⟩ := sa.1.2.2 _ ha
    obtain_dep ⟨d,_,bd⟩ := sb.1.2.2 _ hb
    obtain rfl := same _ _ _ _ _ ra rb ay bd
    rw [← sec.2.2 _ _ _ _ xi ra,← sct.2.2 _ _ _ _ qj rb,← sa.2.2 _ _ _ _ ex ay,← sb.2.2 _ _ _ _ eq bd]
  have same' := section_antisymm Z left alg part sec hi hj
    ((law _ hj).mpr (op.refl _ hj)) ((law _ hi).mp (op.refl _ hi))
  exact ⟨i,xi,same'.symm ▸ qj⟩

include left side pa pb sa sb alg part stage grid co col col' leg leg' qpos sec sct op in
theoremₛ completed_tiles : Tiles_d M P W S N f k α β := by
  refine ⟨fun _ _ _ => columns_aligned Z left side pa pb sa sb alg part sec sct op
    (fun _ _ _ _ _ => shared_columns Z part stage grid co col col' leg leg' qpos sec sct),?_⟩
  intro x q i v r xi qv hr ri rv
  have hx := left.1.input_mem_of_pairMember xi
  have hq := side.1.input_mem_of_pairMember qv
  obtain_dep ⟨p,hp,s,t,key,sx,tq,_⟩ := refine_rectangle Z left side grid.1 _ hx _ hq i v xi qv r hr ri rv
  obtain_dep ⟨y,hy,xy⟩ := sa.1.2.2 _ hx
  obtain_dep ⟨d,hd,qd⟩ := sb.1.2.2 _ hq
  obtain_dep ⟨e,he,pe⟩ := stage.2.2.2.1.2.2 _ hp
  obtain_dep ⟨a,_,ea⟩ := pa.1.2.2 _ he
  obtain_dep ⟨b,_,eb⟩ := pb.1.2.2 _ he
  have py := (col.2.2.2 _ _ ((leg _ _).mp xy).2 _ _ ((co.1 _ _).mpr ⟨hp,t,key⟩)).mpr
    ((part.2 _ _).mp sx).2.2
  have pd := (col'.2.2.2 _ _ ((leg' _ _).mp qd).2 _ _ ((co.2 _ _).mpr ⟨hp,s,key⟩)).mpr
    ((qpos.2 _ _).mp tq).2.2
  have sub := stage.2.2.1
  exact ⟨e,a,b,ea,eb,(sa.2.2 _ _ _ _ ea xy).mp ((sub.2 _ _).mpr
    ⟨he,hy,(open_part_le Z stage pe ((sub.1 _).mp hy).1).mpr py⟩),
    (sb.2.2 _ _ _ _ eb qd).mp ((sub.2 _ _).mpr
    ⟨he,hd,(open_part_le Z stage pe ((sub.1 _).mp hd).1).mpr pd⟩)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
