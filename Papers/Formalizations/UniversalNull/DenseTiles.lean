import Formalizations.UniversalNull.PositiveColumn
import Formalizations.UniversalNull.MovingTiles

/-! Every positive open contains a rectangle whose two coordinates project to the very same base condition. -/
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

include part sb stage grid co col col' leg' qpos in
theoremₛ dense_tiles : DenseTiles_d pairs B H E f k h G := by
  intro a ha
  have pos := (stage.2.2.1.1 _).mp ha
  obtain_dep ⟨p,ap⟩ := nonempty_open Z stage.1 pos.2
  have openA := (stage.1.1 _).mp pos.1
  have hp := (openA.1 _ ap).1
  obtain_dep ⟨x,hx,q,hq,key,i,xi,qi⟩ := (grid.1 _).mp hp
  obtain_dep ⟨y,hy,xy⟩ := col.1.1.2.2 _ ((part.1 _).mp hx).1
  obtain_dep ⟨d,hd,qd⟩ := sb.1.2.2 _ hq
  have db := ((stage.2.2.1.1 _).mp hd).1
  obtain_dep ⟨m,meet⟩ := stage.2.1.meet _ _ hy db
  refine ⟨x,q,i,y,d,m,xi,qi,xy,qd,meet,(stage.1.2.2 _ _).mpr ⟨meet.1,pos.1,?_⟩⟩
  intro r rm
  have hr := (((stage.1.1 _).mp meet.1).1 _ rm).1
  obtain_dep ⟨s,hs,t,ht,rs,_⟩ := (grid.1 _).mp hr
  have inter := ropen_meet_values_l zf stage.1.1 stage.1.2.2 stage.2.1.toBoolean_d hy db meet
  obtain ⟨ry,rd⟩ := (inter _).mp rm
  have sx := (col.2.2.2 _ _ xy _ _ ((co.1 _ _).mpr ⟨hr,t,rs⟩)).mp ry
  have tq := (col'.2.2.2 _ _ ((leg' _ _).mp qd).2 _ _ ((co.2 _ _).mpr ⟨hr,s,rs⟩)).mp rd
  have rp := (grid.2 _ _).mpr ⟨hr,hp,(coord rs key).mpr
    ⟨(part.2 _ _).mpr ⟨hs,hx,sx⟩,(qpos.2 _ _).mpr ⟨ht,hq,tq⟩⟩⟩
  exact openA.2.1 p r hp ⟨hr,proper Z hr,rp⟩ ap

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
