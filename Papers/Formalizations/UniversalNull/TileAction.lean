import Formalizations.UniversalNull.TileColumns
import Formalizations.UniversalNull.OrbitLift

/-! The product action preserves the old orbits exactly and fixes all elements of the second factor. -/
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

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate TileAction_d / tileAction_m (w X T B H j l J h G g J' U' Λ) in M using I₀ :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(Λ,J,J') ∧ (∀ δ, δ ∈ J' ↔ ∃ γ, entry_sat_l(γ,δ,Λ)) ∧
    (∀ γ δ, entry_sat_l(γ,δ,Λ) ↔ γ ∈ J ∧ tileMotion_sat_l(X,T,B,H,j,l,γ,δ)) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(J',w) ∧ autGroup_sat_l(B,H,J') ∧
    action_sat_l(B,H,J',U') ∧ orbitMap_sat_l(J,J',h) ∧
    (∀ q d, entry_sat_l(q,d,G) → d ∈ U') ∧ (∀ q d, entry_sat_l(q,d,g) → d ∈ U')⟫

include left side alg part stage ox raw grid co col col' leg' sec op act fix hc top raw' grp in
theoremₛ tile_action (small : card J w) (hom : BooleanZF.Cbh_d pairs A R z B H o h) :
    ∃ J' U' Λ, TileAction_d pairs w X T B H j l J h G g J' U' Λ := by
  obtain_dep ⟨J',U',Λ,ff,ran,read,sz,group,action⟩ :=
    tile_group Z left side alg part stage ox raw grid co sec op act fix hc top raw' grp small
  have orbit := orbit_map_of_lift Z hom act action ff ran (fun _ _ gh =>
    tile_first Z stage raw col grp (ff.input_mem_of_pairMember gh) ((read _ _).mp gh).2)
  have quiet q d (qd : ent q d g) : M.mem d U' := by
    refine (action.2.2.2.2 _).mpr ⟨col'.1.1.output_mem_of_pairMember qd,?_⟩
    intro δ hδ
    obtain_dep ⟨γ,gd⟩ := (ran _).mp hδ
    exact tile_second Z stage col' raw' ((read _ _).mp gd).2 qd
  exact ⟨J',U',Λ,ff,ran,read,sz,group,action,orbit,fun _ _ qd => quiet _ _ ((leg' _ _).mp qd).2,quiet⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
