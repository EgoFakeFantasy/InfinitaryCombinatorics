import Formalizations.UniversalNull.OrbitTiles

/-! Every invariant regular open is saturated along the map to the product of the old fixed algebra with the unchanged factor. -/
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
variable {P₀ W₀ f₀ J' U' : M.Domain}
    (base : Projection_d pairs C S P₀ W₀ f₀)
    (other : Projection_d pairs Q N P₀ W₀ k)
    (ordQ : Cond_order_d M Q N Q)
    (tiles : Grid_d M C S Q N f₀ k X T)
    (full : ∀ p, M.mem p C → (M.mem p U ↔ ∃ i, ent i p I))
    (motion : TileAction_d pairs w X T B H j l J h G g J' U' Λ)
    (path : OnFirst_d M X f n)

include left alg part stage raw co sec op act raw' base other ordQ tiles full motion path in
theoremₛ tile_saturated (hu : M.mem u U') : Saturated_d M n u := by
  have action := motion.2.2.2.2.2.1
  obtain ⟨hub,fixu⟩ := (action.2.2.2.2 _).mp hu
  have ou := (stage.1.1 _).mp hub
  intro p q t pt qt pu
  obtain_dep ⟨hp,x,a,i,key,xi,ti⟩ := (path _ _).mp pt
  obtain_dep ⟨hq,y,b,r,key',yr,tr⟩ := (path _ _).mp qt
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M ti tr
  apply ou.2.2 _ hq (proper Z hq)
  intro s sq
  obtain_dep ⟨z,hz,d,_,sd,_⟩ := (tiles.1 _).mp sq.1
  obtain ⟨zy,da⟩ := (coord sd key').mp ((tiles.2 _ _).mp sq.2.2).2.2
  obtain_dep ⟨v,_,zv⟩ := left.1.2.2 _ hz
  obtain_dep ⟨γ,hγ,w',xw,cmp⟩ := orbit_below Z left alg part sec op act full xi zv
    (left.2.2.1 _ _ _ _ zv yr zy)
  obtain_dep ⟨δ,hδ,gd⟩ := motion.1.2.2 _ hγ
  obtain_dep ⟨_,m,am,first,second,_,read⟩ := (motion.2.2.1 _ _).mp gd
  obtain_dep ⟨r,pr⟩ := am.total _ hp
  have hr := (am.domain _ _ pr).2
  obtain_dep ⟨x',_,rx⟩ := raw.1.2.2 _ hr
  obtain_dep ⟨a',_,ra⟩ := raw'.1.2.2 _ hr
  have xx := first _ _ _ _ pr ((co.1 _ _).mpr ⟨hp,_,key⟩) rx
  have aa := second _ _ _ _ pr ((co.2 _ _).mpr ⟨hp,_,key⟩) ra
  obtain rfl := (act.1 _ hγ).1.1.1.1.2 _ _ _ xx xw
  subst a'
  obtain_dep ⟨e,es,er⟩ := grid_compatible Z base other ordQ tiles sq.1 hr sd (pair_of_coords co rx ra) cmp da
  have ru := (read _ _ _ _ pr (fixu _ hδ)).mp pu
  exact ⟨e,es,ou.2.1 r e hr ⟨es.1,es.2.1,er⟩ ru⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
