import Formalizations.UniversalNull.TileAction
import Formalizations.UniversalNull.GridRebracket

/-! A translate of the first coordinate can be made compatible below its fixed projection. Refine the second coordinate to restore the equality at the base. -/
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

include left alg part sec op act full in
theoremₛ orbit_below (xi : ent x i f) (yr : ent y r f) (ri : ent r i W) :
    ∃ γ, M.mem γ J ∧ ∃ v, ent x v γ ∧ Cmp_d M C S C y v := by
  have hx := left.1.input_mem_of_pairMember xi
  have hy := left.1.input_mem_of_pairMember yr
  obtain_dep ⟨a,ha,ac,xa,hit⟩ := spread Z alg act part (X := U) (fun _ h _ => h) _ hx
  obtain_dep ⟨j,ja⟩ := (full _ ac).mp ha
  have ij := (sec.2.2 _ _ _ _ xi ja).mp xa
  have rj := op.trans _ _ _ (left.1.output_mem_of_pairMember yr)
    (left.1.output_mem_of_pairMember xi) (sec.1.input_mem_of_pairMember ja) ri ij
  obtain_dep ⟨γ,hγ,v,_,xv,cmp⟩ := hit _ hy ((sec.2.2 _ _ _ _ yr ja).mpr rj)
  exact ⟨γ,hγ,v,xv,cmp⟩

include base other ordQ tiles in
theoremₛ grid_compatible (hp : M.mem p X) (hq : M.mem q X)
    (px : KPair_d M p x a) (qy : KPair_d M q y d)
    (cmp : Cmp_d M C S C x y) (ad : ent a d N) : Cmp_d M X T X p q := by
  obtain_dep ⟨x',_,a',ha,key,i,xi,ai⟩ := (tiles.1 _).mp hp
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M px key
  obtain_dep ⟨_,_,d',hd,key',_⟩ := (tiles.1 _).mp hq
  obtain rfl := (kpair_injective_l M qy key').2
  obtain_dep ⟨t,tx,ty⟩ := cmp
  obtain_dep ⟨r,hr,tr⟩ := base.1.2.2 _ tx.1
  obtain_dep ⟨s,hs,sa,sr⟩ := other.2.2.2 _ _ ai _ hr (base.2.2.1 _ _ _ _ tr xi tx.2.2)
  obtain_dep ⟨e,pair⟩ := (pairs).total t s
  have he := (tiles.1 _).mpr ⟨t,tx.1,s,hs,pair,r,tr,sr⟩
  exact ⟨e,⟨he,proper Z he,(tiles.2 _ _).mpr ⟨he,hp,(coord pair px).mpr ⟨tx.2.2,sa⟩⟩⟩,
    (tiles.2 _ _).mpr ⟨he,hq,(coord pair qy).mpr ⟨ty,ordQ.trans _ _ _ hs ha hd sa ad⟩⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
