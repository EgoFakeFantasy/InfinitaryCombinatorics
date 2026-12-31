import Formalizations.UniversalNull.TileMotion
import Formalizations.UniversalNull.ActionGeneration

/-! The two coordinates determine the raw action. Membership in the completion then determines the lifted action and its composition law. -/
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

include stage raw co raw' grp in
theoremₛ tile_comp (hg : M.mem g₃ J) (one : tm g₁ h₁) (two : tm g₂ h₂) (three : tm g₃ h₃)
    (comp : Composite_d M g₁ g₂ g₃) (xy : ent x y h₁) (yu : ent y u h₂) : ent x u h₃ := by
  obtain_dep ⟨m₁,a₁,e₁,l₁,aut₁,read₁⟩ := one
  obtain_dep ⟨m₂,a₂,e₂,l₂,aut₂,read₂⟩ := two
  obtain_dep ⟨m₃,a₃,e₃,l₃,aut₃,read₃⟩ := three
  have raw_comp p q r (pq : ent p q m₁) (qr : ent q r m₂) : ent p r m₃ := by
    obtain ⟨hp,hq⟩ := a₁.domain _ _ pq
    have hr := (a₂.domain _ _ qr).2
    obtain_dep ⟨s,ps⟩ := a₃.total _ hp
    have hs := (a₃.domain _ _ ps).2
    obtain_dep ⟨a,_,pa⟩ := raw.1.2.2 _ hp
    obtain_dep ⟨b,_,qb⟩ := raw.1.2.2 _ hq
    obtain_dep ⟨c,_,rc⟩ := raw.1.2.2 _ hr
    obtain_dep ⟨d,_,sd⟩ := raw.1.2.2 _ hs
    have cd := (grp.1 _ hg).functional _ _ _ ((comp _ _).mpr
      ⟨b,e₁ _ _ _ _ pq pa qb,e₂ _ _ _ _ qr qb rc⟩) (e₃ _ _ _ _ ps pa sd)
    obtain_dep ⟨i,_,pi⟩ := raw'.1.2.2 _ hp
    obtain_dep ⟨v,_,qv⟩ := raw'.1.2.2 _ hq
    obtain_dep ⟨t,_,rt⟩ := raw'.1.2.2 _ hr
    obtain_dep ⟨w,_,sw⟩ := raw'.1.2.2 _ hs
    have tw := ((l₁ _ _ _ _ pq pi qv).trans (l₂ _ _ _ _ qr qv rt)).symm.trans (l₃ _ _ _ _ ps pi sw)
    subst d w
    exact (pairs).unique (pair_of_coords co sd sw) (pair_of_coords co rc rt) ▸ ps
  obtain_dep ⟨v,xv⟩ := aut₃.total _ ((aut₁.domain _ _ xy).1)
  have same r (hr : M.mem r X) : M.mem r v ↔ M.mem r u := by
    obtain_dep ⟨q,qr⟩ := a₂.onto _ hr
    obtain_dep ⟨p,pq⟩ := a₁.onto _ (a₂.domain _ _ qr).1
    exact (read₃ _ _ _ _ (raw_comp p q r pq qr) xv).symm.trans
      ((read₁ _ _ _ _ pq xy).trans (read₂ _ _ _ _ qr yu))
  have ou := (stage.1.1 _).mp (aut₂.domain _ _ yu).2
  have ov := (stage.1.1 _).mp (aut₃.domain _ _ xv).2
  have eq := Z.1.eq_of_same_members v u fun r =>
    ⟨fun rv => (same r (ov.1 _ rv).1).mp rv,fun ru => (same r (ou.1 _ ru).1).mpr ru⟩
  exact eq ▸ xv

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
