import Formalizations.UniversalNull.TileGroup

/-! The completed action transports every first column and fixes every second column, including the zero elements. -/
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

include stage in
theoremₛ move_by_points (a : Aut_d M X T X m) (ag : Aut_d M B H B δ)
    (eq : ∀ p q x y, ent p q m → ent x y δ → (M.mem p x ↔ M.mem q y))
    (hx : M.mem x B) (hy : M.mem y B)
    (same : ∀ p q, ent p q m → (M.mem p x ↔ M.mem q y)) : ent x y δ := by
  obtain_dep ⟨u,xu⟩ := ag.total _ hx
  have ou := (stage.1.1 _).mp (ag.domain _ _ xu).2
  have oy := (stage.1.1 _).mp hy
  have test q (hq : M.mem q X) : M.mem q u ↔ M.mem q y := by
    obtain_dep ⟨p,pq⟩ := a.onto _ hq
    exact (eq _ _ _ _ pq xu).symm.trans (same _ _ pq)
  have e := Z.1.eq_of_same_members u y fun q =>
    ⟨fun qu => (test q (ou.1 _ qu).1).mp qu,fun qy => (test q (oy.1 _ qy).1).mpr qy⟩
  exact e ▸ xu

include stage raw col grp in
theoremₛ tile_first (hγ : M.mem γ J) (lift : tm γ δ) : Equivariant_d M h γ δ := by
  obtain_dep ⟨m,am,first,_,ag,eq⟩ := lift
  intro x y s t xy xs yt
  refine move_by_points Z stage am ag eq (col.1.1.output_mem_of_pairMember xs)
    (col.1.1.output_mem_of_pairMember yt) ?_
  intro p q pq
  obtain_dep ⟨i,_,pi⟩ := raw.1.2.2 _ (am.domain _ _ pq).1
  obtain_dep ⟨v,_,qv⟩ := raw.1.2.2 _ (am.domain _ _ pq).2
  exact (col.2.2.2 _ _ xs _ _ pi).trans (((grp.1 _ hγ).order _ _ _ _
    (first _ _ _ _ pq pi qv) xy).trans (col.2.2.2 _ _ yt _ _ qv).symm)

include stage col' raw' in
theoremₛ tile_second (lift : tm γ δ) (qd : ent q d g) : ent d d δ := by
  obtain_dep ⟨m,am,_,second,ag,eq⟩ := lift
  have hd := col'.1.1.output_mem_of_pairMember qd
  refine move_by_points Z stage am ag eq hd hd ?_
  intro p t pt
  obtain_dep ⟨i,_,pi⟩ := raw'.1.2.2 _ (am.domain _ _ pt).1
  obtain_dep ⟨v,_,tv⟩ := raw'.1.2.2 _ (am.domain _ _ pt).2
  obtain rfl := second _ _ _ _ pt pi tv
  exact (col'.2.2.2 _ _ qd _ _ pi).trans (col'.2.2.2 _ _ qd _ _ tv).symm

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
