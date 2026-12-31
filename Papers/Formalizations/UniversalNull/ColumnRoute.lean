import Formalizations.UniversalNull.CompleteProjection
import Formalizations.UniversalNull.OrbitTiles

/-! The embedding of the lower product commutes with the inclusion of the old fixed algebra, pointwise on the original grid. -/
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
variable {X₀' T₀' o₀ R₂ z₂ j₀ l₀ h' g' : M.Domain}
    (lower : OpenPart_d pairs X₀' T₀' A₂ R₂ z₂ Y O Θ)
    (co₀ : Coords_d M X₀' j₀ l₀)
    (lowCol : ColumnMap_d pairs A₀ V₀ o₀ A₂ R₂ z₂ j₀ h')
    (auxCol : ColumnMap_d pairs A₁ R₁ z₁ A₂ R₂ z₂ l₀ g')
    (basePart : PositivePart_d M A₀ V₀ o₀ P W)
    (lowLeg : ∀ i a, ent i a δ ↔ M.mem i P ∧ ent i a h')
    (auxLeg : ∀ q d, ent q d ρ ↔ M.mem q Q ∧ ent q d g')
    (pn : Projection_d pairs X T X₀' T₀' n)
    (emb : Embedding_d pairs X n A₂ R₂ o B H v V)
    (sc : Section_d pairs E F Y O μ σ)
    (rule : ∀ y x, ent y x σ ↔ M.mem y Y ∧ ent y x v)

include stage pn emb rule in
theoremₛ read_section (hy : M.mem y Y) (hx : M.mem x B) (ya : M.mem y A₂)
    (same : ∀ p q, ent p q n → (M.mem p x ↔ M.mem q y)) : ent y x σ := by
  refine (rule _ _).mpr ⟨hy,(emb.2.1 _ _).mpr ⟨ya,?_⟩⟩
  intro p
  constructor
  · intro px
    have hp := (((stage.1.1 _).mp hx).1 _ px).1
    obtain_dep ⟨q,_,pq⟩ := pn.1.2.2 _ hp
    exact ⟨hp,proper Z hp,q,pq,(same _ _ pq).mp px⟩
  rintro ⟨_,_,q,pq,qy⟩
  exact (same _ _ pq).mpr qy

include left part stage co col leg sec path lower co₀ lowCol basePart lowLeg pn emb rule in
theoremₛ first_route : OnPrincipals_d M δ Φ I σ := by
  intro i x y a ix iy xa
  have ih := ((lowLeg _ _).mp iy).2
  have xh := ((leg _ _).mp xa).2
  have ya := lowCol.1.1.output_mem_of_pairMember ih
  have hy := (lower.2.2.1.1 _).mpr ⟨ya,fun eq =>
    ((basePart.1 _).mp (sec.1.input_mem_of_pairMember ix)).2
      (lowCol.1.2 _ _ _ ih (eq.symm ▸ lowCol.2.1))⟩
  apply read_section Z stage pn emb rule hy (col.1.1.output_mem_of_pairMember xh) ya
  intro p q pq
  obtain_dep ⟨hp,r,d,v',pr,rv,qd⟩ := (path _ _).mp pq
  have qr := (co₀.1 _ _).mpr ⟨pn.1.output_mem_of_pairMember pq,d,qd⟩
  rw [col.2.2.2 _ _ xh _ _ ((co.1 _ _).mpr ⟨hp,d,pr⟩),lowCol.2.2.2 _ _ ih _ _ qr]
  have eq := sec.2.2 _ _ _ _ rv ix
  rw [part.2 _ _,basePart.2 _ _,and_iff_right (left.1.input_mem_of_pairMember rv),
    and_iff_right (sec.1.output_mem_of_pairMember ix),and_iff_right (left.1.output_mem_of_pairMember rv),
    and_iff_right (sec.1.input_mem_of_pairMember ix)] at eq
  exact eq

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
