import Formalizations.UniversalNull.ColumnRoute
import Formalizations.UniversalNull.FlatColumns
import Formalizations.UniversalNull.OrbitProduct
import Formalizations.UniversalNull.TileFixed

/-! Complete the map to the lower product, identify its image with the fixed algebra and check both input paths. -/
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

include stage co col' leg' sb path co₀ auxCol auxLeg pn emb sc rule in
theoremₛ second_route (ff : fn ρ Q Y) : Composite_d M ρ σ G := by
  apply compose_on_points Z ff sc.1 sb.1
  intro t y x ty yx
  obtain_dep ⟨a,_,ta⟩ := sb.1.2.2 _ (ff.input_mem_of_pairMember ty)
  have th := ((leg' _ _).mp ta).2
  have ay := ((auxLeg _ _).mp ty).2
  have ya := auxCol.1.1.output_mem_of_pairMember ay
  have yr : ent y a σ := by
    apply read_section Z stage pn emb rule (ff.output_mem_of_pairMember ty)
      (col'.1.1.output_mem_of_pairMember th) ya
    intro p q pq
    obtain_dep ⟨hp,r,d,v',pr,_,qd⟩ := (path _ _).mp pq
    exact (col'.2.2.2 _ _ th _ _ ((co.2 _ _).mpr ⟨hp,r,pr⟩)).trans
      (auxCol.2.2.2 _ _ ay _ _ ((co₀.2 _ _).mpr ⟨pn.1.output_mem_of_pairMember pq,v',qd⟩)).symm
  exact sc.1.1.2 _ _ _ yr yx ▸ ta

include left alg part stage ox raw co col col' leg leg' sec op act raw' base other ordQ tiles full
    motion path lower co₀ lowCol auxCol basePart lowLeg auxLeg pn sb in
theoremₛ fixed_tile_leg (ol : Cond_order_d M X₀' T₀' X₀') (ff : fn ρ Q Y) :
    ∃ μ σ v, ProjectSection_d pairs E F Y O μ σ ∧ Embedding_d pairs X n A₂ R₂ o B H v U' ∧
      (∀ y x, ent y x σ ↔ M.mem y Y ∧ ent y x v) ∧
      (∀ x, M.mem x E → (M.mem x U' ↔ ∃ i, ent i x σ)) ∧
      OnPrincipals_d M δ Φ I σ ∧ Composite_d M ρ σ G := by
  obtain_dep ⟨μ,σ,v,V,pμ,sc,emb,rule,_⟩ := complete_projection Z stage lower ol ox pn
  have oo := Z.1.eq_of_same_members o z₂ fun p =>
    ⟨fun h => (stage.1.2.1 _ h).elim,fun h => (lower.1.2.1 _ h).elim⟩
  have cut y : M.mem y Y ↔ M.mem y A₂ ∧ y ≠ o := by
    rw [oo]
    exact lower.2.2.1.1 _
  obtain ⟨eq,ran⟩ := tile_fixed_range Z left alg part stage raw co sec op act raw' base other
    ordQ tiles full motion path emb cut rule
  subst V
  exact ⟨μ,σ,v,⟨pμ,sc⟩,emb,rule,ran,
    first_route Z left part stage co col leg sec path lower co₀ lowCol basePart lowLeg pn emb rule,
    second_route Z sb stage co col' leg' path co₀ auxCol auxLeg pn emb sc rule ff⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
