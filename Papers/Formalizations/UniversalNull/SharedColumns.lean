import Formalizations.UniversalNull.PositiveColumn

/-! Equality of the two columns over the common base follows pointwise on the raw grid. -/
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

include left alg part sec in
theoremₛ section_antisymm (hi : M.mem i P) (hj : M.mem j P)
    (ij : ent i j W) (ji : ent j i W) : i = j := by
  obtain_dep ⟨x,hx,ix⟩ := sec.1.2.2 _ hi
  obtain_dep ⟨y,hy,jy⟩ := sec.1.2.2 _ hj
  have xy := (sec.2.2 _ _ _ _ (sec.2.1 _ _ ix) jy).mpr ij
  have yx := (sec.2.2 _ _ _ _ (sec.2.1 _ _ jy) ix).mpr ji
  have eq := alg.order.antisymm _ _ ((part.1 _).mp hx).1 ((part.1 _).mp hy).1
    ((part.2 _ _).mp xy).2.2 ((part.2 _ _).mp yx).2.2
  subst y
  exact left.1.1.2 _ _ _ (sec.2.1 _ _ ix) (sec.2.1 _ _ jy)

include part stage grid co col col' leg leg' qpos sec sct in
theoremₛ shared_columns (ix : ent i x I) (iq : ent i q K) (xy : ent x y Φ) (qd : ent q d G) :
    y = d := by
  have yh := ((leg _ _).mp xy).2
  have dh := ((leg' _ _).mp qd).2
  have oy := (stage.1.1 _).mp (col.1.1.output_mem_of_pairMember yh)
  have od := (stage.1.1 _).mp (col'.1.1.output_mem_of_pairMember dh)
  have eq r (hr : M.mem r X) : M.mem r y ↔ M.mem r d := by
    obtain_dep ⟨s,hs,t,ht,key,v,sv,tv⟩ := (grid.1 _).mp hr
    have rs := (co.1 _ _).mpr ⟨hr,t,key⟩
    have rt := (co.2 _ _).mpr ⟨hr,s,key⟩
    have hx := sec.1.output_mem_of_pairMember ix
    have hq := sct.1.output_mem_of_pairMember iq
    rw [col.2.2.2 _ _ yh _ _ rs,col'.2.2.2 _ _ dh _ _ rt]
    have E := (sec.2.2 _ _ _ _ sv ix).trans (sct.2.2 _ _ _ _ tv iq).symm
    rw [part.2 _ _,qpos.2 _ _,and_iff_right hs,and_iff_right hx,
      and_iff_right ht,and_iff_right hq] at E
    exact E
  exact Z.1.eq_of_same_members y d fun r =>
    ⟨fun ry => (eq r (oy.1 _ ry).1).mp ry,fun rd => (eq r (od.1 _ rd).1).mpr rd⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
