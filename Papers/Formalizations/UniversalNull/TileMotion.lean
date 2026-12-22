import Formalizations.UniversalNull.OrbitProduct
import Formalizations.UniversalNull.ThreadMotion
import Formalizations.UniversalNull.RebracketMotion
import Formalizations.UniversalNull.OrbitLift
import Formalizations.UniversalNull.GroupImage

/-! Extend a group element on the first factor while leaving the second coordinate unchanged. Use the inverse raw action for the covariant action on opens. -/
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

variable (M : Structure.{u}) in
set_predicate TileMotion_d / tileMotion_m (X T B H j l γ δ) in M :=
  ⟪∃ m, aut_sat_l(X,T,X,m) ∧ equivariant_sat_l(j,m,γ) ∧
    (∀ p q x y, entry_sat_l(p,q,m) → entry_sat_l(p,x,l) → entry_sat_l(q,y,l) →
      Formula.satisfies_extensionalEq_iff_eq(x,y)) ∧ aut_sat_l(B,H,B,δ) ∧
    ∀ p q x y, entry_sat_l(p,q,m) → entry_sat_l(x,y,δ) → (p ∈ x ↔ q ∈ y)⟫

include left alg part sec op act fix in
theoremₛ fixed_projection (hγ : M.mem γ J) (xy : ent x y γ)
    (xi : ent x i f) (yj : ent y j f) : i = j := by
  have hi := left.1.output_mem_of_pairMember xi
  have hj := left.1.output_mem_of_pairMember yj
  have cmp p (hp : M.mem p P) : ent i p W ↔ ent j p W := by
    obtain_dep ⟨a,ha,pa⟩ := sec.1.2.2 _ hp
    have hx := left.1.input_mem_of_pairMember xi
    have hy := left.1.input_mem_of_pairMember yj
    rw [← sec.2.2 _ _ _ _ xi pa,← sec.2.2 _ _ _ _ yj pa,part.2 _ _,part.2 _ _,
      and_iff_right hx,and_iff_right hy,and_iff_right ha,and_iff_right ha]
    exact (act.1 _ hγ).2 _ _ _ _ xy (((act.2.2.2.2 _).mp (fix _ _ pa)).2 _ hγ)
  exact section_antisymm Z left alg part sec hi hj
    ((cmp _ hj).mpr (op.refl _ hj)) ((cmp _ hi).mp (op.refl _ hi))

include left side alg part stage ox grid co sec op act fix hc top in
theoremₛ tile_motion (hγ : M.mem γ J) : ∃ δ, TileMotion_d M X T B H j l γ δ := by
  obtain_dep ⟨a,ag,_,res⟩ := part_aut Z hc top alg part act hγ
  obtain_dep ⟨b,bg,bi⟩ := aut_id_l zf Q N Q
  obtain_dep ⟨d,dg,di⟩ := aut_id_l zf P W P
  have ep : Equivariant_d M f a d := by
    intro x y i v xy xi yv
    exact (di _ _).mpr ⟨left.1.output_mem_of_pairMember xi,
      (fixed_projection Z left alg part sec op act fix hγ ((res _ _).mp xy).2 xi yv).symm⟩
  have eq : Equivariant_d M k b d := by
    intro x y i v xy xi yv
    obtain ⟨_,rfl⟩ := (bi _ _).mp xy
    exact (di _ _).mpr ⟨side.1.output_mem_of_pairMember xi,side.1.1.2 _ _ _ yv xi⟩
  obtain_dep ⟨m,am,mv⟩ := grid_motion Z left side grid ag bg dg ep eq
  obtain_dep ⟨n,inv,rev⟩ := aut_inverse_l zf am
  obtain_dep ⟨δ,lift⟩ := lift_motion Z ox stage.1 inv
  refine ⟨δ,m,am,?_,?_,auto_lift Z lift,fun _ _ _ _ pq xy =>
    (read_motion Z inv lift xy ((rev _ _).mpr pq)).symm⟩
  · exact fun _ _ _ _ pq px qy => ((res _ _).mp (motion_first mv co.1 _ _ _ _ pq px qy)).2
  exact fun _ _ _ _ pq px qy => ((bi _ _).mp (motion_second mv co.2 _ _ _ _ pq px qy)).2.symm

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
