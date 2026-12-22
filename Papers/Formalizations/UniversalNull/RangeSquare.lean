import Formalizations.UniversalNull.RangeSection
import Formalizations.UniversalNull.RegularRates
import Formalizations.UniversalNull.PathSquare

/-! Identify a diagram square on the raw positive orders with one on the literal image subalgebra. -/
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
open Forest Insertion Samples BooleanZF Compression Support
variable {D' V' b' U' T' c' C' S' R' A' z' H' Q' g' f' : M.Domain}
variable (od : Cond_order_d M D V D) (oc : Cond_order_d M C S C)
    (pr : Projection_d pairs C S D V f) (sec : Section_d pairs C S D V f I)
    (alg : Cba_d pairs A S z) (old : Old_d pairs A S z Q)
    (lo : PositiveCarrier_d pairs Q S z Y N a) (hi : PositiveCarrier_d pairs A S z C T c)
    (pg : CutAdjoint_d pairs C T Y N g)
    (range : ∀ y, M.mem y Y ↔ ∃ i, ent i y I)

include hw od oc pr sec alg old lo hi pg range in
theoremₛ image_square (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V) :
    ∃ J, (∀ p x, ent p x J ↔ M.mem p C ∧ x = p) ∧
      StateSquare_d M w D V b C S f Y N a C T g I J := by
  obtain_dep ⟨J,pj,_,idJ⟩ := identity_section Z C T
  obtain ⟨fi,di,unit⟩ := image_section_map Z sec alg old lo range hb top
  have oy := part_order Z alg old.1 lo.1
  have ou := part_order Z alg (fun _ h => h) hi.1
  have dm : Dmap_d C S C C T C J := by
    refine onto_dense Z ou pj.1 (fun y hy => ⟨y,(idJ _ _).mpr ⟨hy,rfl⟩⟩) ?_
    intro i j x y ix jy
    obtain ⟨hi',rfl⟩ := (idJ _ _).mp ix
    obtain ⟨hj',rfl⟩ := (idJ _ _).mp jy
    exact ((hi.1.2 _ _).trans ((and_iff_right hi').trans (and_iff_right hj'))).symm
  refine ⟨J,idJ,dense_square Z hw od oc pr hb top oy lo.2.2.1 lo.2.2.2 ou pg.1 dm pj.1 fi
    (di.regular_l oy) unit ?_ enum onto⟩
  intro p x i y px pi xy
  obtain ⟨_,rfl⟩ := (idJ _ _).mp px
  exact image_projection Z pr sec alg old lo hi pg range pi xy

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
