import Formalizations.UniversalNull.RawLeg
import Formalizations.UniversalNull.RangeSquare

/-! Transfer both projection correctness and arbitrary quotient states to the inherited orders of a literal cut. -/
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
variable {Φ Ψ Λ π δ μ₀ : M.Domain}
    (ob : Cond_order_d M B W B) (oe : Cond_order_d M E R E)
    (hq : Projection_d pairs E R B W q) (ht : M.mem t B) (roof : ∀ p, M.mem p B → ent p t W)
    (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
    (fl : fn Φ B D) (rl : Reg_map_d M B W B D V D Φ) (tb : ent t b Φ)
    (first : StateSquare_d M w B W t E R q D V b C S f Φ Ψ)
    (corr : ∀ v i x y, ent v i q → ent i x Φ → ent v y Ψ → ent y x f)
    (low : ProjectSection_d pairs Y N B W π Λ) (up : ProjectSection_d pairs C T E R δ Ψ)
    (bot : Composite_d M Φ I Λ)

include hw od oc pr sec alg old lo hi pg range ob oe hq ht roof hb top fl rl tb first corr low up bot in
theoremₛ range_face (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    LimitFace_d pairs B W t E R q Y N C T g Λ Ψ ∧
      StateSquare_d M w B W t E R q Y N a C T g Λ Ψ := by
  have oy := part_order Z alg old.1 lo.1
  obtain ⟨fi,di,unit⟩ := image_section_map Z sec alg old lo range hb top
  obtain_dep ⟨G,id,second⟩ := image_square Z hw od oc pr sec alg old lo hi pg range enum onto hb top
  have above : Composite_d M Ψ G Ψ := by
    intro p y
    constructor
    · exact fun py => ⟨y,py,(id _ _).mpr ⟨up.2.1.output_mem_of_pairMember py,rfl⟩⟩
    rintro ⟨x,px,xy⟩
    exact ((id _ _).mp xy).2.symm ▸ px
  refine ⟨⟨ob,oe,hq,ht,roof,⟨π,low⟩,⟨δ,up⟩,?_⟩,
    square_through_regular Z hw ob ht roof od hb top fl rl tb enum onto oy lo.2.2.1 lo.2.2.2
      fi (di.regular_l oy) unit first second bot above⟩
  intro v y i j vy vi yj
  obtain_dep ⟨x,_,ix⟩ := fl.2.2 _ (hq.1.output_mem_of_pairMember vi)
  exact (bot _ _).mpr ⟨x,ix,image_projection Z pr sec alg old lo hi pg range
    (corr _ _ _ _ vi ix vy) yj⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
