import Formalizations.UniversalNull.FlatColumns
import Formalizations.UniversalNull.PositiveCarrier

/-! Remove the restriction on the order graph while keeping exactly the same conditions and column. -/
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

include od alg in
theoremₛ regular_raw (part : PositivePart_d M A S z C T)
    (leg : ProjectSection_d pairs C T D V f I) (hb : M.mem b D)
    (top : ∀ p, M.mem p D → ent p b V) (hc : M.mem c C)
    (high : ∀ x, M.mem x C → ent x c S) :
    fn I D C ∧ Reg_map_d M D V D C S C I ∧ ent b c I := by
  have p : Projection_d pairs C S D V f := by
    refine ⟨leg.1.1,leg.1.2.1,?_,?_⟩
    · intro x y i j xi yj xy
      exact leg.1.2.2.1 _ _ _ _ xi yj ((part.2 _ _).mpr
        ⟨leg.1.1.input_mem_of_pairMember xi,leg.1.1.input_mem_of_pairMember yj,xy⟩)
    intro x i xi j hj ji
    obtain_dep ⟨y,hy,yx,yj⟩ := leg.1.2.2.2 _ _ xi _ hj ji
    exact ⟨y,hy,((part.2 _ _).mp yx).2.2,yj⟩
  have s : Section_d pairs C S D V f I := by
    refine ⟨leg.2.1,leg.2.2.1,?_⟩
    intro x i j y xi jy
    exact ((part.2 _ _).trans ((and_iff_right (p.1.input_mem_of_pairMember xi)).trans
      (and_iff_right (leg.2.1.output_mem_of_pairMember jy)))).symm.trans
        (leg.2.2.2 _ _ _ _ xi jy)
  obtain_dep ⟨x,hx,bx⟩ := s.1.2.2 _ hb
  have eq := alg.order.antisymm _ _ ((part.1 _).mp hx).1 ((part.1 _).mp hc).1
    (high _ hx) (section_high Z p s top bx _ hc)
  exact ⟨s.1,section_regular Z od p s,eq ▸ bx⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
