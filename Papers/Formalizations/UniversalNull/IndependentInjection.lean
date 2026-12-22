import Formalizations.UniversalNull.PositiveRectangle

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

open RandomInput

/-- A single nonzero column testing positive rectangles suffices to reflect equality. -/
theoremₛ independent_injective (ground : BooleanZF.Cba_d pairs I J z)
    (alg : BooleanZF.Cba_d pairs D V z) (hom : BooleanZF.Cbh_d pairs I J z D V z h)
    (rect : PositiveRect_d pairs D V z F h) (by' : ent B y F) (hy : M.mem y D) (nz : B ≠ z) :
    ∀ a c x, ent a x h → ent c x h → a = c := by
  have ff := hom.function
  have reflect {d v} (dv : ent d v h) (eq : v = z) : d = z := by
    subst v
    exact Classical.byContradiction fun nd => rect _ _ _ _ dv by' nd nz
      (BooleanZF.meet_of_le_l pairs alg.order alg.bot_mem hy (alg.bot_le _ hy))
  intro a c x ax cx
  have le {i j} (ix : ent i x h) (jx : ent j x h) : ent i j J := by
    have hi := ff.input_mem_of_pairMember ix
    have hj := ff.input_mem_of_pairMember jx
    obtain ⟨n,neg⟩ := ground.imp _ _ hj ground.bot_mem
    obtain ⟨m,cut⟩ := ground.meet _ _ hi neg.1
    obtain ⟨u,_,nu⟩ := ff.2.2 _ neg.1
    obtain ⟨v,hv,mv⟩ := ff.2.2 _ cut.1
    obtain ⟨vx,vu⟩ := BooleanZF.meet_bounds_d pairs alg.order (hom.meet _ _ _ _ _ _ ix nu mv cut)
    exact (ground.toBoolean_d.neg_test_l pairs hi hj neg cut).mpr (reflect mv
      (alg.toBoolean_d.disjoint_l pairs (ff.output_mem_of_pairMember jx) hv
        (hom.neg _ _ _ _ jx nu neg) vx vu))
  exact ground.order.antisymm _ _ (ff.input_mem_of_pairMember ax) (ff.input_mem_of_pairMember cx)
    (le ax cx) (le cx ax)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
