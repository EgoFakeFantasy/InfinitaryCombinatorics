import Formalizations.UniversalNull.MaskedRows

/-! Compare masked two-level means through corresponding threshold events, allowing different panels and arbitrary mask mass. -/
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
open Samples Samples.Pricing Samples.Average Samples.Mesh Birth BooleanZF
open Forest Insertion Samples.Disintegration RandomInput

variable {z₀ z₁ H₀ H₁ A₀' A₁' Q₀ Q₁ : M.Domain}
    (left : ThresholdMeans Z hw B S z μ T₀ A E o X x r)
    (right : ThresholdMeans Z hw K H z₀ ν T₁ A E o Y x s)
    (avail : ∀ n, M.mem n w → ∃ V, DigitCuts_d pairs w A E o X x n V)
    (graph : ∀ n, M.mem n w → ∀ V, DigitCuts_d pairs w A E o X x n V →
      ∃ L, DigitCuts_d pairs w A E o Y x n L ∧ ∀ i d, ent i d L ↔
        ∃ a b, ent i a V ∧ ent a b G ∧ Meet_d pairs A E b W d)
    (step : ∀ a b d u v, M.mem a A → ent a b G → Meet_d pairs A E b W d →
      Expected_d pairs w B S z μ T₀ a u → Expected_d pairs w K H z₀ ν T₁ d v → ValueEq_d M u v)

include left right avail graph step in
theoremₛ threshold_pair : ValueEq_d M r s := by
  obtain_dep ⟨hr,first⟩ := left
  obtain_dep ⟨hs,second⟩ := right
  apply compare_means Z hw hr hs (1+((1+(1+(1+(1+1)))+(1+1)))) (1+((1+(1+(1+(1+1)))+(1+1))))
  intro n
  obtain_dep ⟨V,cuts⟩ := avail _ n.mem
  obtain_dep ⟨L,tests,law⟩ := graph _ n.mem _ cuts
  obtain_dep ⟨f,p,near,low⟩ := first n _ cuts
  obtain_dep ⟨g,q,close,up⟩ := second n _ tests
  refine ⟨f,g,p,q,near,close,?_⟩
  intro i hi u v iu iv
  obtain_dep ⟨d,_,id⟩ := tests.1.2.2 _ hi
  obtain_dep ⟨a,b,ia,ab,m⟩ := (law _ _).mp id
  exact step _ _ _ _ _ (cuts.1.output_mem_of_pairMember ia) ab m (low _ _ _ ia iu) (up _ _ _ id iv)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
