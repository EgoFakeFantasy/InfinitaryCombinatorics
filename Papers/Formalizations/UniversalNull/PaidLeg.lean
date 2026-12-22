import Formalizations.UniversalNull.CutAdjoints
import Formalizations.UniversalNull.ColumnCost

/-! A relative price for a specified complete embedding, indexed by actual positive carriers. -/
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

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate PaidLeg_d / paidLeg_m (w K L o A R z F) in M using I₀ :=
  ⟪∃ D V b U T c g I, positiveCarrier_sat_l(K,L,o,D,V,b) ∧ positiveCarrier_sat_l(A,R,z,U,T,c) ∧
    projectSection_sat_l(U,T,D,V,g,I) ∧
    (∀ x y, entry_sat_l(x,y,I) ↔ x ∈ D ∧ entry_sat_l(x,y,F)) ∧ fa_sat_l(w,D,V,b,U,T,g)⟫

theoremₛ paid_leg_at (alg : Cba_d pairs K L o) (big : Cba_d pairs A R z)
    (paid : PaidLeg_d pairs w K L o A R z F)
    (lo : PositiveCarrier_d pairs K L o D V b) (hi : PositiveCarrier_d pairs A R z U T c) :
    ∃ g I, ProjectSection_d pairs U T D V g I ∧
      (∀ x y, ent x y I ↔ M.mem x D ∧ ent x y F) ∧ Fa_d pairs w D V b U T g := by
  obtain_dep ⟨D',V',b',U',T',c',g,I,lo',hi',p,read,fa⟩ := paid
  obtain ⟨rfl,rfl,rfl⟩ := carrier_unique Z lo lo' alg
  obtain ⟨rfl,rfl,rfl⟩ := carrier_unique Z hi hi' big
  exact ⟨g,I,p,read,fa⟩

theoremₛ paid_regraph (law : ∀ x y, ent x y R ↔ ent x y T)
    (paid : PaidLeg_d pairs w K L o A R z F) : PaidLeg_d pairs w K L o A T z F := by
  simpa only [PaidLeg_d,PositiveCarrier_d,PositivePart_d,law] using paid

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
