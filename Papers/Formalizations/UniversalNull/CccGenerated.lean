import Formalizations.UniversalNull.CccSubsup
import Formalizations.UniversalNull.HullLayers

/-! For a ccc algebra the small hull closed under countable joins is already a complete subalgebra. -/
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
open RandomInput
variable (alg : Cba_d pairs B S z) (cc : Ccc_d M pairs w B S z)
    (ia : M.IsInfiniteCardinal pairs w a) (sa : Ground.Level_d pairs w a)
    (reg : M.IsRegularCardinal pairs a)

include hw alg cc sa in
theoremₛ small_closed_hull (xb : M.MemberSubset X B) (size : card X a) :
    ∃ H, M.MemberSubset X H ∧ card H a ∧ Old_d pairs B S z H := by
  have ia : M.IsInfiniteCardinal pairs w a :=
    ⟨sa.1.1,CantorMass.inc Z (sa.1.1.1.transitive.memberSubset sa.1.2.1)⟩
  obtain_dep ⟨H,xh,hb,sh,cover⟩ := hull_layers Z hw alg ia sa xb size
  have two x y (hx : M.mem x H) (hy : M.mem y H) :
      ∃ E, M.mem x E ∧ M.mem y E ∧ HullStep_d pairs w B S z E H := by
    obtainₛ I,pr := ⟪{x,y}⟫
    have ih : M.MemberSubset I H := by
      intro z hz
      rcases (pr _).mp hz with rfl | rfl
      · exact hx
      exact hy
    obtain_dep ⟨E,ie,step⟩ := cover I ih (ZF.finite_countable_l pairs zf hw (Guardrail.finite_pair Z hw pr))
    exact ⟨E,ie _ ((pr _).mpr (.inl rfl)),ie _ ((pr _).mpr (.inr rfl)),step⟩
  refine ⟨H,xh,sh,hb,?_,?_,?_⟩
  · intro I ih x sup
    obtain_dep ⟨J,ji,cnt,q⟩ := ccc_subsup Z alg cc (fun _ m => hb _ (ih _ m)) sup
    obtain_dep ⟨E,je,step⟩ := cover J (fun _ h => ih _ (ji _ h)) cnt
    exact step.2.1 J je cnt _ q
  · intro x hx y hy d m
    obtain_dep ⟨E,xe,ye,step⟩ := two x y hx hy
    exact step.2.2.1 _ xe _ ye _ m
  intro x hx n neg
  obtain_dep ⟨E,xe,_,step⟩ := two x x hx hx
  exact step.2.2.2 _ xe _ neg

include hw alg cc sa in
theoremₛ ccc_generated_size (xb : M.MemberSubset X B) (size : card X a)
    (gen : ∀ H, Old_d pairs B S z H → M.MemberSubset X H → M.MemberSubset B H) : card B a := by
  obtain_dep ⟨H,xh,sh,closed⟩ := small_closed_hull Z hw alg cc sa xb size
  exact CantorMass.trans Z (CantorMass.inc Z (gen H closed xh)) sh

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
