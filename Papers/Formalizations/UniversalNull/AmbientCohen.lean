import Formalizations.UniversalNull.LegPaths
import Formalizations.UniversalNull.HereditaryCohen
import Formalizations.UniversalNull.AmbientPrices

/-! One hereditary Cohen extension preserves all existing priced paths at once, for the very same column embedding. -/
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
variable {θ θ₀ θ₁ Δ Λ Γ Ψ Φ Ω Θ : M.Domain}
variable (oc : M.IsOrdinal c) (sk : M.IsCardinalSuccessor pairs k a)
variable {F₀ F₁ N₀ N₁ R₀ R₁ D₀ D₁ H₀ H₁ h₀ h₁ v₀ v₁ : M.Domain}
variable (col : M.IsSetInjectionFromTo pairs Λ D k)
variable (idx : ∀ i, M.mem i I ↔ Layout_d pairs c u Λ i)
open Forest RandomInput Insertion Samples
variable (reg : M.IsRegularCardinal pairs k) (wk : M.mem w k) (layer : H_d pairs k Γ)
open BooleanZF Support Compression Samples.Pricing

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate AmbientCohen_d / ambientCohen_m () bound in M using I₀ :=
  ⟪∀ w a k Γ T H L z σ, Formula.satisfies_isOmega_iff(w) → Ground.level_sat_l(w,a) →
    Formula.satisfies_isCardinalSuccessor_iff(k,a) → h_sat_l(k,Γ) → T ∈ Γ →
    Formula.satisfies_cardinalLessOrEqual_iff(T,w) → (∃ c, c ∈ T) →
    BooleanZF.cba_sat_l(H,L,z) → H ∈ Γ → Formula.satisfies_cardinalLessOrEqual_iff(H,a) →
    (∃ p ∈ H, ¬ Formula.satisfies_extensionalEq_iff_eq(p,z)) → probability_sat_l(w,H,L,z,σ) →
    (∀ p, ¬ p ∈ z) →
    ∃ A R X G F E W τ, cohenVertex_sat_l(w,T,H,L,z,A,R,z,X,G,F,E,W) ∧
      A ∈ Γ ∧ R ∈ Γ ∧ G ∈ Γ ∧ Formula.satisfies_cardinalLessOrEqual_iff(A,a) ∧
      extendsPrices_sat_l(w,H,L,z,A,R,z,F) ∧ probability_sat_l(w,A,R,z,τ) ∧ marginal_sat_l(F,σ,τ) ∧
      paidLeg_sat_l(w,H,L,z,A,R,z,F) ∧
      ∀ Q, old_sat_l(H,L,z,Q) → ∃ U, old_sat_l(A,R,z,U) ∧ exactImage_sat_l(Q,F,U) ∧
        pathMap_sat_l(w,L,z,Q,H,R,z,U,A,F) ∧ (pricesOver_sat_l(w,L,z,Q,H) → pricesOver_sat_l(w,R,z,U,A))⟫

theoremₛ ambient_cohen (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    AmbientCohen_d pairs := by
  intro w a k Γ T H L z σ hw sa sk layer th st ne alg hh small live price empty
  have ia : M.IsInfiniteCardinal pairs w a := ⟨sa.1.1,inc Z (sa.1.1.1.transitive.memberSubset sa.1.2.1)⟩
  have reg := ZFC.cardinal_succ_regular_l pairs Z hw ia sk
  have wk := sk.1.1.transitive _ sk.2.1 _ sa.1.2.1
  obtain_dep ⟨A,R,X,G,F,E,W,τ,v,ah,rh,gh,size,ext,prob,agree,leg⟩ :=
    cohen_step Z hw reg wk layer enum onto sa sk.2.1 th st ne alg hh small live price empty
  refine ⟨A,R,X,G,F,E,W,τ,v,ah,rh,gh,size,ext,prob,agree,leg,?_⟩
  intro Q old
  obtain_dep ⟨U,sub,image⟩ := exact_image Z alg old v.1 v.2.1
  have path := leg_path Z hw alg old v.1 v.2.1 v.2.2.1 leg enum onto sub image
  exact ⟨U,sub,image,path,prices_forward Z alg old (whole_old Z H L z) old.1
    v.1 sub (whole_old Z A R z) enum onto live path⟩

def ambientCohen : Sentence := ⟨ambientCohen_m,ambientCohen_m_freeClosed⟩

theoremₛ derives_ambientCohen : Derives ZFC ambientCohen := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (ambientCohen_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 (ZFC.models_zf_l z) η).mpr (ambient_cohen z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
