import Formalizations.UniversalNull.CommonRandom

/-! The common full random step over an arbitrary priced projection. The same embedding
transports every old state name and every clopen event and commutes with the old columns. -/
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
open Samples.Pricing RandomInput

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate CommonRandomRule_d / commonRandomRule_m () bound in M using I₀ :=
  ⟪∀ w P D V b E J c q, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    Insertion.projection_sat_l(E,J,D,V,q) → fa_sat_l(w,D,V,b,E,J,q) →
    ∀ K B z A T t W C S y f H O G N k Ψ Φ,
      randomStage_sat_l(w,P,D,V,b,K,B,z,A,T,t,W,C,S,y,f,H,O,G,N,k,Ψ,Φ) →
    ∀ K₁ B₁ A₁ T₁ t₁ W₁ X R y₁ g H₁ O₁ G₁ N₁ l Ψ₁ Φ₁,
      randomStage_sat_l(w,P,E,J,c,K₁,B₁,z,A₁,T₁,t₁,W₁,X,R,y₁,g,H₁,O₁,G₁,N₁,l,Ψ₁,Φ₁) →
    ∀ a a₁, (∀ i, i ∈ a ↔ i ∈ H ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(i,z)) →
      (∀ i, i ∈ a₁ ↔ i ∈ H₁ ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(i,z)) →
      ∃ F p I, commonRandom_sat_l(w,D,V,b,E,J,q,C,H,O,Φ,Ψ,X,H₁,O₁,Φ₁,Ψ₁,z,a,a₁,F,p,I)⟫

theoremₛ common_random_rule (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    CommonRandomRule_d pairs := by
  intro w P D V b E J c q hw py pq paid K B z A T t W C S y f H O G N k Ψ Φ one
    K₁ B₁ A₁ T₁ t₁ W₁ X R y₁ g H₁ O₁ G₁ N₁ l Ψ₁ Φ₁ two a a₁ lo hi
  exact common_random Z hw py enum onto pq paid one two lo hi

def commonRandomRule : Sentence := ⟨commonRandomRule_m,commonRandomRule_m_freeClosed⟩

theoremₛ derives_commonRandomRule : Derives ZFC commonRandomRule := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (commonRandomRule_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 (ZFC.models_zf_l z) η).mpr (common_random_rule z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
