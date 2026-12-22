import Formalizations.UniversalNull.ChangeMoments

/-! After any forcing, old masks suffice to determine the reinterpreted conditional prices of both changes of input. -/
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
open Forest Insertion RandomInput Compression BooleanZF Birth Samples Samples.Disintegration
variable (rand : Full_d pairs w P D R) (reg : Forest.Regular_d M D R B S z)
    (alg : Cba_d pairs B S z)
local_alias "bor" => Borel_d pairs w P
local_alias "rep" => RandomInput.Represents_d pairs w P D
local_alias "cl" => Clopen_d M w P
variable (old : Old_d pairs B S z H)
    (containsClopens : ∀ X, cl X → ∀ x, M.mem x B → rep X x → M.mem x H)

open YesMetaZFC.SetTheory.InnerModel
attribute [local simp] ck_force_at_closed_l

variable (Ω₀ : kpair_convention_l.Interpretation M) in
set_predicate ChangeUniqueness_d / changeUniqueness_m () bound in M using Ω₀ :=
  ⟪(∀ w P D R B S z Λ Δ, Formula.satisfies_isOmega_iff(w) →
      RandomInput.full_sat_l(w,P,D,R) → Forest.regular_sat_l(D,R,B,S,z) →
      closedBook_sat_l(w,P,Λ) → maskBook_sat_l(w,P,D,B,Δ) → futureClopens_sat_l(w,B,Λ,Δ)) ∧
    ∀ w P D R B S z σ I Λ Δ ρ₀ ρ₁, Formula.satisfies_isOmega_iff(w) →
      RandomInput.full_sat_l(w,P,D,R) → Forest.regular_sat_l(D,R,B,S,z) → BooleanZF.cba_sat_l(B,S,z) →
      (∀ P', Formula.satisfies_isPowerSet_iff(P',w) → ∀ X, CantorMass.clopen_sat_l(w,P',X) →
        ∃ a ∈ I, ∃ Y, entry_sat_l(a,Y,Δ) ∧ cores_sat_l(w,P',Λ,Y,X)) → cellPrice_sat_l(w,P,D,B,S,z,σ) →
      interpretsMasks_sat_l(w,P,D,I,Λ,Δ,ρ₀) → interpretsMasks_sat_l(w,P,D,I,Λ,Δ,ρ₁) →
      ∀ X₀ Y₀ σ₀ T₀ A E F₀ q₀ f u₀ χ₀ t₀ X₁ Y₁ σ₁ T₁ C L F₁ q₁ g u₁ χ₁ t₁,
        changedInput_sat_l(w,X₀,Y₀,z,σ₀,T₀,D,R,P,B,S,A,E,F₀,q₀,ρ₀,σ,f,u₀,χ₀,t₀) →
        changedInput_sat_l(w,X₁,Y₁,z,σ₁,T₁,D,R,P,B,S,C,L,F₁,q₁,ρ₁,σ,g,u₁,χ₁,t₁) →
        ∀ x ∈ A, ∀ y ∈ C, (∀ a ∈ I, ∃ r s,
          boxCost_sat_l(A,E,q₀,χ₀,f,x,a,r) ∧ boxCost_sat_l(C,L,q₁,χ₁,g,y,a,s) ∧ valueEq_sat_l(r,s)) →
        crossPrice_sat_l(D,R,P,t₀,t₁,x,y)⟫

theoremₛ change_uniqueness (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    ChangeUniqueness_d pairs := by
  constructor
  · intro w P D R B S z Λ Δ hw rand reg book code
    exact future_clopens Z hw rand.2.1.1 rand reg book code enum onto
  intro w P D R B S z σ I Λ Δ ρ₀ ρ₁ hw rand reg alg covers charge read₀ read₁
    X₀ Y₀ σ₀ T₀ A E F₀ q₀ f u₀ χ₀ t₀ X₁ Y₁ σ₁ T₁ C L F₁ q₁ g u₁ χ₁ t₁
    input₀ input₁ x hx y hy agree
  exact compare_changes Z hw rand reg alg enum onto covers charge read₀ read₁ input₀ input₁ hx hy agree

def changeUniqueness : Sentence := ⟨changeUniqueness_m,changeUniqueness_m_freeClosed⟩

theoremₛ derives_changeUniqueness : Derives ZFC changeUniqueness := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (changeUniqueness_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 (ZFC.models_zf_l z) η).mpr (change_uniqueness z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
