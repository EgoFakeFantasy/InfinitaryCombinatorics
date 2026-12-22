import Formalizations.UniversalNull.RandomFamily

/-! Simultaneously lift all old complete subalgebras along one full random forcing, with the exact old intersection. -/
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
open Samples.Pricing RandomInput

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate AmbientRandom_d / ambientRandom_m () bound in M using I₀ :=
  ⟪∀ w P U L o E J c, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    (∀ x, ¬ x ∈ o) → BooleanZF.cba_sat_l(U,L,o) → positiveCarrier_sat_l(U,L,o,E,J,c) →
    ∃ K B A T t W C S y f H O G N k Ψ Φ ι, randomStage_sat_l(w,P,E,J,c,K,B,o,A,T,t,W,C,S,y,f,H,O,G,N,k,Ψ,Φ) ∧
      BooleanZF.cbh_sat_l(U,L,o,H,O,o,ι) ∧
      (∀ i j x, entry_sat_l(i,x,ι) → entry_sat_l(j,x,ι) → Formula.satisfies_extensionalEq_iff_eq(i,j)) ∧
      (∀ i x, entry_sat_l(i,x,Φ) ↔ i ∈ E ∧ entry_sat_l(i,x,ι)) ∧
      paidLeg_sat_l(w,U,L,o,H,O,o,ι) ∧ extendsPrices_sat_l(w,U,L,o,H,O,o,ι) ∧
      randomFamily_sat_l(w,U,L,o,E,Φ,Ψ,H,O,o,ι)⟫

theoremₛ ambient_random (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    AmbientRandom_d pairs := by
  intro w P U L o E J c hw py empty base part
  obtain_dep ⟨K,B,A,T,t,W,C,S,y,f,H,O,G,N,k,Ψ,Φ,stage⟩ :=
    random_on_carrier Z hw py enum onto base part empty
  obtain_dep ⟨ι,cols⟩ := random_family Z hw py enum onto base stage part
  exact ⟨K,B,A,T,t,W,C,S,y,f,H,O,G,N,k,Ψ,Φ,ι,stage,cols⟩

def ambientRandom : Sentence := ⟨ambientRandom_m,ambientRandom_m_freeClosed⟩

theoremₛ derives_ambientRandom : Derives ZFC ambientRandom := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (ambientRandom_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 (ZFC.models_zf_l z) η).mpr (ambient_random z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
