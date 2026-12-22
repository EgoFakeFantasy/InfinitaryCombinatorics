import Formalizations.UniversalNull.KeyFactors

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
open Prefix Forest Insertion
open Support
variable (cart : prod X w P) (fam : Family_d pairs w P X F)
variable {Γ Δ Φ Ψ π Γ₁ Γ₂ Δ₁ Δ₂ G₁ G₂ Q₁ Q₂ : M.Domain}
    {f₁ f₂ f₃ g₁ g₂ g₃ h₁ h₂ h₃ : M.Domain}

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate KeyProduct_d / keyProduct_m () bound in M using Λ :=
  ⟪∀ w P X U F F₀ Y L z B R b G Γ Δ W Θ, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    Formula.satisfies_isCartesianProduct_iff(X,w,P) → Prefix.family_sat_l(w,P,X,F) →
    autGroup_sat_l(X,U,F₀) → F₀ ⊆ F → (∀ σ ∈ F₀, fixesKeys_sat_l(σ)) →
    compressedBase_sat_l(w,P,F₀,Y,L,z,B,R,b,G,Γ) → productBases_sat_l(w,P,F₀,z,B,R,Γ,Δ,W,Θ) →
    ∀ i ∈ w, ∃ D V I J Ψ Φ Γ₁ Q B₁ R₁ b₁ G₂ Γ₂ f Θ₁,
      keyInput_sat_l(w,P,F₀,Y,L,z,B,R,b,Γ,i,D,V,I,J,Ψ,Φ,Γ₁,Q,B₁,R₁,b₁,Γ₂) ∧
      compressedBase_sat_l(w,P,F₀,Q,V,z,B₁,R₁,b₁,G₂,Γ₂) ∧ productBases_sat_l(w,P,F₀,z,B₁,R₁,Γ₂,f,W,Θ₁) ∧
      keyRange_sat_l(D,V,z,Φ,Ψ,B₁,Δ,f) ∧
      ∀ j v, entry_sat_l(j,v,Θ₁) ↔ ∃ s, entry_sat_l(j,s,Θ) ∧ entry_sat_l(s,v,Φ)⟫

theoremₛ key_product_step (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    KeyProduct_d pairs := by
  intro w P X U F F₀ Y L z B R b G Γ Δ W Θ hw py cart fam grp sub fix base legs i hi
  obtain_dep ⟨D,V,I,J,Ψ,Φ,Γ₁,Q,B₁,R₁,b₁,G₂,Γ₂,input,next⟩ :=
    key_step Z enum onto w P X U F F₀ Y L z B R b G Γ hw py cart fam grp sub fix base i hi
  obtain_dep ⟨f,Θ₁,out⟩ := key_product Z hw py cart fam sub enum onto base input grp
    fix hi next legs
  exact ⟨D,V,I,J,Ψ,Φ,Γ₁,Q,B₁,R₁,b₁,G₂,Γ₂,f,Θ₁,input,next,out⟩

def keyProduct : Sentence := ⟨keyProduct_m,keyProduct_m_freeClosed⟩

theoremₛ derives_keyProduct : Derives ZFC keyProduct := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (keyProduct_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 (ZFC.models_zf_l z) η).mpr (key_product_step z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
