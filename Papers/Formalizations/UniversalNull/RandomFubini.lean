import Formalizations.UniversalNull.PackedOnto

/-! Fubini splitting over a Boolean base. The second factor uses all random conditions in the intermediate extension. -/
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

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate RandomFubini_d / randomFubini_m () bound in M using I₀ :=
  ⟪∀ w P B R b K H z A T t W C S c f D V F E k Ψ Φ I J b₂ K₂ H₂ z₂ A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂ h l,
    Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    booleanStage_sat_l(B,R) →
    randomStage_sat_l(w,P,B,R,b,K,H,z,A,T,t,W,C,S,c,f,D,V,F,E,k,Ψ,Φ) →
    positivePart_sat_l(D,V,z,I,J) →
    randomStage_sat_l(w,P,I,J,b₂,K₂,H₂,z₂,A₂,T₂,t₂,W₂,C₂,S₂,c₂,f₂,D₂,V₂,F₂,E₂,k₂,Ψ₂,Φ₂) →
    bitSplit_sat_l(w,h,l) →
    ∃ r, BooleanZF.cbh_sat_l(D,V,z,D₂,V₂,z₂,r) ∧ Formula.satisfies_isBijectionFromTo_iff(r,D,D₂) ∧
      packedActs_sat_l(w,P,h,l,Φ,Ψ,Φ₂,Ψ₂,r)⟫

theoremₛ random_fubini (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    RandomFubini_d pairs := by
  intro w P B R b K H z A T t W C S c f D V F E k Ψ Φ I J b₂ K₂ H₂ z₂ A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂ h l
    hw py bs stage part stage₂ split
  obtain_dep ⟨I₂,J₂,part₂⟩ := positive_part Z D₂ V₂ z₂
  obtain_dep ⟨r,hom,law⟩ := packing_hom Z hw py stage enum onto part stage₂ part₂ split bs
  have act := packed_actions Z hw py stage enum onto part stage₂ part₂ split hom law
  refine ⟨r,hom,⟨⟨hom.function,?_⟩,packing_surjective Z hw py stage enum onto part stage₂ split bs hom act⟩,act⟩
  intro x y u xu yu
  exact packing_injective Z hw py stage enum onto part stage₂ part₂ split hom law xu yu

def randomFubini : Sentence := ⟨randomFubini_m,randomFubini_m_freeClosed⟩

theoremₛ derives_randomFubini : Derives ZFC randomFubini := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (randomFubini_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 (ZFC.models_zf_l z) η).mpr (random_fubini z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
