import Formalizations.UniversalNull.RunRates

/-! Along an internally continuous chain every earlier-to-later square preserves states and transports relative finite additivity. -/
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
variable {θ θ₀ θ₁ u₂ v₀ v₁ v₂ f₀ f₁ F₀ F₁ D₀ D₁ O₀ O₁ R₀ R₁ S₀ S₁ : M.Domain}

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate StateContinuity_d / stateContinuity_m () bound in M using I₀ :=
  ⟪∀ w θ E A, Formula.satisfies_isOmega_iff(w) → stateChain_sat_l(w,θ,E,A) →
    ∀ k ∈ θ, ∀ r ∈ k, ∀ D V b C S f U T c X R h L I,
      priceLevel_sat_l(E,r,D,V,b,C,S,f) → priceLevel_sat_l(E,k,U,T,c,X,R,h) →
      priceLink_sat_l(A,r,k,L,I) →
      stateSquare_sat_l(w,D,V,b,C,S,f,U,T,c,X,R,h,L,I) ∧
      (fa_sat_l(w,D,V,b,C,S,f) → fa_sat_l(w,U,T,c,X,R,h))⟫

theoremₛ state_continuity (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    StateContinuity_d pairs := by
  intro w θ E A hw chain k hk r rk D V b C S f U T c X R h L I first last map
  have square := chain_square Z hw enum onto chain hk rk first last map
  obtain_dep ⟨od,oc,pr,hb,top,_⟩ := level_face Z chain hk rk first last map
  obtain_dep ⟨_,_,_,_,_,_,other,big⟩ := chain.2.2.2.1 _ hk
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := same_level chain.2.1 other last
  obtain_dep ⟨ou,hc,high,ph,ox⟩ := big
  exact ⟨square,fun old => fa_of_square Z od oc pr hb top enum onto ou ox ph hc high old square⟩

def stateContinuity : Sentence := ⟨stateContinuity_m,stateContinuity_m_freeClosed⟩

theoremₛ derives_stateContinuity : Derives ZFC stateContinuity := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (stateContinuity_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 (ZFC.models_zf_l z) η).mpr (state_continuity z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
