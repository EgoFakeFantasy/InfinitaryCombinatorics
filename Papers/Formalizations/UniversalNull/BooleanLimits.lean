import Formalizations.UniversalNull.CompletedRates
import Formalizations.UniversalNull.DirectLimits

/-! Complete the unions, with no state assumptions on the completed objects. The maps on each edge use the very completions selected for its endpoints. -/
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
variable {Δ Γ Λ Φ Ψ Ξ Θ z₀ z₁ : M.Domain}

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate BooleanLimits_d / booleanLimits_m () bound in M using I₀ :=
  ⟪(∀ θ E A, booleanLine_sat_l(θ,E,A) → ∃ X R K V z U T Φ, booleanLimit_sat_l(θ,E,A,X,R,K,V,z,U,T,Φ)) ∧
    ∀ θ E A B G F X R K₀ V₀ z₀ X₀ R₀ Φ Y T K₁ V₁ z₁ Y₀ R₁ Ψ, booleanLine_sat_l(θ,E,A) →
      booleanLine_sat_l(θ,B,G) → verticalChain_sat_l(θ,E,A,B,G,F) →
      booleanLimit_sat_l(θ,E,A,X,R,K₀,V₀,z₀,X₀,R₀,Φ) → booleanLimit_sat_l(θ,B,G,Y,T,K₁,V₁,z₁,Y₀,R₁,Ψ) →
      ∃ h g J L K, threadMap_sat_l(θ,A,G,F,X,Y,h) ∧ Insertion.projection_sat_l(X,R,Y,T,h) ∧
        Insertion.projection_sat_l(X₀,R₀,Y₀,R₁,g) ∧ section_sat_l(X₀,R₀,Y₀,R₁,g,J) ∧
        embedding_sat_l(X,h,K₁,V₁,z₀,K₀,V₀,L,K) ∧
        (∀ y x, entry_sat_l(y,x,J) ↔ y ∈ Y₀ ∧ entry_sat_l(y,x,L)) ∧
        onPrincipals_sat_l(Φ,Ψ,h,g) ∧
        (∀ I, section_sat_l(X,R,Y,T,h,I) → onPrincipals_sat_l(Ψ,Φ,I,J)) ∧
        ∀ w H, Formula.satisfies_isOmega_iff(w) → (∀ j ∈ θ, ∃ i ∈ θ, j ∈ i) →
          continuousPrices_sat_l(w,θ,E,A,B,G,F,H) →
          ∀ i ∈ θ, ∀ D V b C S f P Q, stackEntry_sat_l(E,B,F,H,i,D,V,b,C,S,f) →
            completedLeg_sat_l(θ,B,G,Y,Y₀,Ψ,i,P) → completedLeg_sat_l(θ,E,A,X,X₀,Φ,i,Q) →
            stateSquare_sat_l(w,D,V,b,C,S,f,Y₀,R₁,Y,X₀,R₀,g,P,Q) ∧
            (fa_sat_l(w,D,V,b,C,S,f) → fa_sat_l(w,Y₀,R₁,Y,X₀,R₀,g))⟫

theoremₛ boolean_limits (enum : Nat → M.Domain) (onto : Function.Surjective enum) : BooleanLimits_d pairs := by
  refine ⟨fun _ _ _ => boolean_limit Z,?_⟩
  rintro θ E A B G F X R K₀ V₀ z₀ X₀ R₀ Φ Y T K₁ V₁ z₁ Y₀ R₁ Ψ ⟨line,upper⟩ ⟨baseLine,lower⟩
    ⟨_,_,maps,proj⟩ ⟨high,up,_⟩ ⟨low,down,_⟩
  obtain_dep ⟨h,m⟩ := make_thread_map Z line baseLine high.1 low.1 maps
  have ph := thread_map_projection Z line baseLine high.1 low.1 high.2.1 low.2.1 maps proj m
  obtain_dep ⟨g,J,L,K,pg,sec,hom,read,onP,onS⟩ := complete_projection Z up down low.2.2 high.2.2 ph
  refine ⟨h,g,J,L,K,m,ph,pg,sec,hom,read,onP,onS,?_⟩
  rintro w H hw lim ⟨tops,issued,crown,steps,cont⟩ i hi D V b C S f P Q a l u
  exact completed_rates Z hw line baseLine maps tops issued crown proj steps cont high low m up down upper lower
    pg onP lim enum onto hi a l u

def booleanLimits : Sentence := ⟨booleanLimits_m,booleanLimits_m_freeClosed⟩

theoremₛ derives_booleanLimits : Derives ZFC booleanLimits := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (booleanLimits_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 (ZFC.models_zf_l z) η).mpr (boolean_limits z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
