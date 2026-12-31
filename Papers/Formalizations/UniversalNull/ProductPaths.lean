import Formalizations.UniversalNull.ProductPath
import Formalizations.UniversalNull.FlatCommutation

/-! State-preserving paths of a common product over a possibly smaller base, with strictly commuting projections, sections and actions. -/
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
set_predicate ProductPaths_d / productPaths_m () bound in M using I₀ :=
  ⟪(∀ w H R B J A S U T p g q r m P b L W D V,
    Formula.satisfies_isOmega_iff(w) → cond_order_sat_l(H,R,H) → cond_order_sat_l(B,J,B) →
    cond_order_sat_l(A,S,A) → Insertion.projection_sat_l(H,R,B,J,p) →
    Insertion.projection_sat_l(B,J,U,T,g) → Insertion.projection_sat_l(A,S,U,T,q) →
    composite_sat_l(p,g,r) → Insertion.projection_sat_l(H,R,U,T,r) → section_sat_l(H,R,B,J,p,P) →
    section_sat_l(A,S,U,T,q,m) → b ∈ B → (∀ i ∈ B, entry_sat_l(i,b,J)) →
    grid_sat_l(B,J,A,S,g,q,L,W) → grid_sat_l(H,R,A,S,r,q,D,V) →
    ∃ I N c n F, productPath_sat_l(w,H,R,B,J,b,p,P,g,r,m,L,W,D,V,I,N,c,n,F)) ∧
    (∀ D p n L α β γ ε ζ, onFirst_sat_l(D,p,n) → Formula.satisfies_isFunctionFromTo_iff(n,D,L) →
      equivariant_sat_l(p,α,β) → pairMotion_sat_l(D,α,γ,ε) → pairMotion_sat_l(L,β,γ,ζ) →
      equivariant_sat_l(n,ε,ζ)) ∧
    ∀ F D L G E I p q r, Formula.satisfies_isFunctionFromTo_iff(F,D,L) →
      Formula.satisfies_isFunctionFromTo_iff(G,L,E) → Formula.satisfies_isFunctionFromTo_iff(I,D,E) →
      onFirst_sat_l(D,p,F) → onFirst_sat_l(L,q,G) → onFirst_sat_l(D,r,I) →
      composite_sat_l(p,q,r) → composite_sat_l(F,G,I)⟫

theoremₛ product_paths (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    ProductPaths_d pairs := by
  refine ⟨?_,?_,?_⟩
  · intro w H R B J A S U T p g q r m P b L W D V hw oh ob oa pr base other comp proj s sec
      hb top mid flat
    exact common_product Z hw oh ob oa pr base other comp mid flat enum onto hb top proj s sec
  · intro D p n L α β γ ε ζ drop fnN ep src dst
    exact equivariant_first Z drop fnN ep src dst
  intro F D L G E I p q r ff fg fi first next last eq
  exact on_first_composition Z ff fg fi first next last eq

def productPaths : Sentence := ⟨productPaths_m,productPaths_m_freeClosed⟩

theoremₛ derives_productPaths : Derives ZFC productPaths := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (productPaths_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 (ZFC.models_zf_l z) η).mpr (product_paths z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
