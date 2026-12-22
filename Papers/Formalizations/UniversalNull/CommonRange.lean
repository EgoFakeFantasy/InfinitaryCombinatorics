import Formalizations.UniversalNull.ImageSpeed
import Formalizations.UniversalNull.ValuedPull

/-! Read any strictly positive probability in another presentation of the same complete image. -/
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
open Forest RandomInput Insertion Samples
variable (src : BooleanZF.Cba_d pairs A R o)
    (alg : BooleanZF.Cba_d pairs B T z)
    (big : BooleanZF.Cba_d pairs U L z)
    (srcHom : BooleanZF.Cbh_d pairs A R o U L z F)
    (fi : ∀ x y p, ent x p F → ent y p F → x = y)
    (image : ∀ y, M.mem y X ↔ ∃ x, ent x y F)
    (dstHom : BooleanZF.Cbh_d pairs B T z U L z G)
    (gi : ∀ x y p, ent x p G → ent y p G → x = y)
    (other : ∀ y, M.mem y X ↔ ∃ x, ent x y G)

include src alg big srcHom fi image dstHom gi other in
theoremₛ common_range_price (prob : Probability_d pairs w A R o σ) :
    ∃ j, Probability_d pairs w B T z j ∧
      ∀ x y p, ent x p F → ent y p G → ∀ r, ent x r σ ↔ ent y r j := by
  obtainₛ Φ,fg,read := ⟪x ∈ A ↦ y ∈ B | ∃ p, entry_sat_l(x,p,F) ∧ entry_sat_l(y,p,G)⟫ using pairs
  case total =>
    intro x hx
    obtain_dep ⟨p,_,xp⟩ := srcHom.function.2.2 _ hx
    obtain_dep ⟨y,yp⟩ := (other _).mp ((image _).mpr ⟨x,xp⟩)
    exact ⟨y,p,xp,yp⟩
  case unique =>
    rintro x _ a b ⟨p,xp,ap⟩ ⟨q,xq,bq⟩
    exact gi _ _ _ ap (srcHom.function.1.2 _ _ _ xq xp ▸ bq)
  case bound =>
    rintro x y _ ⟨_,_,yp⟩
    exact dstHom.function.input_mem_of_pairMember yp
  have put x y p (xp : ent x p F) (yp : ent y p G) :=
    (read x y).mpr ⟨srcHom.function.input_mem_of_pairMember xp,p,xp,yp⟩
  have bj : M.IsSetBijectionFromTo pairs Φ A B := by
    refine ⟨⟨fg,?_⟩,?_⟩
    · intro a b y ay by'
      obtain_dep ⟨_,p,ap,yp⟩ := (read _ _).mp ay
      obtain_dep ⟨_,q,bq,yq⟩ := (read _ _).mp by'
      exact fi _ _ _ ap (dstHom.function.1.2 _ _ _ yq yp ▸ bq)
    intro y hy
    obtain_dep ⟨p,_,yp⟩ := dstHom.function.2.2 _ hy
    obtain_dep ⟨x,xp⟩ := (image _).mp ((other _).mpr ⟨y,yp⟩)
    exact ⟨x,srcHom.function.input_mem_of_pairMember xp,put x y p xp yp⟩
  have iso a b x y (ax : ent a x Φ) (by' : ent b y Φ) : ent x y T ↔ ent a b R := by
    obtain_dep ⟨_,p,ap,xp⟩ := (read _ _).mp ax
    obtain_dep ⟨_,q,bq,yq⟩ := (read _ _).mp by'
    exact (embedding_le Z alg big dstHom gi xp yq).trans (embedding_le Z src big srcHom fi ap bq).symm
  obtain_dep ⟨j,pj,same⟩ := carry_probability Z src alg bj iso prob
  exact ⟨j,pj,fun x y p xp yp => same x y (put x y p xp yp)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
