import Formalizations.UniversalNull.CutPrinting
import Formalizations.UniversalNull.EmbeddingFactor

/-! All arrows with support below a retained mark factor at its lower algebra. The factor preserves all old tag values. -/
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
variable (base : BooleanZF.Cba_d pairs B S z) (alg : BooleanZF.Cba_d pairs A T z)
    (hom : BooleanZF.Cbh_d pairs B S z A T z Φ)
    (inj : ∀ x y t, ent x t Φ → ent y t Φ → x = y)
    (num : TaggedTop_d pairs E v A T z f)
    (thin : ∀ p, M.mem p F ↔ M.mem p E ∧ ent m p L)
    (image : ∀ p x, ent p x f → (ent m p L ↔ ∃ y, ent y x Φ))
variable (ok : Printable_d pairs w a k θ E v h)
    (fits : FitsMarks_d M u θ E v h I L)
    (initial : ∀ j, M.mem j J ↔ M.mem j I ∧ M.mem j m)
    (price : Probability_d pairs w A T z σ)
    (num' : TaggedTop_d pairs F v B S z g)
    (law : ∀ p y, ent p y g ↔ ∃ x, ent p x f ∧ ent y x Φ)

variable (rk : Or_subset_rank_d pairs X θ r)
    (hm : M.mem m I) (am : ent α m r)
    (src : Placed_d pairs c u Λ i e Y η s G V l U)
    (good : Printable_d pairs w a k η G V l)
    (read : TaggedTop_d pairs G V C R z t)
    (incl : BooleanZF.Cbh_d pairs C R z A T z Ψ)
    (one : ∀ x y p, ent x p Ψ → ent y p Ψ → x = y)
    (retain : KeepsTags_d M s l t r h f Ψ)

include hom num image fits rk hm am src good read incl retain in
theoremₛ low_range (low : M.MemberSubset Y α) :
    ∀ x p, ent x p Ψ → ∃ y, ent y p Φ := by
  intro x p xp
  by_cases eq : x = z
  · subst x
    exact ⟨z,(incl.function.1.2 _ _ _ incl.zero xp) ▸ hom.zero⟩
  obtain_dep ⟨β,hβ,bx⟩ := has_tag_value Z src good read (incl.function.input_mem_of_pairMember xp) eq
  exact below_mark Z num image fits rk hm am (low _ hβ) (retain _ _ _ bx xp)

include base alg hom inj num image fits law rk hm am src good read incl one retain in
theoremₛ tag_factor (low : M.MemberSubset Y α) :
    ∃ Θ, BooleanZF.Cbh_d pairs C R z B S z Θ ∧ (∀ x y p, ent x p Θ → ent y p Θ → x = y) ∧
      KeepsTags_d M s l t r h g Θ ∧ Composite_d M Θ Φ Ψ := by
  obtain_dep ⟨Θ,arrow,act⟩ := embedding_factor Z base alg hom inj incl
    (low_range Z hom num image fits rk hm am src good read incl retain low)
  refine ⟨Θ,arrow,?_,?_,?_⟩
  · intro x y b xb yb
    obtain_dep ⟨p,xp,bp⟩ := (act _ _).mp xb
    obtain_dep ⟨q,yq,bq⟩ := (act _ _).mp yb
    obtain rfl := hom.function.1.2 _ _ _ bp bq
    exact one _ _ _ xp yq
  · intro β x y bx xy
    obtain_dep ⟨p,xp,yp⟩ := (act _ _).mp xy
    exact (cut_tags Z hom law r h).2 _ _ _ (retain _ _ _ bx xp) yp
  intro x p
  constructor
  · intro xp
    obtain_dep ⟨b,_,xb⟩ := arrow.function.2.2 _ (incl.function.input_mem_of_pairMember xp)
    obtain_dep ⟨q,xq,bq⟩ := (act _ _).mp xb
    exact ⟨b,xb,(incl.function.1.2 _ _ _ xq xp) ▸ bq⟩
  rintro ⟨b,xb,bp⟩
  obtain_dep ⟨q,xq,bq⟩ := (act _ _).mp xb
  exact hom.function.1.2 _ _ _ bq bp ▸ xq

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
