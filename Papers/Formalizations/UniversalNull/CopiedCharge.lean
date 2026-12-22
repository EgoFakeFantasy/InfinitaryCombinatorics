import Formalizations.UniversalNull.CheckedPrice
import Formalizations.UniversalNull.RateAgreement

/-! Two embeddings agreeing on each old argument and internal natural number transport any new charge on the old domain identically. -/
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
open Forest Insertion Samples Samples.Pricing Samples.Disintegration
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC)
    (m₀ m₁ : M.Domain → N₁.Domain)
    (inj₀ : Function.Injective m₀) (inj₁ : Function.Injective m₁)
    (full₀ : ∀ x y, N₁.mem y (m₀ x) ↔ ∃ p, M.mem p x ∧ m₀ p = y)
    (full₁ : ∀ x y, N₁.mem y (m₁ x) ↔ ∃ p, M.mem p x ∧ m₁ p = y)
local_alias "tar" => kpair_interpretation_l N₁ Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))

include Z' inj₀ inj₁ full₀ full₁

theoremₛ copied_function (ff : fn f A B)
    (agree : ∀ x r, ent x r f → m₀ x = m₁ x ∧ m₀ r = m₁ r) :
    m₀ f = m₁ f := by
  have f₀ : N₁.IsSetFunctionFromTo tar (m₀ f) (m₀ A) (m₀ B) := image_function_l m₀ inj₀ full₀ ff
  have f₁ : N₁.IsSetFunctionFromTo tar (m₁ f) (m₁ A) (m₁ B) := image_function_l m₁ inj₁ full₁ ff
  apply f₀.1.1.eq_of_pairMember_iff Z'.1 f₁.1.1
  intro a b
  constructor
  · intro ab
    obtain ⟨x,r,xr,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 m₀ inj₀ full₀ ab
    obtain ⟨same,eq⟩ := agree _ _ xr
    rw [same,eq]
    exact (image_entry_iff_l m₁ inj₁ full₁ (KP.exists_pair kp) Z'.1 _ _ _).mp xr
  intro ab
  obtain ⟨x,r,xr,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 m₁ inj₁ full₁ ab
  obtain ⟨same,eq⟩ := agree _ _ xr
  rw [← same,← eq]
  exact (image_entry_iff_l m₀ inj₀ full₀ (KP.exists_pair kp) Z'.1 _ _ _).mp xr

theoremₛ copied_charge (pf : Charge_d pairs w A R z f)
    (domain : ∀ x, M.mem x A → m₀ x = m₁ x)
    (digits : ∀ x, M.mem x w → m₀ x = m₁ x) :
    m₀ f = m₁ f := by
  obtain_dep ⟨P,_,ff⟩ := pf.1
  apply copied_function Z Z' m₀ m₁ inj₀ inj₁ full₀ full₁ ff
  intro x r xr
  refine ⟨domain _ (ff.input_mem_of_pairMember xr),?_⟩
  have fr := (pf.2.1 _ _ xr).1.1
  exact copied_function Z Z' m₀ m₁ inj₀ inj₁ full₀ full₁ fr fun _ _ nk =>
    ⟨digits _ (fr.input_mem_of_pairMember nk),digits _ (fr.output_mem_of_pairMember nk)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
