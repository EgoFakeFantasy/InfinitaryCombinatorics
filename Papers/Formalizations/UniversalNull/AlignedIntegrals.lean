import Formalizations.UniversalNull.CheckedProjectionDigits
import Formalizations.UniversalNull.ReopenedColumns
import Formalizations.UniversalNull.MappedExpectation
import Formalizations.UniversalNull.BoundedTower

/-! Commutation of the two integrations in any further universe, for new compatible charges on the checked algebras. -/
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
open RandomInput
variable {Φ Ψ Λ Ξ Δ Θ Φ₁ Ψ₁ Λ₁ Δ₁ y₁ B₁ G₁ H₁ N₁ O₁ : M.Domain}
open Forest Insertion Samples.Pricing
variable {B₀ R₀ K₃ H₀ C₀ S₀ f₀ F₀ G₀ k₀ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (old : RandomStage_d pairs w P B₀ R₀ b₀ K₃ H₀ o A₀ T₀ t₀ W₀ C₀ S₀ c₀ f₀ K₀ E₀ F₀ G₀ k₀ Ψ₁ Φ₁)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (pq : Projection_d pairs B R B₀ R₀ q)
    (sec : Section_d pairs B R B₀ R₀ q Δ)
    (path : InputPath_d pairs K₀ E₀ o Φ₁ Ψ₁ D V z Φ Ψ Δ h)
open Samples Samples.Mesh Samples.Pricing Samples.Average Birth
variable {Q₀ : M.Domain}
    (table₀ : ActualTable_d zf w B₀ R₀ b₀ W₀ t₀ A₀ T₀ K₀ F₀ o E₀ K₃ Q₀ X₀)
    (table : ActualTable_d zf w B R b W t A T D F z V K Q X₁)
open YesMetaZFC.SetTheory.InnerModel Samples.Disintegration
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (ι : M.Domain → N₁.Domain)
    (inj : Function.Injective ι) (full : ∀ q v, N₁.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
local_alias "tar" => kpair_interpretation_l N₁ Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l ι inj full (KP.exists_pair kp) Z'.1
local_alias "im" => image_member_l ι inj full
variable (seq : Nat → N₁.Domain) (surj : Function.Surjective seq)
variable (emb : Embedding_d pairs B q K₃ H₀ o K H L Y)

variable (Λ₀ : kpair_convention_l.Interpretation M) in
set_predicate AlignedIntegrals_d / alignedIntegrals_m (w K₃ H₀ o K H z X₀ X₁ L h) bound in M using Λ₀ :=
  ⟪∀ σ τ, charge_sat_l(w,K₃,H₀,o,σ) → charge_sat_l(w,K,H,z,τ) → marginal_sat_l(L,σ,τ) →
    (∀ x y r, entry_sat_l(x,y,h) → expected_sat_l(w,K,H,z,τ,X₁,y,r) →
      expected_sat_l(w,K₃,H₀,o,σ,X₀,x,r) ∧
      ∀ s, expected_sat_l(w,K₃,H₀,o,σ,X₀,x,s) → valueEq_sat_l(s,r)) ∧
    ∀ u v, sectionIntegral_sat_l(w,K₃,H₀,o,σ,X₀,u) → sectionIntegral_sat_l(w,K,H,z,τ,X₁,v) →
      marginal_sat_l(h,u,v)⟫

include hw py onto old stage pq sec path table₀ table emb Z' inj full surj in
theoremₛ aligned_integrals :
    AlignedIntegrals_d tar (ι w) (ι K₃) (ι H₀) (ι o) (ι K) (ι H) (ι z) (ι X₀) (ι X₁) (ι L) (ι h) := by
  have ag := checked_projection_digits Z Z' ι inj full
    (projected_digits Z hw py enum onto old stage pq sec path table₀ table)
  have real := actual_realizations Z old table₀
  have avail {x} (hx : M.mem x K₀) := reopened_columns Z hw py old table₀ Z' ι inj full seq surj hx
  obtain_dep ⟨ord₀,_,_,base₀,ba,_⟩ := old
  obtain_dep ⟨_,_,_,base,_⟩ := stage
  have eq := Z.1.eq_of_same_members z o (fun a => iff_of_false (base.2.1 a) (base₀.2.1 a))
  subst z
  have nat := image_omega_kp_l ι inj full zf (ZF.modelsKP (ZFC.models_zf_l Z')) hw
  have alg := (boolean_iff Z').mp (transfer_finite_boolean Z Z' ι inj full ba)
  have hom := check_hom Z Z' ι inj full emb.1.toBh_d
  have rel := checked_pull_relation Z pq Z' ι inj full emb base
  intro σ τ cost paid margin
  have atPoint (a b r : N₁.Domain) (ab : Entry_d N₁ a b (ι h))
      (est : Expected_d tar (ι w) (ι K) (ι H) (ι o) τ (ι X₁) b r) :
      Expected_d tar (ι w) (ι K₃) (ι H₀) (ι o) σ (ι X₀) a r ∧
      ∀ s, Expected_d tar (ι w) (ι K₃) (ι H₀) (ι o) σ (ι X₀) a s → ValueEq_d N₁ s r := by
    obtain_dep ⟨x,y,xy,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 ι inj full ab
    have hx := path.1.function.input_mem_of_pairMember xy
    have low := mapped_expectation Z' nat (checked_opens Z Z' ι inj full base) hom rel ag alg cost
      paid margin (avail hx) ab est
    refine ⟨low,?_⟩
    intro s test
    refine expected_unique Z' nat cost ?_ test low
    intro n hn
    obtain_dep ⟨m,hm,rfl⟩ := (full _ _).mp hn
    obtain_dep ⟨V,cut⟩ := digit_cuts Z hw ba ⟨m,hm⟩ (separate_payoffs Z hx ord₀ base₀ enum onto real)
    exact ⟨ι V,checked_digit_cuts Z Z' ι inj full cut⟩
  refine ⟨atPoint,?_⟩
  intro u v left right a b r s ab ar bs
  exact (atPoint a b s ab (section_expected Z' nat right bs)).2 r (section_expected Z' nat left ar)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
