import Formalizations.UniversalNull.CheckedExpectation
import Formalizations.UniversalNull.ForceFloor

/-! Forcing preserves the value even when the new representation and the codes of the old prices change. -/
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
open Samples Samples.Pricing Samples.Average Samples.Mesh Birth BooleanZF
variable {α₀ β₀ γ₀ β₁ α₁ τ₀ τ₁ χ φ Ω : M.Domain}
variable (alg : Cba_d pairs B S z) (tab : Pricing.Table_d M w A B T)
    (hx : M.mem x A) (n : Mesh Z hw)
variable (cuts : DigitCuts_d pairs w B S z T x n.val V)
    (pan : Panel_d pairs B S z J F)
    (col : Column_d pairs w J F T x f)
    (cost : Charge_d pairs w B S z σ)
    (paid : Profile_d pairs w n.val h)
    (read : ∀ i r, ent i r h ↔ ∃ v, ent i v V ∧ ent v r σ)
open Forest Insertion
variable (ord : Cond_order_d M D R D) (reg : Forest.Regular_d M D R B S z)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b R)
open RandomInput Samples.Disintegration YesMetaZFC.SetTheory.InnerModel
local_alias "ip" => fun {N : Structure.{u}} (zz : N.Models ZFC) =>
  kpair_interpretation_l N zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
attribute [local simp] ck_force_at_closed_l

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate Reevaluate_d / reevaluate_m (w B S z σ T x r) bound in M using Λ :=
  ⟪∀ τ s, charge_sat_l(w,B,S,z,τ) →
    (∀ v a b, entry_sat_l(v,a,σ) → entry_sat_l(v,b,τ) → valueEq_sat_l(a,b)) →
    expected_sat_l(w,B,S,z,τ,T,x,s) → valueEq_sat_l(r,s)⟫

variable (M : Structure.{u}) in
set_predicate ExpectationPersists_d / expectationPersists_m (w B S z σ T x r) in M :=
  ⟪∀ E R d, cond_order_sat_l(E,R,E) → d ∈ E →
    checkedRow_sat_l[⟨reevaluate_m,reevaluate_m_freeClosed⟩]
      (rowₛ[w,B,S,z,σ,T,x,r],E,R,d)⟫

include hw cost onto in
theoremₛ force_expectation
    (avail : ∀ n, M.mem n w → ∃ V, DigitCuts_d pairs w B S z T x n V)
    (est : Expected_d pairs w B S z σ T x r) :
    ExpectationPersists_d M w B S z σ T x r := by
  intro E R d od hd
  apply force_checked_row Z od hd enum onto reevaluate_m_freeClosed
  intro Ω gs e inj full η eq
  have zz := preserves_zfc_l od Z gs
  have nat := image_omega_kp_l e inj full zf (ZF.modelsKP (ZFC.models_zf_l zz)) hw
  apply (reevaluate_sat_l (ip zz) zz.1 η).mpr
  rcases η with ⟨v,free⟩
  dsimp only at eq ⊢
  subst v
  intro τ s price agree expected
  exact checked_expectation Z hw zz e inj full nat cost est avail price agree expected

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
