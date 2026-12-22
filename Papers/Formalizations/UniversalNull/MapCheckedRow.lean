import Formalizations.UniversalNull.CheckedRow

/-! Reuse a forced assertion on a checked row when deriving one on a larger row in the very same extension. -/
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
open Forest Insertion YesMetaZFC.SetTheory.InnerModel
variable {n₃ m₃ : Nat} (od : Cond_order_d M D V D) (hb : M.mem b D)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
local_alias "extD" => extension_l M zf D V D

include Z od hb onto in
theoremₛ map_checked_row {φ : Formula 1 n₃} {ψ : Formula 1 m₃}
    (fc : φ.FreeClosed) (gc : ψ.FreeClosed) {v : Fin n₃ → M.Domain}
    (pre : CheckedRow_d M φ v D V b) (u : Fin m₃ → M.Domain)
    (valid : ∀ Ω, ∀ _ : Generic_d M D V D Ω,
      ∀ e : M.Domain → (extD Ω).Domain,
        Function.Injective e →
        (∀ a y, (extD Ω).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y) →
        ∀ ξ : Env (extD Ω) n₃, ξ.bound = e ∘ v → Formula.satisfies ξ φ →
        ∀ η : Env (extD Ω) m₃, η.bound = e ∘ u → Formula.satisfies η ψ) :
    CheckedRow_d M ψ u D V b := by
  obtain_dep ⟨t,ct,force⟩ := pre
  obtain_dep ⟨ρ,checks,names⟩ := check_env_l zf hb u
  refine ⟨ρ.bound,checks,?_⟩
  apply forces_countable_l od zf enum onto ψ gc ⟨ρ.bound,fun _ => D⟩
    (fun i => names (.bound i)) hb (Insertion.proper Z hb)
  intro Ω gs gb η val
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l od zf gs gb
  let ξ : Env (extD Ω) n₃ := ⟨e ∘ v,fun _ => e D⟩
  have h := (forcing_closed_truth_l zf od gs φ fc ⟨t,fun _ => D⟩ ξ
    (fun i => chk _ _ (ct i))).mp ⟨b,gb,force⟩
  exact valid Ω gs e inj full ξ rfl h η (funext fun i =>
    qval_unique_l (val i) (chk _ _ (checks i)))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
