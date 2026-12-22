import Formalizations.UniversalNull.ForceReopening
import YesMetaZFC.Model.Forcing.Truth.CheckGroundExistence

/-! Apply YesMetaZFC's checked environments to a whole row of ground parameters at once. The only semantic construction uses arbitrary countable grounds, with no external well-foundedness requirement. -/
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
variable {n₃ : Nat} (od : Cond_order_d M D V D) (hb : M.mem b D)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)

def CheckedRow_d (M : Structure.{u}) {n : Nat} (φ : Formula 1 n) (v : Fin n → M.Domain)
    (D V b : M.Domain) : Prop :=
  ∃ t : Fin n → M.Domain, (∀ i, Check_d M b (v i) (t i)) ∧
    Forces_d M D V D φ ⟨t,fun _ => D⟩ b

theoremₛ checkedRow_sat_l (ext : Extensional M) {n d}
    (φ : {body : Formula 1 n // body.FreeClosed}) (ρ : Env M d) (v : Fin n → Term d)
    (D V b : Term d) :
    Formula.satisfies ρ (ck_force_at_m φ.val v D V D b b) ↔
      CheckedRow_d M φ.val (fun i => (v i).eval ρ) (D.eval ρ) (V.eval ρ) (b.eval ρ) :=
  ck_force_at_sat_l ext ρ φ.val φ.property v D V D b b

include Z od hb onto in
theoremₛ force_checked_row {φ : Formula 1 n₃} (fc : φ.FreeClosed) (v : Fin n₃ → M.Domain)
    (valid : ∀ Ω, ∀ _ : Generic_d M D V D Ω,
      ∀ e : M.Domain → (extension_l M zf D V D Ω).Domain,
        Function.Injective e →
        (∀ a y, (extension_l M zf D V D Ω).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y) →
        ∀ η : Env (extension_l M zf D V D Ω) n₃,
          η.bound = e ∘ v → Formula.satisfies η φ) : CheckedRow_d M φ v D V b := by
  obtain_dep ⟨ρ,checks,names⟩ := check_env_l zf hb v
  refine ⟨ρ.bound,checks,?_⟩
  apply forces_countable_l od zf enum onto φ fc ⟨ρ.bound,fun _ => D⟩
    (fun i => names (.bound i)) hb (Insertion.proper Z hb)
  intro Ω gs gb η val
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l od zf gs gb
  exact valid Ω gs e inj full η (funext fun i => qval_unique_l (val i) (chk _ _ (checks i)))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
