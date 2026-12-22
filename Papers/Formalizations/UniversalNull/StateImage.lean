import Formalizations.UniversalNull.StateAverage

/-! The object-theory averaging rule and transport of charge values under the factorization isomorphism. -/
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
open Forest Insertion Samples Samples.Pricing
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (e : M.Domain → N₁.Domain)
local_alias "tar" => kpair_interpretation_l N₁ Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
variable (sur : Function.Surjective e) (rel : ∀ x y, M.mem x y ↔ N₁.mem (e x) (e y))

include sur rel in
theoremₛ charge_image (ch : Charge_d pairs w A R z t) :
    Charge_d tar (e w) (e A) (e R) (e z) (e t) := by
  let ρ : Env M 5 := ⟨Surface.sp_cons t (Surface.sp_cons w (Surface.sp_cons A (Surface.sp_cons R (Surface.sp_cons z (Fin.elim0))))),fun _ => w⟩
  have h := (chargeTest_sat_l pairs Z.1 ρ).mpr ch
  exact (chargeTest_sat_l tar Z'.1 (image_env_l e ρ)).mp ((formula_image_l e sur rel _ ρ).mp h)

include Z Z' sur rel in
theoremₛ charge_hit_image : ChargeHit_d M t x ↔ ChargeHit_d N₁ (e t) (e x) := by
  let ρ : Env M 2 := ⟨Surface.sp_cons t (Surface.sp_cons x (Fin.elim0)),fun _ => x⟩
  exact (chargeHit_sat_l M Z.1 ρ).symm.trans
    ((formula_image_l e sur rel chargeHit_m ρ).trans (chargeHit_sat_l N₁ Z'.1 (image_env_l e ρ)))

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate AverageState_d / averageState_m () bound in M using I₀ :=
  ⟪∀ w D V b A R z t, Formula.satisfies_isOmega_iff(w) → cond_order_sat_l(D,V,D) →
    b ∈ D → (∀ p ∈ D, entry_sat_l(p,b,V)) → orderPrice_sat_l(w,D,V) →
    namedCharge_sat_l(w,D,V,b,A,R,z,t) →
    ∃ f, charge_sat_l(w,A,R,z,f) ∧ ∀ x ∈ A,
      ((∃ r, entry_sat_l(x,r,f) ∧ nonzeroValue_sat_l(r)) ↔ ∃ p ∈ D, chargeAt_sat_l(D,V,b,t,x,p))⟫

def averageState : Sentence := ⟨averageState_m,averageState_m_freeClosed⟩

theoremₛ derives_averageState : Derives ZFC averageState := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  apply (averageState_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 (ZFC.models_zf_l z) η).mpr
  intro w D V b A R o t hw od hb top pr nt
  exact average_state z hw od hb top nt enum onto pr

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
