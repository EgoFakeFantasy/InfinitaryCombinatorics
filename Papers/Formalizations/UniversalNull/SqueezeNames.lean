import Formalizations.UniversalNull.SqueezeBounds
import Formalizations.UniversalNull.AgreementClass
import Formalizations.UniversalNull.DenseDifferences

/-! One-sided squeeze on a dense meet-closed family. The directed approximations are made in the ground model using the forcing relation. -/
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

open Forest Insertion
variable (ord : Cond_order_d M D R D) (reg : Forest.Regular_d M D R B S z)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b R)

    (ba : Cba_d pairs A E o)
    (nt : NamedCharge_d M w D R b A E o t)
    (nu : NamedCharge_d M w D R b A E o u)
local_alias "atD" => extension_l M zf D R D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "valD" => Qval_d M D R D
local_alias "ezD" => preserves_zfc_l ord Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D R D Ω s (e x)
open Compression
local_alias "agreeAt" => PriceAgreement Z (D := D) (R := R) b t u

def AdditiveName (w b A E o t : M.Domain) : Prop :=
  Name_d M D t ∧
  ∀ Γ, ∀ gs : Generic_d M D R D Γ, ∀ e : M.Domain → (atD Γ).Domain, chkD Γ e →
    Function.Injective e → (∀ x y, (atD Γ).mem y (e x) ↔ ∃ p, M.mem p x ∧ e p = y) →
    ∀ a, valD Γ t a → AdditivePrices Z (ezD gs) e w A E o a

variable (at₁ : AdditiveName Z ord w b A E o t) (at₂ : AdditiveName Z ord w b A E o u)
    (ct : ContinuousName Z ord w b A E t)
    (unit : ∀ x, Bsup_d pairs A E A x → agreeAt x)

include hw ba at₁ at₂ onto hb top unit in
theoremₛ difference_agreement :
    ∃ P, DifferenceClass_d pairs A E o P ∧ ∀ x, M.mem x P ↔ M.mem x A ∧ agreeAt x := by
  obtainₛ P,read := ⟪x ∈ A | samePrice_sat_l(D,R,b,t,u,x)⟫
  have cut x : M.mem x P ↔ M.mem x A ∧ agreeAt x :=
    (read _).trans (and_congr Iff.rfl ⟨read_same_price Z ord hb top,
      force_same_price Z ord enum onto hb top at₁.1 at₂.1⟩)
  refine ⟨P,⟨fun _ h => ((cut _).mp h).1,fun x f => (cut x).mpr ⟨f.1,unit x f⟩,?_⟩,cut⟩
  intro x xp y yp yx n d neg m
  obtain ⟨hx,eqx⟩ := (cut _).mp xp
  obtain ⟨hy,eqy⟩ := (cut _).mp yp
  refine (cut d).mpr ⟨m.1,?_⟩
  intro Γ gs e chk inj all a h va vh
  have nat := image_omega_kp_l e inj all zf (ZF.modelsKP (ZFC.models_zf_l (ezD gs))) hw
  exact subtract_equal Z hw ba (ezD gs) e nat
    (at₁.2 Γ gs e chk inj all a va) (at₂.2 Γ gs e chk inj all h vh)
    hx hy yx neg m (eqx Γ gs e chk inj all a h va vh) (eqy Γ gs e chk inj all a h va vh)

include hw ba at₁ at₂ onto hb top unit ct in
theoremₛ squeeze_names (sub : M.MemberSubset Q A) (closed : StableMeets_d pairs A E Q)
    (dense : RefinesPositive_d M A E o Q)
    (same : ∀ x, M.mem x Q → agreeAt x) (hx : M.mem x A) : agreeAt x := by
  obtain_dep ⟨P,dy,cut⟩ := difference_agreement Z hw ord enum onto hb top ba at₁ at₂ unit
  have qp : M.MemberSubset Q P := fun x h => (cut x).mpr ⟨sub _ h,same x h⟩
  intro Γ gs e chk inj all a h va vh
  have nat := image_omega_kp_l e inj all zf (ZF.modelsKP (ZFC.models_zf_l (ezD gs))) hw
  exact squeeze_bounds Z hw ba (ezD gs) e nat (at₁.2 Γ gs e chk inj all a va)
    (at₂.2 Γ gs e chk inj all h vh) (ct Γ gs e chk inj all a va) dy.1
    (fun _ => approximate_inside Z hw ba dy qp closed dense)
    (fun _ y => ((cut _).mp y).2 Γ gs e chk inj all a h va vh)
    (fun v f => unit v f Γ gs e chk inj all a h va vh) hx

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
