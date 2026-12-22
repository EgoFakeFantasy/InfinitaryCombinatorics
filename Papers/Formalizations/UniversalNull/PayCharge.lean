import Formalizations.UniversalNull.StateCode
import Formalizations.UniversalNull.ForceCharge
import Formalizations.UniversalNull.SelectSectionState

/-! Decode a payoff relation in the extension, using one name for the resulting charge. -/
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

open Forest Insertion Samples.Disintegration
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
open Samples.Pricing

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate DecodedLaw_d / decodedLaw_m (f v w A E o) bound in M using Λ :=
  ⟪charge_sat_l(w,A,E,o,f) ∧ (∀ x ∈ A, ∀ r, payoff_sat_l(w,v,x,r) ↔ entry_sat_l(x,r,f))⟫

def decodedChoice : UnarySchema 5 := {code := closedₛ[decodedLaw_m_freeClosed] decodedLaw_m}

theoremₛ pay_charge (law : PayLaw_d pairs w A E o L G v) :
    ∃ f, DecodedLaw_d pairs f v w A E o := by
  obtainₛ P,space := ⟪w ⟶ w⟫ using pairs
  obtainₛ f,ff,read := ⟪x ∈ A ↦ r ∈ P | payoff_sat_l(w,v,x,r)⟫ using pairs
  case total => exact law.1
  case bound => exact fun _ _ _ pay => (space _).mpr pay.1.1
  case unique => exact fun _ _ _ _ p q => unique_payoff Z p q
  refine ⟨f,⟨⟨P,space,ff⟩,?_,?_⟩,?_⟩
  · intro x r xr
    obtain ⟨hx,pr⟩ := (read _ _).mp xr
    exact ⟨pr.1,(law.2.1 _ hx _ pr).1,(law.2.1 _ hx _ pr).2.1⟩
  · intro x y c r s t xr ys ct m j
    obtain ⟨hx,pr⟩ := (read _ _).mp xr
    obtain ⟨hy,ps⟩ := (read _ _).mp ys
    exact law.2.2 _ hx _ hy _ _ _ _ m j pr ps ((read _ _).mp ct).2
  intro x hx r
  exact ⟨fun h => (read _ _).mpr ⟨hx,h⟩,fun h => ((read _ _).mp h).2⟩

include hb top onto in
theoremₛ named_pay_charge (nv : Name_d M D v)
    (law : ∀ Γ, ∀ gs : Generic_d M D R D Γ, ∀ e : M.Domain → (atD Γ).Domain, chkD Γ e →
      Function.Injective e → (∀ x y, (atD Γ).mem y (e x) ↔ ∃ i, M.mem i x ∧ e i = y) →
      ∀ a, valD Γ v a → ∃ L G, PayLaw_d (interp (ezD gs)) (e w) (e A) (e E) (e o) L G a) :
    ∃ t, NamedCharge_d M w D R b A E o t ∧
      ∀ Γ, ∀ gs : Generic_d M D R D Γ, ∀ e : M.Domain → (atD Γ).Domain, chkD Γ e →
      Function.Injective e → (∀ x y, (atD Γ).mem y (e x) ↔ ∃ i, M.mem i x ∧ e i = y) →
      ∀ a f, valD Γ v a → valD Γ t f → StateCode_d (interp (ezD gs)) a f (e w) (e A) := by
  let args : Fin 4 → M.Domain := Surface.sp_cons w (Surface.sp_cons A (Surface.sp_cons E
    (Surface.sp_cons o (Fin.elim0))))
  obtain_dep ⟨ρ,checks,nm⟩ := check_env_l zf hb args
  obtain_dep ⟨t,name,pick⟩ := choose_value Z ord decodedChoice (ρ.push v)
    (Fin.cases nv (fun i => nm (.bound i)))
  have ok : ∀ Γ, ∀ gs : Generic_d M D R D Γ, ∀ e : M.Domain → (atD Γ).Domain, chkD Γ e →
      Function.Injective e → (∀ x y, (atD Γ).mem y (e x) ↔ ∃ i, M.mem i x ∧ e i = y) →
      ∀ a f, valD Γ v a → valD Γ t f → DecodedLaw_d (interp (ezD gs)) f a (e w) (e A) (e E) (e o) := by
    intro Γ gs e chk ei ef a f va vf
    let η : Env (atD Γ) 4 := ⟨e ∘ args,fun _ => a⟩
    have rd (h : (atD Γ).Domain) : Formula.satisfies ((η.push a).push h) decodedChoice.code.erase ↔
        DecodedLaw_d (interp (ezD gs)) h a (e w) (e A) (e E) (e o) := by
      have eq : decodedChoice.code.erase = decodedLaw_m :=
        Definitional.ClosedFormula.erase_of_open decodedLaw_m decodedLaw_m_freeClosed
      rw [eq]
      exact decodedLaw_sat_l (interp (ezD gs)) (ezD gs).1 ((η.push a).push h)
    obtain_dep ⟨_,_,pr⟩ := law Γ gs e chk ei ef a va
    obtain_dep ⟨h,hh⟩ := pay_charge (ezD gs) pr
    exact (rd f).mp (pick Γ gs (η.push a) (Fin.cases va (fun i => chk _ _ (checks i)))
      f vf ⟨h,(rd h).mpr hh⟩)
  refine ⟨t,force_charge Z ord hb top enum onto name ?_,?_⟩
  · intro Γ gs e chk ei ef f vf
    obtain_dep ⟨a,va⟩ := name_value_l (R := R) (z := D) (U := Γ) nv
    exact (ok Γ gs e chk ei ef a f va vf).1
  intro Γ gs e chk ei ef a f va vf
  exact (ok Γ gs e chk ei ef a f va vf).2

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
