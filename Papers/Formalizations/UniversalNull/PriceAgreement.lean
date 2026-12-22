import Formalizations.UniversalNull.PriceDifference
import Formalizations.UniversalNull.SectionIteration

/-! The equality locus is a ground set even though its test ranges over generic extensions. The two directions use truth and completeness of forcing. -/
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
open Compression

variable (M : Structure.{u}) in
set_predicate PriceTest_d / priceTest_m (t u x) bound in M :=
  ⟪equalPrice_sat_l(t,u,x)⟫

variable (M : Structure.{u}) in
set_predicate SamePrice_d / samePrice_m (D R b t u x) in M :=
  ⟪∃ a, check_sat_l(b,x,a) ∧
    force_all_anchor_sat_l[⟨priceTest_m,priceTest_m_freeClosed⟩] (rowₛ[t,u,a],D,R,D)⟫

def PriceAgreement (b t u x : M.Domain) : Prop :=
  ∀ Γ, Generic_d M D R D Γ → ∀ e : M.Domain → (atD Γ).Domain, chkD Γ e →
    Function.Injective e → (∀ x y, (atD Γ).mem y (e x) ↔ ∃ p, M.mem p x ∧ e p = y) →
    ∀ a h, valD Γ t a → valD Γ u h → EqualPrice_d (atD Γ) a h (e x)

def ContinuousName (w b A E t : M.Domain) : Prop :=
  ∀ Γ, ∀ gs : Generic_d M D R D Γ, ∀ e : M.Domain → (atD Γ).Domain, chkD Γ e →
    Function.Injective e → (∀ x y, (atD Γ).mem y (e x) ↔ ∃ p, M.mem p x ∧ e p = y) →
    ∀ a, valD Γ t a → ContinuousPrices Z (ezD gs) e w A E a

local_alias "agreeAt" => PriceAgreement Z (D := D) (R := R) b t u
variable (ct : ContinuousName Z ord w b A E t) (cu : ContinuousName Z ord w b A E u)

include hb top ord in
theoremₛ read_same_price (same : SamePrice_d M D R b t u x) : agreeAt x := by
  obtain_dep ⟨a,ca,test⟩ := same
  intro Γ gs e chk _ _ h k vh vk
  obtain_dep ⟨p,gp⟩ := gs.inhabited
  have gb := gs.upward _ _ gp hb (top _ (gs.proper _ gp).1)
  let ρ : Env M 3 := ⟨Surface.sp_cons t (Surface.sp_cons u (Surface.sp_cons a (Fin.elim0))),fun _ => D⟩
  let η : Env (atD Γ) 3 := ⟨Surface.sp_cons h (Surface.sp_cons k (Surface.sp_cons (e x) (Fin.elim0))),fun _ => h⟩
  have vals : ∀ i, valD Γ (ρ.bound i) (η.bound i) :=
    Fin.cases vh (Fin.cases vk (Fin.cases (chk _ _ ca) (fun i => i.elim0)))
  exact (priceTest_sat_l (atD Γ) (ezD gs).1 η).mp
    ((forcing_closed_truth_l zf ord gs priceTest_m priceTest_m_freeClosed ρ η vals).mp
      ⟨b,gb,test _ hb (gs.proper _ gb).2⟩)

include hb top ord onto in
theoremₛ force_same_price (nt' : Name_d M D t) (nu' : Name_d M D u) (same : agreeAt x) :
    SamePrice_d M D R b t u x := by
  obtain_dep ⟨a,ca,na,_⟩ := zf_check_l M zf hb x
  refine ⟨a,ca,?_⟩
  let ρ : Env M 3 := ⟨Surface.sp_cons t (Surface.sp_cons u (Surface.sp_cons a (Fin.elim0))),fun _ => D⟩
  have names : ∀ i, Name_d M D (ρ.bound i) :=
    Fin.cases nt' (Fin.cases nu' (Fin.cases na (fun i => i.elim0)))
  intro p hp ne
  apply forces_countable_l ord zf enum onto priceTest_m priceTest_m_freeClosed ρ names hp ne
  intro Γ gs gp η val
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l ord zf gs (gs.upward _ _ gp hb (top _ hp))
  apply (priceTest_sat_l (atD Γ) (ezD gs).1 η).mpr
  change EqualPrice_d (atD Γ) (η.bound 0) (η.bound 1) (η.bound 2)
  have eq : η.bound 2 = e x := qval_unique_l (val 2) (chk _ _ ca)
  rw [eq]
  exact same Γ gs e chk inj full _ _ (val 0) (val 1)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
