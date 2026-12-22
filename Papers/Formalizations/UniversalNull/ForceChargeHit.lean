import Formalizations.UniversalNull.ForceCharge

/-! Positive forcing of a state value is tested on all generics through that condition. -/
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
open Forest Insertion
variable (od : Cond_order_d M D V D) (oc : Cond_order_d M C S C)
    (pr : Projection_d pairs C S D V f)
    {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω)
open Samples Samples.Pricing
variable (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
local_alias "atD" => extension_l M zf D V D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "valD" => Qval_d M D V D
local_alias "ezD" => preserves_zfc_l od Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D V D Ω s (e x)
open Support Birth
variable {W₀' W₁' Λ Φ Ψ Δ Θ z₀ z₁ : M.Domain}
variable (e : M.Domain → (atD Ω).Domain) (ce : chkD Ω e)
    (inj : Function.Injective e)
    (full : ∀ x y, (atD Ω).mem y (e x) ↔ ∃ a, M.mem a x ∧ e a = y)

def MustHit (M : Structure.{u}) (zf₀ : M.Models ZF) (D V b p t x : M.Domain) : Prop :=
  ∀ Ω, Generic_d M D V D Ω → Ω p → ∀ e : M.Domain → (extension_l M zf₀ D V D Ω).Domain,
    (∀ y s, Check_d M b y s → Qval_d M D V D Ω s (e y)) →
    Function.Injective e → (∀ y u, (extension_l M zf₀ D V D Ω).mem u (e y) ↔ ∃ a, M.mem a y ∧ e a = u) →
    ∀ v, Qval_d M D V D Ω t v → ChargeHit_d (extension_l M zf₀ D V D Ω) v (e x)

include od hb top in
theoremₛ must_hit (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (nt : Name_d M D t) (hp : M.mem p D) : ChargeAt_d M D V b t x p ↔ MustHit M zf D V b p t x := by
  refine ⟨fun force Ω gs gp e chk _ _ v vt => (charge_hit_truth Z od gs hb e chk x vt).mp
    ⟨p,gp,force⟩,?_⟩
  intro always
  obtain_dep ⟨a,ca,na,_⟩ := zf_check_l M zf hb x
  refine ⟨a,ca,?_⟩
  let ρ : Env M 2 := ⟨Surface.sp_cons t (Surface.sp_cons a (Fin.elim0)),fun _ => D⟩
  have names : ∀ i, Name_d M D (ρ.bound i) := Fin.cases nt (Fin.cases na (fun i => i.elim0))
  apply forces_countable_l od zf enum onto chargeHit_m chargeHit_m_freeClosed ρ names hp (proper Z hp)
  intro Ω gs gp η val
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l od zf gs (gs.upward _ _ gp hb (top _ hp))
  apply (chargeHit_sat_l (atD Ω) (ezD gs).1 η).mpr
  change ChargeHit_d (atD Ω) (η.bound 0) (η.bound 1)
  have ex : η.bound 1 = e x := qval_unique_l (val 1) (chk _ _ ca)
  rw [ex]
  exact always _ gs gp e chk inj full _ (val 0)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
