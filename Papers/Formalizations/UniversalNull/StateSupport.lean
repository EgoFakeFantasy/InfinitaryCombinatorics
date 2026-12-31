import Formalizations.UniversalNull.FibreForcing
import Formalizations.UniversalNull.NamedCharge

/-! Represent the positivity events by a ground relation so that the lower forcing can choose one state uniformly. -/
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
variable (hc : M.mem c C) (high : ∀ p, M.mem p C → ent p c S)
    (nt : NamedCharge_d M w C S c A R z t)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (fa : Fa_d pairs w D V b C S f)
local_alias "ez" => preserves_zfc_l od Z gen
local_alias "en" => Entry_d (atD Ω)

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate ExactSupport_d / exactSupport_m (v X E w A R z) bound in M using I₀ :=
  ⟪charge_sat_l(w,A,R,z,v) ∧ ∀ x ∈ A, ((∃ r, entry_sat_l(x,r,v) ∧ nonzeroValue_sat_l(r)) ↔
    ∃ p ∈ X, entry_sat_l(p,x,E))⟫

def supportChoice : UnarySchema 6 := {code := closedₛ[exactSupport_m_freeClosed] exactSupport_m}

def AverageView (D V b C S c f A t u : M.Domain) : Prop :=
  ∀ Ω, Generic_d M D V D Ω → ∀ e : M.Domain → (atD Ω).Domain, chkD Ω e →
    Function.Injective e → (∀ x y, (atD Ω).mem y (e x) ↔ ∃ p, M.mem p x ∧ e p = y) →
    ∀ v, valD Ω u v → ∀ x, M.mem x A → (ChargeHit_d (atD Ω) v (e x) ↔
      ∃ p, M.mem p C ∧ Accepted M f Ω p ∧ ChargeAt_d M C S c t x p)

include Z in
theoremₛ support_graph (C S c t A : M.Domain) :
    ∃ E, ∀ p, M.mem p C → ∀ x, M.mem x A → (ent p x E ↔ ChargeAt_d M C S c t x p) := by
  obtainₛ U,join := ⟪C ∪ A⟫
  obtainₛ E,graph,cut := ⟪p,x ∈ U | chargeAt_sat_l(C,S,c,t,x,p)⟫ using pairs
  exact ⟨E,fun p hp x hx => (cut _ _).trans ⟨fun h => h.2.2,
    fun h => ⟨(join _).mpr (.inl hp),(join _).mpr (.inr hx),h⟩⟩⟩

include od gen inj full in
theoremₛ support_image {X' : (atD Ω).Domain}
    (src : ∀ y, (atD Ω).mem y X' ↔ ∃ p, M.mem p C ∧ Accepted M f Ω p ∧ e p = y)
    (cut : ∀ p, M.mem p C → ∀ x, M.mem x A → (ent p x E ↔ ChargeAt_d M C S c t x p))
    (hx : M.mem x A) :
    (∃ p, (atD Ω).mem p X' ∧ en p (e x) (e E)) ↔
      ∃ p, M.mem p C ∧ Accepted M f Ω p ∧ ChargeAt_d M C S c t x p := by
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) (ez).1
  constructor
  · rintro ⟨q,hq,qx⟩
    obtain_dep ⟨p,hp,ap,rfl⟩ := (src _).mp hq
    exact ⟨p,hp,ap,(cut p hp x hx).mp ((edge _ _ _).mpr qx)⟩
  rintro ⟨p,hp,ap,pos⟩
  exact ⟨e p,(src _).mpr ⟨p,hp,ap,rfl⟩,(edge _ _ _).mp ((cut _ hp _ hx).mpr pos)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
