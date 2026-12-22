import Formalizations.UniversalNull.ChargeLocus
import Formalizations.UniversalNull.ChooseFamily
import Formalizations.UniversalNull.CheckedBoolean
import Formalizations.UniversalNull.OrbitGrid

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

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate ChargeTest_d / chargeTest_m (t w A R z) bound in M using I₀ :=
  ⟪charge_sat_l(w,A,R,z,t)⟫

section
variable (M : Structure.{u})
set_predicate ChargeHit_d / chargeHit_m (t x) bound in M :=
  ⟪∃ r, entry_sat_l(x,r,t) ∧ nonzeroValue_sat_l(r)⟫

set_predicate NamedCharge_d / namedCharge_m (w D V b A R z t) in M :=
  ⟪name_sat_l(D,t) ∧ ∃ k a s l, check_sat_l(b,w,k) ∧ check_sat_l(b,A,a) ∧
    check_sat_l(b,R,s) ∧ check_sat_l(b,z,l) ∧
    force_all_anchor_sat_l[⟨chargeTest_m,chargeTest_m_freeClosed⟩] (rowₛ[t,k,a,s,l],D,V,D)⟫

set_predicate ChargeAt_d / chargeAt_m (D V b t x p) in M :=
  ⟪∃ a, check_sat_l(b,x,a) ∧
    force_closed_read_l[⟨chargeHit_m,chargeHit_m_freeClosed⟩] (rowₛ[t,a],D,V,D,p,D)⟫
end

include Z od hb top gen ce in
theoremₛ read_charge {v : (atD Ω).Domain}
    (nt : NamedCharge_d M w D V b A R z t) (vt : valD Ω t v) :
    Charge_d (interp (ezD gen)) (e w) (e A) (e R) (e z) v := by
  obtain_dep ⟨_,k,a,s,l,ck,ca,cs,cl,force⟩ := nt
  obtain_dep ⟨p,gp⟩ := gen.inhabited
  have gb := gen.upward _ _ gp hb (top _ (gen.proper _ gp).1)
  let ρ : Env M 5 := ⟨Surface.sp_cons t (Surface.sp_cons k (Surface.sp_cons a (Surface.sp_cons s (Surface.sp_cons l (Fin.elim0))))),fun _ => D⟩
  let ξ : Env (atD Ω) 5 := ⟨Surface.sp_cons v (Surface.sp_cons (e w) (Surface.sp_cons (e A) (Surface.sp_cons (e R) (Surface.sp_cons (e z) (Fin.elim0))))),fun _ => v⟩
  have vals : ∀ i, valD Ω (ρ.bound i) (ξ.bound i) :=
    Fin.cases vt (Fin.cases (ce _ _ ck) (Fin.cases (ce _ _ ca) (Fin.cases (ce _ _ cs) (Fin.cases (ce _ _ cl) (fun i => i.elim0)))))
  have ok := (forcing_closed_truth_l zf od gen chargeTest_m chargeTest_m_freeClosed ρ ξ vals).mp
    ⟨b,gb,force b hb (gen.proper _ gb).2⟩
  exact (chargeTest_sat_l (interp (ezD gen)) (ezD gen).1 ξ).mp ok

include Z od hb gen ce in
theoremₛ charge_hit_truth {v : (atD Ω).Domain} (x : M.Domain) (vt : valD Ω t v) :
    (∃ p, Ω p ∧ ChargeAt_d M D V b t x p) ↔ ChargeHit_d (atD Ω) v (e x) := by
  have law a (ca : Check_d M b x a) :=
    let ρ : Env M 2 := ⟨Surface.sp_cons t (Surface.sp_cons a (Fin.elim0)),fun _ => D⟩
    let ξ : Env (atD Ω) 2 := ⟨Surface.sp_cons v (Surface.sp_cons (e x) (Fin.elim0)),fun _ => v⟩
    have vals : ∀ i, valD Ω (ρ.bound i) (ξ.bound i) := Fin.cases vt (Fin.cases (ce _ _ ca) (fun i => i.elim0))
    (forcing_closed_truth_l zf od gen chargeHit_m chargeHit_m_freeClosed ρ ξ vals).trans
      (chargeHit_sat_l (atD Ω) (ezD gen).1 ξ)
  constructor
  · rintro ⟨p,gp,a,ca,h⟩
    exact (law a ca).mp ⟨p,gp,h⟩
  intro hit
  obtain_dep ⟨a,ca,_⟩ := zf_check_l M zf hb x
  obtain_dep ⟨p,gp,h⟩ := (law a ca).mpr hit
  exact ⟨p,gp,a,ca,h⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
