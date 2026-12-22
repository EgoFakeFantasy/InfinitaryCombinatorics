import Formalizations.UniversalNull.NamedCharge

/-! Convert evaluations of one state name in all generic extensions into a forcing assertion. -/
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

def ChargeView (w b A R z t : M.Domain) : Prop :=
  ∀ Ω, ∀ gs : Generic_d M D V D Ω, ∀ e : M.Domain → (atD Ω).Domain, chkD Ω e →
    Function.Injective e → (∀ x y, (atD Ω).mem y (e x) ↔ ∃ p, M.mem p x ∧ e p = y) →
    ∀ v, valD Ω t v → Charge_d (interp (ezD gs)) (e w) (e A) (e R) (e z) v

include hb top in
theoremₛ force_charge (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (nt : Name_d M D t) (ok : ChargeView Z od w b A R z t) : NamedCharge_d M w D V b A R z t := by
  obtain_dep ⟨k,ck,nk,_⟩ := zf_check_l M zf hb w
  obtain_dep ⟨a,ca,na,_⟩ := zf_check_l M zf hb A
  obtain_dep ⟨s,cs,ns,_⟩ := zf_check_l M zf hb R
  obtain_dep ⟨l,cl,nl,_⟩ := zf_check_l M zf hb z
  refine ⟨nt,k,a,s,l,ck,ca,cs,cl,?_⟩
  let ρ : Env M 5 := ⟨Surface.sp_cons t (Surface.sp_cons k (Surface.sp_cons a (Surface.sp_cons s (Surface.sp_cons l (Fin.elim0))))),fun _ => D⟩
  have names : ∀ i, Name_d M D (ρ.bound i) := Fin.cases nt (Fin.cases nk (Fin.cases na (Fin.cases ns (Fin.cases nl (fun i => i.elim0)))))
  intro p hp ne
  apply forces_countable_l od zf enum onto chargeTest_m chargeTest_m_freeClosed ρ names hp ne
  intro Ω gs gp η val
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l od zf gs (gs.upward _ _ gp hb (top _ hp))
  apply (chargeTest_sat_l (interp (ezD gs)) (ezD gs).1 η).mpr
  change Charge_d (interp (ezD gs)) (η.bound 1) (η.bound 2) (η.bound 3) (η.bound 4) (η.bound 0)
  have ew : η.bound 1 = e w := qval_unique_l (val 1) (chk _ _ ck)
  have ea : η.bound 2 = e A := qval_unique_l (val 2) (chk _ _ ca)
  have er : η.bound 3 = e R := qval_unique_l (val 3) (chk _ _ cs)
  have el : η.bound 4 = e z := qval_unique_l (val 4) (chk _ _ cl)
  rw [ew,ea,er,el]
  exact ok _ gs e chk inj full _ (val 0)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
