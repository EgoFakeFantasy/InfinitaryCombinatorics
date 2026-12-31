import Formalizations.UniversalNull.ClassPayoff
import Formalizations.UniversalNull.NamedCharge
import Formalizations.UniversalNull.NameChoice
import Formalizations.UniversalNull.PayoffLaw

/-! A single payoff relation records all digits of every value of a named state, including zero values. -/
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
set_predicate StateCode_d / stateCode_m (u t w A) bound in M using I₀ :=
  ⟪∀ x ∈ A, ∀ r, payoff_sat_l(w,u,x,r) ↔ entry_sat_l(x,r,t)⟫

def codeChoice : UnarySchema 3 := {code := closedₛ[stateCode_m_freeClosed] stateCode_m}

theoremₛ code_charge (ch : Charge_d pairs w A R z t) : ∃ u, StateCode_d pairs u t w A := by
  obtainₛ h,fh,id := ⟪x ∈ A ↦ y ∈ A | y = x⟫ using pairs
  obtain_dep ⟨u,send,take⟩ := code_charges Z fh ch
  refine ⟨u,?_⟩
  intro x hx r
  have eq := (id _ _).mpr ⟨hx,rfl⟩
  exact ⟨take _ _ _ eq,send _ _ _ eq⟩

theoremₛ charge_law (ch : Charge_d pairs w A R o t) (code : StateCode_d pairs u t w A)
    (empty : ∀ a, ¬ M.mem a L) (Γ : M.Domain) : PayLaw_d pairs w A R o L Γ u := by
  obtain_dep ⟨_,_,ff⟩ := ch.1
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain_dep ⟨r,_,xr⟩ := ff.2.2 _ hx
    exact ⟨r,(code _ hx _).mpr xr⟩
  · intro x hx r pay
    have xr := (code _ hx _).mp pay
    exact ⟨(ch.2.1 _ _ xr).2.1,(ch.2.1 _ _ xr).2.2,fun _ ⟨a,_,al⟩ => (empty _ al).elim⟩
  intro x hx y hy a r s v m j h k l
  exact ch.2.2 _ _ _ _ _ _ ((code _ hx _).mp h) ((code _ hy _).mp k) ((code _ j.1 _).mp l) m j

include od hb top in
theoremₛ choose_code (nt : NamedCharge_d M w D V b A R o t) :
    ∃ u, Name_d M D u ∧ ∀ Ω, ∀ gs : Generic_d M D V D Ω,
      ∀ e : M.Domain → (atD Ω).Domain, chkD Ω e →
      ∀ H K, valD Ω t H → valD Ω u K → StateCode_d (interp (ezD gs)) K H (e w) (e A) := by
  obtain_dep ⟨a,ca,na,_⟩ := zf_check_l M zf hb A
  obtain_dep ⟨k,ck,nk,_⟩ := zf_check_l M zf hb w
  let ρ : Env M 3 := ⟨Surface.sp_cons t (Surface.sp_cons k (Surface.sp_cons a (Fin.elim0))),fun _ => D⟩
  have names : ∀ i, Name_d M D (ρ.bound i) := Fin.cases nt.1 (Fin.cases nk (Fin.cases na (fun i => i.elim0)))
  obtain_dep ⟨u,nu,pick⟩ := choose_value Z od codeChoice ρ names
  refine ⟨u,nu,?_⟩
  intro Ω gs e chk H K vh vk
  let η : Env (atD Ω) 3 := ⟨Surface.sp_cons H (Surface.sp_cons (e w) (Surface.sp_cons (e A) (Fin.elim0))),fun _ => H⟩
  have vals : ∀ i, valD Ω (ρ.bound i) (η.bound i) := Fin.cases vh (Fin.cases (chk _ _ ck) (Fin.cases (chk _ _ ca) (fun i => i.elim0)))
  have ez := ezD gs
  have law (Y : (atD Ω).Domain) : Formula.satisfies (η.push Y) codeChoice.code.erase ↔
      StateCode_d (interp ez) Y H (e w) (e A) := by
    have eq : codeChoice.code.erase = stateCode_m :=
      Definitional.ClosedFormula.erase_of_open stateCode_m stateCode_m_freeClosed
    rw [eq]
    exact stateCode_sat_l (interp ez) ez.1 (η.push Y)
  obtain_dep ⟨Y,good⟩ := code_charge ez (read_charge Z od gs hb top e chk nt vh)
  exact (law _).mp (pick Ω gs η vals K vk ⟨Y,(law _).mpr good⟩)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
