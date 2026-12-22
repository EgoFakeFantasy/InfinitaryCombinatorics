import Formalizations.UniversalNull.ChargePull
import Formalizations.UniversalNull.ForceChargeHit
import Formalizations.UniversalNull.NameChoice

/-! Use the maximum principle for one pullback and identify its positive events at every condition. -/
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
set_predicate PullState_d / pullState_m (u l t w A R z) bound in M using I₀ :=
  ⟪charge_sat_l(w,A,R,z,u) ∧ composite_sat_l(l,t,u)⟫

def pullChoice : UnarySchema 6 := { code := closedₛ[pullState_m_freeClosed] pullState_m }

def NamedCompositeView (b t l u : M.Domain) : Prop :=
  ∀ Ω, Generic_d M D V D Ω → ∀ e : M.Domain → (atD Ω).Domain, chkD Ω e →
    Function.Injective e → (∀ x y, (atD Ω).mem y (e x) ↔ ∃ p, M.mem p x ∧ e p = y) →
      ∀ H K, valD Ω t H → valD Ω u K → Composite_d (atD Ω) (e l) H K

include Z od hb top in
theoremₛ choose_along (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (fl : fn l A B) (nt : NamedCharge_d M w D V b B S o t)
    (make : ∀ Ω, ∀ gs : Generic_d M D V D Ω, ∀ e : M.Domain → (atD Ω).Domain,
      Function.Injective e → (∀ x y, (atD Ω).mem y (e x) ↔ ∃ p, M.mem p x ∧ e p = y) →
      ∀ H, Charge_d (interp (ezD gs)) (e w) (e B) (e S) (e o) H →
      ∃ K, Charge_d (interp (ezD gs)) (e w) (e A) (e R) (e z) K ∧ Composite_d (atD Ω) (e l) H K) :
    ∃ u, NamedCharge_d M w D V b A R z u ∧ NamedCompositeView Z (D := D) (V := V) b t l u ∧
      ∀ x y, ent x y l → ∀ p, M.mem p D →
        (ChargeAt_d M D V b u x p ↔ ChargeAt_d M D V b t y p) := by
  obtain_dep ⟨m,cm,nm,_⟩ := zf_check_l M zf hb l
  obtain_dep ⟨k,ck,nk,_⟩ := zf_check_l M zf hb w
  obtain_dep ⟨a,ca,na,_⟩ := zf_check_l M zf hb A
  obtain_dep ⟨s,cs,ns,_⟩ := zf_check_l M zf hb R
  obtain_dep ⟨d,cd,nd,_⟩ := zf_check_l M zf hb z
  let ρ : Env M 6 := ⟨Surface.sp_cons m (Surface.sp_cons t (Surface.sp_cons k (Surface.sp_cons a (Surface.sp_cons s (Surface.sp_cons d (Fin.elim0)))))),fun _ => D⟩
  have names : ∀ i, Name_d M D (ρ.bound i) := Fin.cases nm (Fin.cases nt.1 (Fin.cases nk (Fin.cases na (Fin.cases ns (Fin.cases nd (fun i => i.elim0))))))
  obtain_dep ⟨u,nu,pick⟩ := choose_value Z od pullChoice ρ names
  have out (Ω) (gs : Generic_d M D V D Ω) (e : M.Domain → (atD Ω).Domain)
      (chk : chkD Ω e) (inj : Function.Injective e)
      (full : ∀ x y, (atD Ω).mem y (e x) ↔ ∃ p, M.mem p x ∧ e p = y)
      (H K) (vh : valD Ω t H) (vk : valD Ω u K) :
      Charge_d (interp (ezD gs)) (e w) (e A) (e R) (e z) K ∧ Composite_d (atD Ω) (e l) H K := by
    let η : Env (atD Ω) 6 := ⟨Surface.sp_cons (e l) (Surface.sp_cons H (Surface.sp_cons (e w) (Surface.sp_cons (e A) (Surface.sp_cons (e R) (Surface.sp_cons (e z) (Fin.elim0)))))),fun _ => H⟩
    have vals : ∀ i, valD Ω (ρ.bound i) (η.bound i) :=
      Fin.cases (chk _ _ cm) (Fin.cases vh (Fin.cases (chk _ _ ck) (Fin.cases (chk _ _ ca) (Fin.cases (chk _ _ cs) (Fin.cases (chk _ _ cd) (fun i => i.elim0))))))
    have ez := ezD gs
    have law (Y : (atD Ω).Domain) : Formula.satisfies (η.push Y) pullChoice.code.erase ↔
        Charge_d (interp ez) (e w) (e A) (e R) (e z) Y ∧ Composite_d (atD Ω) (e l) H Y := by
      have eq : pullChoice.code.erase = pullState_m :=
        Definitional.ClosedFormula.erase_of_open pullState_m pullState_m_freeClosed
      rw [eq]
      exact pullState_sat_l (interp ez) ez.1 (η.push Y)
    obtain_dep ⟨Y,good⟩ := make Ω gs e inj full H
      (read_charge Z od gs hb top e chk nt vh)
    exact (law _).mp (pick Ω gs η vals K vk ⟨Y,(law _).mpr good⟩)
  refine ⟨u,force_charge Z od hb top enum onto nu ?_,fun Ω gs e chk inj full H K vh vk =>
    (out Ω gs e chk inj full H K vh vk).2,?_⟩
  · intro Ω gs e chk inj full K vk
    obtain_dep ⟨H,vh⟩ := name_value_l (R := V) (z := D) (U := Ω) nt.1
    exact (out Ω gs e chk inj full H K vh vk).1
  intro x y xy p hp
  rw [must_hit Z od hb top enum onto nu hp,must_hit Z od hb top enum onto nt.1 hp]
  constructor
  · intro hu Ω gs gp e chk inj full H vh
    obtain_dep ⟨K,vk⟩ := name_value_l (R := V) (z := D) (U := Ω) nu
    obtain_dep ⟨r,xr,pos⟩ := hu Ω gs gp e chk inj full _ vk
    obtain_dep ⟨a,xa,ar⟩ := ((out Ω gs e chk inj full H K vh vk).2 _ _).mp xr
    have xy' := (image_entry_iff_l e inj full (KP.exists_pair kp) (ezD gs).1 _ _ _).mp xy
    have fl' : (atD Ω).IsSetFunctionFromTo (interp (ezD gs)) (e l) (e A) (e B) := image_function_l e inj full fl
    have eq := fl'.1.2 _ _ _ xa xy'
    exact ⟨r,eq ▸ ar,pos⟩
  intro ht Ω gs gp e chk inj full K vk
  obtain_dep ⟨H,vh⟩ := name_value_l (R := V) (z := D) (U := Ω) nt.1
  obtain_dep ⟨r,yr,pos⟩ := ht Ω gs gp e chk inj full _ vh
  have xy' := (image_entry_iff_l e inj full (KP.exists_pair kp) (ezD gs).1 _ _ _).mp xy
  exact ⟨r,((out Ω gs e chk inj full H K vh vk).2 _ _).mpr ⟨e y,xy',yr⟩,pos⟩

include Z od hb top in
theoremₛ choose_pulled (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (aut : Aut_d M A R z l) (nt : NamedCharge_d M w D V b A R z t) :
    ∃ u, NamedCharge_d M w D V b A R z u ∧
      ∀ x y, ent x y l → ∀ p, M.mem p D →
        (ChargeAt_d M D V b u x p ↔ ChargeAt_d M D V b t y p) := by
  obtain_dep ⟨u,nu,_,eq⟩ := choose_along Z od hb top enum onto
    (aut_bij_l Z.1 (KP.exists_pair kp) aut).1.1 nt (A := A) (R := R) (z := z)
    (fun Ω gs e inj full _ ch => charge_pull (ezD gs) (checked_aut Z od gs e inj full aut) ch)
  exact ⟨u,nu,eq⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
