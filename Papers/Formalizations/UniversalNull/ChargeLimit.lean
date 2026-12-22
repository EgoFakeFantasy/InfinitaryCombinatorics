import Formalizations.UniversalNull.ChargeSheets
import Formalizations.UniversalNull.StateLimit
import Formalizations.UniversalNull.CheckCharge
import Formalizations.UniversalNull.ForceCharge

/-! One name on the full target agrees with every directed earlier charge, including when the target is a newly recompleted algebra. -/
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
open Forest Insertion Samples Samples.Pricing Samples.Disintegration Birth BooleanZF
variable {Γ Ψ Φ : M.Domain}
variable (od : Cond_order_d M D V D) (alg : Cba_d pairs A R z)
    (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
local_alias "atD" => extension_l M zf D V D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "valD" => Qval_d M D V D
local_alias "ezD" => preserves_zfc_l od Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D V D Ω s (e x)
open Samples.Average
variable (nt : NamedCharge_d M w D V b A R z t)

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate JointCharge_d / jointCharge_m (K G w A R z) bound in M using I₀ :=
  ⟪charge_sat_l(w,A,R,z,K) ∧ ∀ I H, entry_sat_l(I,H,G) → agrees_sat_l(H,I,K)⟫

set_predicate ChargeSystem_d / chargeSystem_m (w D V b A R z F) in M using I₀ :=
  ⟪(∃ I v, entry_sat_l(I,v,F)) ∧
    (∀ I v, entry_sat_l(I,v,F) → ∃ B S o, BooleanZF.cba_sat_l(B,S,o) ∧
      inclusion_sat_l(B,S,o,A,R,z,I) ∧ namedCharge_sat_l(w,D,V,b,B,S,o,v)) ∧
    ∀ I v J t, entry_sat_l(I,v,F) → entry_sat_l(J,t,F) →
      ∃ K u L N, entry_sat_l(K,u,F) ∧ composite_sat_l(L,K,I) ∧ composite_sat_l(N,K,J) ∧
        namedAgreement_sat_l(D,V,b,v,L,u) ∧ namedAgreement_sat_l(D,V,b,t,N,u)⟫
end

def jointChargeChoice : UnarySchema 5 :=
  {code := closedₛ[jointCharge_m_freeClosed] jointCharge_m}

variable (sys : ChargeSystem_d pairs w D V b A R z F)

include hw od alg hb top sys in
theoremₛ joint_charge {Ω} (gs : Generic_d M D V D Ω)
    (e : M.Domain → (atD Ω).Domain) (chk : chkD Ω e) (inj : Function.Injective e)
    (full : ∀ x y, (atD Ω).mem y (e x) ↔ ∃ a, M.mem a x ∧ e a = y)
    {G : (atD Ω).Domain}
    (read : ∀ i H, Entry_d (atD Ω) i H G ↔ ∃ I v, ent I v F ∧ e I = i ∧ valD Ω v H) :
    ∃ K, JointCharge_d (interp (ezD gs)) K G (e w) (e A) (e R) (e z) := by
  obtain_dep ⟨ne,src,dir⟩ := sys
  have zz := ezD gs
  have hn := image_omega_kp_l e inj full zf (ZF.modelsKP (ZFC.models_zf_l zz)) hw
  have ba := (boolean_iff zz).mp (transfer_finite_boolean Z zz e inj full alg)
  have val I v (iv : ent I v F) : ∃ W, valD Ω v W := by
    obtain_dep ⟨_,_,_,_,_,nv⟩ := src _ _ iv
    exact name_value_l nv.1
  apply assemble_charges zz hn ba
  · obtain_dep ⟨I,v,iv⟩ := ne
    obtain_dep ⟨W,vw⟩ := val _ _ iv
    exact ⟨e I,W,(read _ _).mpr ⟨I,v,iv,rfl,vw⟩⟩
  · intro i H ih
    obtain_dep ⟨I,v,iv,rfl,vh⟩ := (read _ _).mp ih
    obtain_dep ⟨B,S,o,small,inc,nv⟩ := src _ _ iv
    exact ⟨e B,e S,e o,transfer_finite_boolean Z zz e inj full small,
      transfer_inclusion Z zz e inj full inc,read_charge Z od gs hb top e chk nv vh⟩
  intro i H j K ih jk
  obtain_dep ⟨I,v,iv,rfl,vh⟩ := (read _ _).mp ih
  obtain_dep ⟨J,t,jt,rfl,tk⟩ := (read _ _).mp jk
  obtain_dep ⟨B,u,L,N,bu,lb,nb,vl,tn⟩ := dir _ _ _ _ iv jt
  obtain_dep ⟨W,uw⟩ := val _ _ bu
  exact ⟨e B,W,(read _ _).mpr ⟨B,u,bu,rfl,uw⟩,
    summand_follows Z od hb top gs e chk inj full lb vl vh uw,
    summand_follows Z od hb top gs e chk inj full nb tn tk uw⟩

include hw od alg hb top onto sys in
theoremₛ charge_limit :
    ∃ t, NamedCharge_d M w D V b A R z t ∧ ∀ I v, ent I v F → NamedAgreement_d M D V b v I t := by
  have namesF I v (iv : ent I v F) : Name_d M D v := by
    obtain_dep ⟨_,_,_,_,_,ch⟩ := sys.2.1 _ _ iv
    exact ch.1
  obtain_dep ⟨G,ng,read⟩ := relation_name Z od hb namesF
  obtain_dep ⟨wN,cw,nw,_⟩ := zf_check_l M zf hb w
  obtain_dep ⟨AN,cA,nA,_⟩ := zf_check_l M zf hb A
  obtain_dep ⟨RN,cR,nR,_⟩ := zf_check_l M zf hb R
  obtain_dep ⟨zN,cz,nz,_⟩ := zf_check_l M zf hb z
  let ρ : Env M 5 := ⟨Surface.sp_cons G (Surface.sp_cons wN (Surface.sp_cons AN (Surface.sp_cons RN (Surface.sp_cons zN Fin.elim0)))),fun _ => D⟩
  have names : ∀ i, Name_d M D (ρ.bound i) :=
    Fin.cases ng (Fin.cases nw (Fin.cases nA (Fin.cases nR (Fin.cases nz (fun i => i.elim0)))))
  obtain_dep ⟨t,nt,pick⟩ := choose_value Z od jointChargeChoice ρ names
  have out Ω (gs : Generic_d M D V D Ω) (e : M.Domain → (atD Ω).Domain) (chk : chkD Ω e)
      (inj : Function.Injective e)
      (full : ∀ x y, (atD Ω).mem y (e x) ↔ ∃ a, M.mem a x ∧ e a = y)
      (H K) (gh : valD Ω G H) (tk : valD Ω t K) :
      JointCharge_d (interp (ezD gs)) K H (e w) (e A) (e R) (e z) := by
    let η : Env (atD Ω) 5 := ⟨Surface.sp_cons H (Surface.sp_cons (e w) (Surface.sp_cons (e A) (Surface.sp_cons (e R) (Surface.sp_cons (e z) Fin.elim0)))),fun _ => H⟩
    have vals : ∀ i, valD Ω (ρ.bound i) (η.bound i) :=
      Fin.cases gh (Fin.cases (chk _ _ cw) (Fin.cases (chk _ _ cA) (Fin.cases (chk _ _ cR) (Fin.cases (chk _ _ cz) (fun i => i.elim0)))))
    have zz := ezD gs
    have law (Y : (atD Ω).Domain) : Formula.satisfies (η.push Y) jointChargeChoice.code.erase ↔
        JointCharge_d (interp zz) Y H (e w) (e A) (e R) (e z) := by
      have eq : jointChargeChoice.code.erase = jointCharge_m :=
        Definitional.ClosedFormula.erase_of_open jointCharge_m jointCharge_m_freeClosed
      rw [eq]
      exact jointCharge_sat_l (interp zz) zz.1 (η.push Y)
    obtain_dep ⟨u,ok⟩ := joint_charge Z hw od alg hb top sys gs e chk inj full (read _ gs e chk _ gh)
    exact (law _).mp (pick Ω gs η vals _ tk ⟨u,(law _).mpr ok⟩)
  refine ⟨t,force_charge Z od hb top enum onto nt ?_,?_⟩
  · intro Ω gs e chk inj full K tk
    obtain_dep ⟨H,gh⟩ := name_value_l (R := V) (z := D) (U := Ω) ng
    exact (out _ gs e chk inj full H K gh tk).1
  intro I v iv
  apply force_agreement Z od hb top enum onto (namesF _ _ iv) nt
  intro Ω gs e chk inj full W K vw tk
  obtain_dep ⟨H,gh⟩ := name_value_l (R := V) (z := D) (U := Ω) ng
  exact (out _ gs e chk inj full H K gh tk).2 _ _ ((read _ gs e chk _ gh _ _).mpr ⟨I,v,iv,rfl,vw⟩)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
