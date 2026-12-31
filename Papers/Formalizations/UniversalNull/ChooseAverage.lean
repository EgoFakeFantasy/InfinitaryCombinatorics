import Formalizations.UniversalNull.StateSupport
import Formalizations.UniversalNull.ReadRating
import Formalizations.UniversalNull.FibreAverage

/-! Use the maximum principle over the lower forcing after integrating in its actual quotient. -/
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

include hw od oc pr hb top hc high nt onto fa in
theoremₛ choose_average :
    ∃ u, NamedCharge_d M w D V b A R z u ∧ AverageView Z D V b C S c f A t u := by
  obtain_dep ⟨E,cut⟩ := support_graph Z C S c t A
  obtain_dep ⟨X,nm⟩ := fibre_name Z pr hb
  obtain_dep ⟨l,cl,nl,_⟩ := zf_check_l M zf hb E
  obtain_dep ⟨k,ck,nk,_⟩ := zf_check_l M zf hb w
  obtain_dep ⟨a,ca,na,_⟩ := zf_check_l M zf hb A
  obtain_dep ⟨s,cs,ns,_⟩ := zf_check_l M zf hb R
  obtain_dep ⟨d,cd,nd,_⟩ := zf_check_l M zf hb z
  let ρ : Env M 6 := ⟨Surface.sp_cons X (Surface.sp_cons l (Surface.sp_cons k (Surface.sp_cons a (Surface.sp_cons s (Surface.sp_cons d (Fin.elim0)))))),fun _ => D⟩
  have names : ∀ i, Name_d M D (ρ.bound i) := Fin.cases nm.1 (Fin.cases nl (Fin.cases nk (Fin.cases na (Fin.cases ns (Fin.cases nd (fun i => i.elim0))))))
  obtain_dep ⟨u,nu,pick⟩ := choose_value Z od supportChoice ρ names
  have out (Ω) (gs : Generic_d M D V D Ω) (e : M.Domain → (atD Ω).Domain)
      (chk : chkD Ω e) (inj : Function.Injective e)
      (full : ∀ x y, (atD Ω).mem y (e x) ↔ ∃ p, M.mem p x ∧ e p = y)
      (v) (vu : valD Ω u v) :
      Charge_d (interp (ezD gs)) (e w) (e A) (e R) (e z) v ∧
      ∀ x, M.mem x A → (ChargeHit_d (atD Ω) v (e x) ↔
        ∃ p, M.mem p C ∧ Accepted M f Ω p ∧ ChargeAt_d M C S c t x p) := by
    obtain_dep ⟨P',vx⟩ := name_value_l (R := V) (z := D) (U := Ω) nm.1
    have src := rating_domain Z od gs hb e chk (fun _ _ h => pr.1.input_mem_of_pairMember h) nm vx
    have zz := ezD gs
    obtain_dep ⟨S',small,op⟩ := quotient_order Z zz e inj full src oc
    obtain_dep ⟨r,ch,read⟩ := fibre_average Z hw od oc pr gs hb top e chk inj full src op small hc high nt enum onto fa
    let η : Env (atD Ω) 6 := ⟨Surface.sp_cons P' (Surface.sp_cons (e E) (Surface.sp_cons (e w) (Surface.sp_cons (e A) (Surface.sp_cons (e R) (Surface.sp_cons (e z) (Fin.elim0)))))),fun _ => P'⟩
    have vals : ∀ i, valD Ω (ρ.bound i) (η.bound i) :=
      Fin.cases vx (Fin.cases (chk _ _ cl) (Fin.cases (chk _ _ ck) (Fin.cases (chk _ _ ca) (Fin.cases (chk _ _ cs) (Fin.cases (chk _ _ cd) (fun i => i.elim0))))))
    have law (Y : (atD Ω).Domain) : Formula.satisfies (η.push Y) supportChoice.code.erase ↔
        ExactSupport_d (interp zz) Y P' (e E) (e w) (e A) (e R) (e z) := by
      have eq : supportChoice.code.erase = exactSupport_m :=
        Definitional.ClosedFormula.erase_of_open exactSupport_m exactSupport_m_freeClosed
      rw [eq]
      exact exactSupport_sat_l (interp zz) zz.1 (η.push Y)
    have good : ExactSupport_d (interp zz) r P' (e E) (e w) (e A) (e R) (e z) := by
      refine ⟨ch,?_⟩
      intro y hy
      obtain_dep ⟨x,hx,rfl⟩ := (full _ _).mp hy
      exact (read x hx).trans (support_image Z od gs e inj full src cut hx).symm
    obtain ⟨cv,ok⟩ := (law _).mp (pick Ω gs η vals v vu ⟨r,(law _).mpr good⟩)
    exact ⟨cv,fun x hx => (ok _ ((image_member_l e inj full).mpr hx)).trans
      (support_image Z od gs e inj full src cut hx)⟩
  exact ⟨u,force_charge Z od hb top enum onto nu
    (fun Ω gs e chk inj full v vu => (out Ω gs e chk inj full v vu).1),
    fun Ω gs e chk inj full v vu => (out Ω gs e chk inj full v vu).2⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
